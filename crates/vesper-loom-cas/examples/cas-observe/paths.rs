//! Directory and materialization observations. Each path belongs to the
//! request's temporary store or to an isolated sibling workspace.
use crate::store::{SOURCE, corrupt, fixture, status};
use std::fs;
use std::path::{Path, PathBuf};
use vesper_loom_cas::{
    CasError, CopyStrategy, MAX_TREE_DEPTH, MaterializeOptions, ObjectHasher, ObjectId, ObjectKind,
    Store, Tree, blob_id,
};

const MAIN: &[u8] = b"fn main() -> i64 { 0 }\n";
const MANIFEST: &str = "Loom.toml";
const BINARY: &str = "program.dat";
const STAGING: &str = "vesper-staging-";
#[cfg(unix)]
const EXECUTABLE: u32 = 0o755;

fn sample(base: &Path) -> PathBuf {
    let src = base.join("pkg");
    fs::create_dir_all(src.join("src/nested")).unwrap();
    fs::create_dir(src.join("empty")).unwrap();
    fs::write(src.join(MANIFEST), b"[package]\nname = \"@x/y\"\n").unwrap();
    fs::write(src.join("src/main.vsp"), MAIN).unwrap();
    fs::write(src.join("src/nested/blank"), b"").unwrap();
    fs::write(src.join(BINARY), b"\x00\x7f\x01\xff").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(src.join(BINARY), fs::Permissions::from_mode(EXECUTABLE)).unwrap();
    }
    src
}

fn leftovers(parent: &Path) -> usize {
    fs::read_dir(parent)
        .unwrap()
        .filter(|entry| {
            entry
                .as_ref()
                .unwrap()
                .file_name()
                .to_string_lossy()
                .contains(STAGING)
        })
        .count()
}

type Contents = Vec<(PathBuf, bool, Vec<u8>)>;

fn snapshot(base: &Path) -> Contents {
    fn walk(path: &Path, relative: &Path, rows: &mut Contents) {
        for entry in fs::read_dir(path).unwrap() {
            let entry = entry.unwrap();
            let key = relative.join(entry.file_name());
            let kind = entry.file_type().unwrap();
            if kind.is_dir() {
                rows.push((key.clone(), true, Vec::new()));
                walk(&entry.path(), &key, rows);
            } else if kind.is_file() {
                rows.push((key, false, fs::read(entry.path()).unwrap()));
            } else {
                panic!("non-regular directory entry");
            }
        }
    }
    let mut rows = Vec::new();
    walk(base, Path::new(""), &mut rows);
    rows.sort();
    rows
}

fn roundtrip(mode: &str) {
    let (dir, store) = fixture();
    let source = sample(dir.path());
    let root = store.ingest_dir(SOURCE, &source).unwrap();
    let again = store.ingest_dir(SOURCE, &source).unwrap();
    let tree = store.read_tree(&root.id).unwrap();
    let names: Vec<_> = tree.entries().map(|(n, _)| n.to_owned()).collect();
    println!(
        "{:?} {} {} {names:?}",
        root.id.kind,
        root.id == again.id,
        again.newly_stored
    );
    #[cfg(unix)]
    println!("{:?}", tree.get(BINARY).unwrap().kind);
    let strategy = match mode {
        "copy" => CopyStrategy::CopyOnly,
        "reflink" => CopyStrategy::ReflinkOnly,
        "auto" => CopyStrategy::ReflinkOrCopy,
        _ => panic!("invalid copy strategy"),
    };
    let dest = dir.path().join("ws");
    match store.materialize(
        &root.id,
        &dest,
        MaterializeOptions {
            strategy,
            verify_reflinks: true,
        },
    ) {
        Ok(report) => {
            println!(
                "{} {} {} {} {}",
                report.files,
                report.directories,
                report.reflinked,
                report.copied,
                snapshot(&source) == snapshot(&dest)
            );
            #[cfg(unix)]
            {
                use std::os::unix::fs::MetadataExt;
                const MASK: u32 = 0o777;
                let exec = fs::metadata(dest.join(BINARY)).unwrap();
                let plain = fs::metadata(dest.join(MANIFEST)).unwrap();
                let obj = tree.child_id(tree.get(MANIFEST).unwrap());
                let backing = fs::metadata(store.object_path(&obj)).unwrap();
                println!(
                    "{:o} {:o} {} {}",
                    exec.mode() & MASK,
                    plain.mode() & MASK,
                    plain.nlink(),
                    backing.ino() == plain.ino()
                );
            }
            fs::write(dest.join(MANIFEST), b"edited").unwrap();
            println!("{}", store.verify_all().unwrap().is_clean());
        }
        Err(CasError::ReflinkUnavailable { .. }) => println!("Unavailable {}", dest.exists()),
        Err(e) => println!("{e:?}"),
    }
    println!("{}", leftovers(dir.path()));
}

fn occupied() {
    let (dir, store) = fixture();
    let root = store.ingest_dir(SOURCE, sample(dir.path())).unwrap().id;
    let folder = dir.path().join("exists");
    let file = dir.path().join("file");
    let missing = dir.path().join("nowhere");
    fs::create_dir(&folder).unwrap();
    fs::write(&file, b"keep me").unwrap();
    let attempt = |target: &Path| {
        println!(
            "{}",
            status(
                store.materialize(&root, target, MaterializeOptions::default()),
                root
            )
        );
    };
    attempt(&folder);
    attempt(&file);
    #[cfg(unix)]
    {
        let link = dir.path().join("dangling");
        std::os::unix::fs::symlink(&missing, &link).unwrap();
        attempt(&link);
    }
    println!(
        "{} {} {}",
        fs::read_to_string(&file).unwrap(),
        fs::read_dir(&folder).unwrap().count(),
        missing.exists()
    );
    attempt(&dir.path().join(".."));
}

fn damaged() {
    let (dir, store) = fixture();
    let root = store.ingest_dir(SOURCE, sample(dir.path())).unwrap().id;
    let main = blob_id(SOURCE, MAIN);
    corrupt(&store.object_path(&main), 0);
    for strategy in [CopyStrategy::ReflinkOrCopy, CopyStrategy::CopyOnly] {
        let dest = dir.path().join("ws");
        let result = store.materialize(
            &root,
            &dest,
            MaterializeOptions {
                strategy,
                verify_reflinks: true,
            },
        );
        println!(
            "{} {} {}",
            status(result, main),
            dest.exists(),
            leftovers(dir.path())
        );
    }
}

fn raw(store: &Store, bytes: &[u8]) -> ObjectId {
    let mut hasher = ObjectHasher::new(SOURCE, ObjectKind::Tree);
    hasher.update(bytes);
    let id = hasher.finish();
    let path = store.object_path(&id);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, bytes).unwrap();
    id
}

fn malformed() {
    let (dir, store) = fixture();
    let blob = store.put_blob(SOURCE, b"pwned").unwrap();
    let parent = dir.path().join("ws-parent");
    fs::create_dir(&parent).unwrap();
    let input = fs::read("packet").unwrap();
    let mut input = crate::codec::Input(&input);
    while !input.0.is_empty() {
        let count = input.word();
        let mut bytes = crate::codec::TREE_HEADER.to_vec();
        bytes.extend_from_slice(&count.to_le_bytes());
        for _ in 0..count {
            let name = input.bytes();
            bytes.extend_from_slice(&(name.len() as u16).to_le_bytes());
            bytes.extend_from_slice(name);
            bytes.push(input.word() as u8);
            bytes.extend_from_slice(&blob.id.digest.0);
            bytes.extend_from_slice(&input.word().to_le_bytes());
        }
        let id = raw(&store, &bytes);
        let dest = parent.join("ws");
        let result = store.materialize(&id, &dest, MaterializeOptions::default());
        println!("{} {}", status(result, blob.id), dest.exists());
    }
    println!(
        "{} {} {}",
        dir.path().join("escape").exists(),
        Path::new("/abs").exists(),
        fs::read_dir(parent).unwrap().count()
    );
}

fn names(names: &[&str]) {
    let (dir, store) = fixture();
    let src = dir.path().join("names");
    fs::create_dir(&src).unwrap();
    for (i, name) in names.iter().enumerate() {
        let mut parts = Path::new(name).components();
        if !matches!(parts.next(), Some(std::path::Component::Normal(_))) || parts.next().is_some()
        {
            panic!("expected single fixture name");
        }
        fs::write(src.join(name), i.to_string()).unwrap();
    }
    let count = fs::read_dir(&src).unwrap().count();
    println!(
        "{count} {}",
        status(store.ingest_dir(SOURCE, src), blob_id(SOURCE, b""))
    );
}

#[cfg(unix)]
fn special() {
    use std::os::unix::fs::symlink;
    const FIFO_MODE: u32 = 0o644;
    let (dir, store) = fixture();
    let outside = dir.path().join("secret");
    fs::write(&outside, b"secret").unwrap();
    let real = sample(dir.path());
    let id = blob_id(SOURCE, b"secret");
    for (label, target) in [
        ("file", Some(outside.clone())),
        ("folder", Some(real.clone())),
        ("dangling", Some(dir.path().join("missing"))),
        ("fifo", None),
    ] {
        let src = dir.path().join(label);
        fs::create_dir_all(src.join("sub")).unwrap();
        fs::write(src.join("ok.txt"), b"ok").unwrap();
        let path = src.join("sub/link");
        if let Some(target) = target {
            symlink(target, path).unwrap();
        } else {
            let path = std::ffi::CString::new(path.as_os_str().as_encoded_bytes()).unwrap();
            // SAFETY: path is NUL-terminated and stays live for the call.
            if unsafe { libc::mkfifo(path.as_ptr(), FIFO_MODE as libc::mode_t) } != 0 {
                panic!("{}", std::io::Error::last_os_error());
            }
        }
        println!("{}", status(store.ingest_dir(SOURCE, src), id));
    }
    let link = dir.path().join("pkg-link");
    symlink(real, &link).unwrap();
    println!("{}", status(store.ingest_dir(SOURCE, &link), id));
    println!(
        "{}",
        status(store.put_file(SOURCE, link.join(MANIFEST)), id)
    );
    let file_link = dir.path().join("file-link");
    symlink(outside, &file_link).unwrap();
    println!("{}", status(store.put_file(SOURCE, file_link), id));
    let another = dir.path().join("another");
    fs::create_dir(&another).unwrap();
    symlink(store.root(), another.join(crate::store::TMP)).unwrap();
    println!("{}", status(Store::open(another), id));
}

#[cfg(unix)]
fn hardlinks() {
    use std::os::unix::fs::MetadataExt;
    let (dir, store) = fixture();
    let src = dir.path().join("pkg");
    fs::create_dir(&src).unwrap();
    let data = b"shared inode";
    fs::write(src.join("a"), data).unwrap();
    fs::hard_link(src.join("a"), src.join("b")).unwrap();
    let root = store.ingest_dir(SOURCE, &src).unwrap();
    let blob = blob_id(SOURCE, data);
    let obj = fs::metadata(store.object_path(&blob)).unwrap();
    println!(
        "{} {}",
        obj.nlink(),
        obj.ino() == fs::metadata(src.join("a")).unwrap().ino()
    );
    let dest = dir.path().join("ws");
    store
        .materialize(&root.id, &dest, MaterializeOptions::default())
        .unwrap();
    let a = fs::metadata(dest.join("a")).unwrap();
    let b = fs::metadata(dest.join("b")).unwrap();
    println!("{} {} {}", a.nlink(), b.nlink(), a.ino() == b.ino());
    fs::write(src.join("a"), b"changed").unwrap();
    println!("{}", store.read_blob(&blob).unwrap() == data);
}

pub fn observe(args: &[&str]) {
    match args {
        ["round", mode] => roundtrip(mode),
        ["occupied"] => occupied(),
        ["corrupt"] => damaged(),
        ["raw"] => malformed(),
        ["long", len] => {
            let (dir, store) = fixture();
            let root = store.put_tree(&Tree::new(SOURCE)).unwrap();
            let dst = dir.path().join("a".repeat(len.parse().unwrap()));
            store
                .materialize(&root.id, &dst, MaterializeOptions::default())
                .unwrap();
            println!("{} {}", dst.is_dir(), leftovers(dir.path()));
        }
        ["deep"] => {
            let (dir, store) = fixture();
            let deep = dir.path().join("deep");
            let mut tail = deep.clone();
            for _ in 0..=MAX_TREE_DEPTH {
                tail.push("d");
            }
            fs::create_dir_all(tail).unwrap();
            println!(
                "{}",
                status(store.ingest_dir(SOURCE, deep), blob_id(SOURCE, b""))
            );
        }
        ["names", entries @ ..] => names(entries),
        #[cfg(unix)]
        ["special"] => special(),
        #[cfg(unix)]
        ["hardlinks"] => hardlinks(),
        _ => panic!("unknown path operation"),
    }
}
