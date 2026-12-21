//! Host object operations. Each request starts in a new private directory.
//! Error tags omit platform-dependent system messages and temporary paths.
use std::fs;
use std::io::{self, Read};
use std::path::Path;
use std::time::Duration;
use vesper_loom_cas::{
    CasError, DerivationInputs, Domain, Ingested, ObjectId, Result, Store, Tree, TreeError, blob_id,
};

pub const SOURCE: Domain = Domain::Source;
pub const ARTIFACT: Domain = Domain::Artifact;
pub const TMP: &str = "tmp";
pub const QUARANTINE: &str = "quarantine";
const STALE: &str = "stage-dead-0-0";
const LAYOUT: &str = "LAYOUT";
const CORRUPT_MASK: u8 = 1;
const WRITE_CHUNK: usize = 4096;
const PREFIX_BYTE: u8 = 0xab;

pub fn fixture() -> (tempfile::TempDir, Store) {
    let dir = tempfile::tempdir().unwrap();
    let store = Store::open(dir.path().join("store")).unwrap();
    (dir, store)
}

pub fn count(store: &Store, subdir: &str) -> usize {
    fs::read_dir(store.root().join(subdir)).unwrap().count()
}

pub fn writable(path: &Path) {
    let mut perms = fs::metadata(path).unwrap().permissions();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        const OWNER_WRITE: u32 = 0o200;
        perms.set_mode(perms.mode() | OWNER_WRITE);
    }
    #[cfg(not(unix))]
    perms.set_readonly(false);
    fs::set_permissions(path, perms).unwrap();
}

pub fn corrupt(path: &Path, at: usize) {
    writable(path);
    let mut bytes = fs::read(path).unwrap();
    bytes[at] ^= CORRUPT_MASK;
    fs::write(path, bytes).unwrap();
}

pub fn status<T>(result: Result<T>, id: ObjectId) -> String {
    match result {
        Ok(_) => "Ok".into(),
        Err(CasError::Io { .. }) => "Io".into(),
        Err(CasError::NotFound(found)) => format!("NotFound({})", found == id),
        Err(CasError::Corrupt { id: found, .. }) => format!("Corrupt({})", found == id),
        Err(CasError::DigestMismatch { .. }) => "DigestMismatch".into(),
        Err(CasError::SizeMismatch { .. }) => "SizeMismatch".into(),
        Err(CasError::DomainMismatch { .. }) => "DomainMismatch".into(),
        Err(CasError::WrongKind { .. }) => "WrongKind".into(),
        Err(CasError::UnsafeStoreLayout { .. }) => "UnsafeStoreLayout".into(),
        Err(CasError::CorruptDerivationRecord { .. }) => "CorruptDerivationRecord".into(),
        Err(CasError::DestinationExists(_)) => "DestinationExists".into(),
        Err(CasError::UnsupportedFileType { kind, .. }) => format!("UnsupportedFileType({kind})"),
        Err(CasError::InvalidName { .. }) => "InvalidName".into(),
        Err(CasError::InvalidTree(TreeError::InvalidName { .. })) => "TreeInvalidName".into(),
        Err(CasError::InvalidTree(TreeError::UnknownEntryKind(tag))) => {
            format!("UnknownEntryKind({tag})")
        }
        Err(CasError::InvalidTree(TreeError::NotSorted { .. })) => "NotSorted".into(),
        Err(CasError::InvalidTree(TreeError::CaseCollision { .. })) => "CaseCollision".into(),
        Err(CasError::InvalidTree(TreeError::TooDeep { .. })) => "TooDeep".into(),
        Err(e) => format!("{e:?}"),
    }
}

fn golden(payload: &[u8]) {
    for domain in Domain::ALL {
        println!("{}", blob_id(domain, payload));
    }
    let mut tree = Tree::new(SOURCE);
    // The golden tree only encodes object identities. No files are created.
    for (name, bytes, exec) in [
        ("main.vsp", &b"fn main() {}\n"[..], false),
        ("run.sh", &b"#!/bin/sh\n"[..], true),
    ] {
        tree.insert_file(name, blob_id(SOURCE, bytes), bytes.len() as u64, exec)
            .unwrap();
    }
    println!("{}", tree.id());
    let inputs = DerivationInputs::new(ARTIFACT, "vesper-codegen-clif", "0.1.0")
        .with_target("x86_64-unknown-linux-gnu")
        .with_option("opt-level", "2")
        .with_input("source", tree.id());
    println!("{}", inputs.key().unwrap());
}

fn domains(payload: &[u8]) {
    let (_dir, store) = fixture();
    let mut ids = std::collections::HashSet::new();
    for domain in Domain::ALL {
        println!("{}", ids.insert(blob_id(domain, payload).digest));
    }
    let tree = Tree::new(SOURCE);
    println!(
        "{}",
        blob_id(SOURCE, &tree.encode()).digest == tree.id().digest
    );
    let a = store.put_blob(SOURCE, payload).unwrap();
    let b = store.put_blob(ARTIFACT, payload).unwrap();
    println!(
        "{} {} {}",
        a.newly_stored,
        b.newly_stored,
        store.object_path(&a.id) == store.object_path(&b.id)
    );
}

fn parse(payload: &[u8]) {
    let id = blob_id(Domain::Interface, payload);
    let text = id.to_string();
    println!("{}", text.parse::<ObjectId>().unwrap() == id);
    for input in [
        text.to_uppercase(),
        text.replace("b3v1", "b3v2"),
        text.replace("interface", "../../etc"),
        format!("{text}:extra"),
        text[..text.len() - 1].to_owned(),
        "b3v1:source:blob:../../../../../../etc/passwd".into(),
    ] {
        println!("{}", input.parse::<ObjectId>().is_ok());
    }
}

struct Broken {
    remaining: usize,
    unwind: bool,
}

impl Read for Broken {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        if self.remaining == 0 {
            if self.unwind {
                panic!("writer interrupted");
            }
            return Err(io::ErrorKind::ConnectionReset.into());
        }
        let n = buffer.len().min(self.remaining).min(WRITE_CHUNK);
        buffer[..n].fill(PREFIX_BYTE);
        self.remaining -= n;
        Ok(n)
    }
}

fn interruption(short: usize, unwind: usize) {
    let (_dir, store) = fixture();
    let prefix = blob_id(ARTIFACT, &vec![PREFIX_BYTE; short]);
    let result = store.put_blob_reader(
        ARTIFACT,
        Broken {
            remaining: short,
            unwind: false,
        },
    );
    println!(
        "{} {} {}",
        status(result, prefix),
        store.contains(&prefix).unwrap(),
        count(&store, TMP)
    );
    let writer = store.clone();
    // This single-threaded observation reports the unwind as data.
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let result = std::panic::catch_unwind(move || {
        writer.put_blob_reader(
            ARTIFACT,
            Broken {
                remaining: unwind,
                unwind: true,
            },
        )
    });
    std::panic::set_hook(hook);
    println!(
        "{} {} {}",
        result.is_err(),
        count(&store, TMP),
        store.verify_all().unwrap().is_clean()
    );
}

fn receipt(written: Result<Ingested>, id: ObjectId) {
    match written {
        Ok(value) => println!("{} {} {}", value.id == id, value.newly_stored, value.size),
        Err(e) => println!("{e:?}"),
    }
}

fn object(domain: Domain, ops: &[&str], data: &[u8]) {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("store");
    let mut store = if ops.first() == Some(&"fast") {
        Store::open_unsynced(&root).unwrap()
    } else {
        Store::open(&root).unwrap()
    };
    let id = blob_id(domain, data);
    let path = store.object_path(&id);
    let mut before = None;
    let tree = Tree::new(SOURCE);
    let mut args = ops.iter().copied();
    while let Some(op) = args.next() {
        match op {
            "fast" => println!("{}", store.is_durable()),
            "durable" => {
                let other = Store::open(&root).unwrap();
                println!(
                    "{} {} {} {}",
                    other.is_durable(),
                    other.read_blob(&id).unwrap() == data,
                    other.contains(&tree.id()).unwrap(),
                    other.put_blob(domain, data).unwrap().newly_stored
                );
            }
            "tree" => {
                store.put_tree(&tree).unwrap();
            }
            "missing" => {
                let missing = blob_id(domain, args.next().unwrap().as_bytes());
                println!("{}", status(store.read_blob(&missing), missing));
            }
            "put" => receipt(store.put_blob(domain, data), id),
            "stream" => receipt(store.put_blob_reader(domain, data), id),
            "expected" => receipt(store.put_blob_expected(id, data), id),
            "wrong" => {
                let bytes = std::fs::read("packet").unwrap();
                let other = blob_id(domain, &bytes);
                println!(
                    "{} {} {}",
                    status(store.put_blob_expected(id, &bytes[..]), id),
                    store.contains(&id).unwrap(),
                    store.contains(&other).unwrap()
                );
            }
            "read" => match store.read_blob(&id) {
                Ok(bytes) => println!("Read({})", bytes == data),
                Err(e) => println!("{}", status::<()>(Err(e), id)),
            },
            "read-tree" => println!("{}", status(store.read_tree(&id), id)),
            "verify" => println!("{}", status(store.verify_object(&id), id)),
            "report" => {
                let report = store.verify_all().unwrap();
                println!(
                    "{} {} {} {}",
                    report.is_clean(),
                    report.verified_objects,
                    report.corrupt_objects == [id],
                    report.stray_paths.len()
                );
            }
            "readonly" => println!("{}", fs::metadata(&path).unwrap().permissions().readonly()),
            "tmp" => println!("{}", count(&store, TMP)),
            "quarantine" => println!("{}", count(&store, QUARANTINE)),
            "time" => before = Some(fs::metadata(&path).unwrap().modified().unwrap()),
            "unchanged" => println!(
                "{}",
                fs::metadata(&path).unwrap().modified().unwrap() == before.unwrap()
            ),
            "flip" => corrupt(&path, args.next().unwrap().parse().unwrap()),
            "truncate" => {
                writable(&path);
                fs::OpenOptions::new()
                    .write(true)
                    .open(&path)
                    .unwrap()
                    .set_len(args.next().unwrap().parse().unwrap())
                    .unwrap();
            }
            "stale" => fs::write(root.join(TMP).join(STALE), b"partial obj").unwrap(),
            "reopen" => {
                store = Store::open(&root).unwrap();
                println!("{}", store.contains(&id).unwrap());
            }
            "sweep" => {
                let age = Duration::from_secs(args.next().unwrap().parse().unwrap());
                let residue = root.join(TMP).join(STALE);
                println!(
                    "{} {}",
                    store.sweep_temporaries(age).unwrap(),
                    residue.exists()
                );
            }
            "stray" => {
                let shard = root.join("objects/v1/source/blob/zz");
                fs::create_dir_all(&shard).unwrap();
                fs::write(shard.join("not-a-digest"), data).unwrap();
            }
            "layout" => {
                let marker = root.join(LAYOUT);
                print!("{}", fs::read_to_string(&marker).unwrap());
                writable(&marker);
                fs::write(marker, data).unwrap();
                println!("{}", status(Store::open(&root), id));
            }
            #[cfg(unix)]
            "link" => {
                let decoy = dir.path().join("decoy");
                fs::write(&decoy, data).unwrap();
                writable(&path);
                fs::remove_file(&path).unwrap();
                std::os::unix::fs::symlink(decoy, &path).unwrap();
            }
            "regular" => println!("{}", fs::symlink_metadata(&path).unwrap().is_file()),
            _ => panic!("unknown object operation {op}"),
        }
    }
}

fn children(data: &[u8], wrong_size: u64) {
    let (_dir, store) = fixture();
    let mut tree = Tree::new(SOURCE);
    let absent = blob_id(SOURCE, data);
    tree.insert_file("a", absent, data.len() as u64, false)
        .unwrap();
    println!("{}", status(store.put_tree(&tree), absent));
    let stored = store.put_blob(SOURCE, b"12345").unwrap();
    let mut tree = Tree::new(SOURCE);
    tree.insert_file("a", stored.id, wrong_size, false).unwrap();
    println!("{}", status(store.put_tree(&tree), stored.id));
    let other = store.put_blob(ARTIFACT, b"x").unwrap();
    let mut tree = Tree::new(SOURCE);
    println!(
        "{}",
        match tree.insert_file("a", other.id, other.size, false) {
            Err(TreeError::ChildMismatch { .. }) => "ChildMismatch",
            Err(_) => "Other",
            Ok(()) => "Ok",
        }
    );
}

pub fn observe(args: &[&str]) {
    let data = || fs::read("packet").unwrap();
    match args {
        ["golden"] => golden(&data()),
        ["domains"] => domains(&data()),
        ["parse"] => parse(&data()),
        ["interrupt", short, unwind] => {
            interruption(short.parse().unwrap(), unwind.parse().unwrap())
        }
        ["children", size] => children(&data(), size.parse().unwrap()),
        ["source", ops @ ..] => object(SOURCE, ops, &data()),
        ["expected", ops @ ..] => object(SOURCE, ops, b"locked contents"),
        ["artifact", ops @ ..] => object(ARTIFACT, ops, &data()),
        ["repeat", byte, len, ops @ ..] => object(
            ARTIFACT,
            ops,
            &vec![byte.parse().unwrap(); len.parse().unwrap()],
        ),
        _ => panic!("unknown store command"),
    }
}
