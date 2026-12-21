//! Transfer API observations. Vesper supplies each wire image, typed root
//! and resource setting, including malformed images and truncations.
use crate::codec::Input;
use crate::store::{ARTIFACT, QUARANTINE, SOURCE, TMP, corrupt, count, fixture, writable};
use std::fs;
use std::path::{Path, PathBuf};
use vesper_loom_cas::{
    DerivationInputs, Digest, Domain, EntryKind, ObjectId, ObjectKind, Store, Tree,
    transfer::{TransferError, TransferLimits, TransferReport, export_pack, import_pack},
};

mod workers;

const ROOT: usize = 16;
const ID_SIZE: usize = 34;
const FIRST: usize = 54;
const DOMAIN_OFFSET: usize = 0;
const KIND_OFFSET: usize = 1;
const DIGEST_OFFSET: usize = 2;
const SOURCE_TAG: u8 = 1;
const INTERFACE_TAG: u8 = 2;
const ARTIFACT_TAG: u8 = 3;
const BLOB: u8 = 1;
const TREE: u8 = 2;
const NO_LIMIT: u64 = 0;
const PACK_BYTES: u64 = 1;
const OBJECTS: u64 = 2;
const DEPTH: u64 = 3;
const ENTRIES: u64 = 4;
const METADATA: u64 = 5;
const WORK: u64 = 6;
const DERIVATIONS: &str = "derivations/v1";

fn id(bytes: &[u8]) -> ObjectId {
    let domain = match bytes[DOMAIN_OFFSET] {
        SOURCE_TAG => SOURCE,
        INTERFACE_TAG => Domain::Interface,
        ARTIFACT_TAG => ARTIFACT,
        _ => panic!("bad domain"),
    };
    let kind = match bytes[KIND_OFFSET] {
        BLOB => ObjectKind::Blob,
        TREE => ObjectKind::Tree,
        _ => panic!("bad kind"),
    };
    ObjectId::new(
        domain,
        kind,
        Digest(bytes[DIGEST_OFFSET..ID_SIZE].try_into().unwrap()),
    )
}

fn limits(input: &mut Input<'_>) -> TransferLimits {
    let tag = input.word();
    let value = input.word() as usize;
    let mut l = TransferLimits::default();
    match tag {
        NO_LIMIT => (),
        PACK_BYTES => l.max_pack_bytes = value,
        OBJECTS => l.max_objects = value,
        DEPTH => l.max_depth = value,
        ENTRIES => l.max_tree_entries = value,
        METADATA => l.max_metadata_bytes = value,
        WORK => l.max_work = value,
        _ => panic!("bad limit"),
    }
    l
}

fn code<T>(result: Result<T, TransferError>, expected_id: ObjectId, wire: &[u8]) -> String {
    match result {
        Ok(_) => "Ok".into(),
        Err(TransferError::Limit(reason)) => format!("Limit({reason})"),
        Err(TransferError::InvalidLimits(reason)) => format!("InvalidLimits({reason})"),
        Err(TransferError::InvalidPack(reason)) => format!("InvalidPack({reason})"),
        Err(TransferError::UnexpectedRoot { expected, found }) => {
            format!(
                "UnexpectedRoot({},{})",
                expected == expected_id,
                found == id(&wire[ROOT..])
            )
        }
        Err(TransferError::DigestMismatch { expected, actual }) => format!(
            "DigestMismatch({},{})",
            expected == expected_id,
            actual != expected
        ),
        Err(TransferError::Cas(_)) => "Cas".into(),
        Err(TransferError::AllocationFailed) => "AllocationFailed".into(),
    }
}

struct Image<'a> {
    root: ObjectId,
    records: Vec<(ObjectId, &'a [u8])>,
    bytes: &'a [u8],
}

impl<'a> Image<'a> {
    // Only for well-framed fixtures. Arbitrary pack input goes straight to import_pack.
    fn parse(bytes: &'a [u8]) -> Self {
        let mut input = Input(&bytes[FIRST..]);
        let mut records = Vec::new();
        while !input.0.is_empty() {
            let item = id(input.0.split_off(..ID_SIZE).unwrap());
            records.push((item, input.bytes()));
        }
        Self {
            root: id(&bytes[ROOT..]),
            records,
            bytes,
        }
    }

    fn publish(&self, store: &Store) -> bool {
        let mut identical = true;
        for &(item, payload) in &self.records {
            let actual = match item.kind {
                ObjectKind::Blob => store.put_blob(item.domain, payload).unwrap(),
                ObjectKind::Tree => {
                    let source = Tree::decode(item.domain, payload).unwrap();
                    let mut tree = Tree::new(item.domain);
                    // Invert insertion order to observe canonical re-encoding.
                    for (name, entry) in source.entries().collect::<Vec<_>>().into_iter().rev() {
                        let child = source.child_id(entry);
                        match entry.kind {
                            EntryKind::Directory => tree.insert_dir(name, child).unwrap(),
                            EntryKind::File { executable } => tree
                                .insert_file(name, child, entry.size, executable)
                                .unwrap(),
                        }
                    }
                    identical &= tree.encode() == payload;
                    store.put_tree(&tree).unwrap()
                }
            };
            identical &= actual.id == item;
        }
        identical
    }

    fn exported(&self, store: &Store) -> bool {
        export_pack(store, self.root, TransferLimits::default()).unwrap() == self.bytes
    }
}

fn report(report: TransferReport, root: ObjectId) {
    println!(
        "{} {} {} {} {} {}",
        report.root == root,
        report.objects,
        report.pack_bytes,
        report.payload_bytes,
        report.inserted,
        report.reused
    );
}

fn roundtrip(image: &Image<'_>, mode: &str) {
    let (dir, source) = fixture();
    println!(
        "{} {} {}",
        image.publish(&source),
        image.exported(&source),
        image.exported(&source)
    );
    let path = dir.path().join("destination");
    for _ in 0..2 {
        report(
            import_pack(&path, image.root, image.bytes, TransferLimits::default()).unwrap(),
            image.root,
        );
    }
    let dest = Store::open(&path).unwrap();
    let state = dest.verify_all().unwrap();
    println!(
        "{} {} {} {}",
        image.exported(&dest),
        state.is_clean(),
        state.verified_objects,
        count(&dest, DERIVATIONS)
    );
    for &(item, payload) in &image.records {
        let actual = match item.kind {
            ObjectKind::Blob => dest.read_blob(&item).unwrap(),
            ObjectKind::Tree => dest.read_tree(&item).unwrap().encode(),
        };
        println!(
            "{} {}",
            actual == payload,
            dest.verify_object(&item).unwrap() == payload.len() as u64
        );
    }
    match mode {
        "dag" | "shared" => workers::workspace(image, &dest, &dir.path().join("workspace"), mode),
        "single" => (),
        _ => panic!("bad workspace request"),
    }
}

#[derive(Debug, PartialEq, Eq)]
struct FileState {
    path: PathBuf,
    kind: fs::FileType,
    mode: u32,
    bytes: Vec<u8>,
}

fn snapshot(root: &Path) -> Vec<FileState> {
    fn walk(root: &Path, path: &Path, result: &mut Vec<FileState>) {
        let metadata = fs::symlink_metadata(path).unwrap();
        #[cfg(unix)]
        let mode = {
            use std::os::unix::fs::PermissionsExt;
            metadata.permissions().mode()
        };
        #[cfg(not(unix))]
        let mode = u32::from(metadata.permissions().readonly());
        let kind = metadata.file_type();
        let bytes = if kind.is_symlink() {
            fs::read_link(path)
                .unwrap()
                .to_string_lossy()
                .as_bytes()
                .to_vec()
        } else if metadata.is_dir() {
            vec![]
        } else {
            fs::read(path).unwrap()
        };
        result.push(FileState {
            path: path.strip_prefix(root).unwrap().to_path_buf(),
            kind,
            mode,
            bytes,
        });
        if metadata.is_dir() {
            let mut entries: Vec<_> = fs::read_dir(path)
                .unwrap()
                .map(|entry| entry.unwrap().path())
                .collect();
            entries.sort();
            for entry in entries {
                walk(root, &entry, result);
            }
        }
    }
    let mut result = vec![];
    walk(root, root, &mut result);
    result
}

fn seeded_destination(path: &Path) -> Store {
    let store = Store::open(path).unwrap();
    let source = store.put_blob(Domain::Source, b"keep source").unwrap().id;
    let output = store
        .put_blob(Domain::Artifact, b"keep artifact")
        .unwrap()
        .id;
    let derivation = DerivationInputs::new(Domain::Artifact, "acceptance-builder", "1")
        .with_input("source", source);
    store.publish_derivation(&derivation, output).unwrap();
    store
}

// Each row is observed both before store creation and with a store that
// already has objects, layout state and a published derivation.
fn imports(input: &mut Input<'_>, mode: &str) {
    let dir = tempfile::tempdir().unwrap();
    let existing = seeded_destination(&dir.path().join("existing"));
    let before = snapshot(existing.root());
    let mut index = 0;
    while !input.0.is_empty() {
        let limit = limits(input);
        let root = id(input.bytes());
        let related = id(input.bytes());
        let wire = input.bytes();
        let parent = dir.path().join(format!("new-{index}"));
        let absent = parent.join("store");
        let first = import_pack(&absent, root, wire, limit);
        let second = import_pack(existing.root(), root, wire, limit);
        if mode == "sweep" {
            match first {
                Ok(r) => {
                    let state = Store::open(absent).unwrap().verify_all().unwrap();
                    println!(
                        "Ok {} {} {} {}",
                        r.objects,
                        state.is_clean(),
                        state.verified_objects,
                        second.is_ok()
                    );
                    index += 1;
                    continue;
                }
                Err(TransferError::Limit(_)) => print!("Limit "),
                Err(e) => print!("{} ", code::<()>(Err(e), related, wire)),
            }
        } else if mode == "limits" {
            match first {
                Err(TransferError::Limit(_)) => print!("Limit "),
                Err(TransferError::InvalidLimits(_)) => print!("InvalidLimits "),
                other => print!("{} ", code(other, related, wire)),
            }
        } else if mode == "errors" {
            print!("{} ", code(first, related, wire));
        } else {
            print!("{} ", first.is_err());
        }
        println!(
            "{} {} {}",
            parent.exists(),
            second.is_err(),
            snapshot(existing.root()) == before
        );
        index += 1;
    }
}

fn precedence(input: &mut Input<'_>) {
    let dir = tempfile::tempdir().unwrap();
    let bad = dir.path().join("not-a-store");
    let original = b"unrelated file must survive";
    fs::write(&bad, original).unwrap();
    while !input.0.is_empty() {
        let limit = limits(input);
        let root = id(input.bytes());
        let wire = input.bytes();
        let result = import_pack(&bad, root, wire, limit);
        println!(
            "{} {}",
            code(result, root, wire),
            fs::read(&bad).unwrap() == original
        );
    }
}

fn exports(input: &mut Input<'_>, damage: &str, detailed: bool) {
    let (dir, source) = fixture();
    let image = Image::parse(input.bytes());
    if damage == "raw" {
        for &(object, payload) in &image.records {
            let path = source.object_path(&object);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, payload).unwrap();
        }
    } else {
        println!("{}", image.publish(&source));
    }
    let (child, payload) = image.records[0];
    let path = source.object_path(&child);
    let outside = dir.path().join("outside");
    match damage {
        "directory" | "missing" | "link" => {
            writable(&path);
            fs::remove_file(&path).unwrap();
            match damage {
                "directory" => fs::create_dir(&path).unwrap(),
                #[cfg(unix)]
                "link" => {
                    fs::write(&outside, payload).unwrap();
                    std::os::unix::fs::symlink(&outside, &path).unwrap();
                }
                "missing" => (),
                _ => panic!("unsupported link"),
            }
        }
        "sparse" => {
            writable(&path);
            fs::OpenOptions::new()
                .write(true)
                .open(&path)
                .unwrap()
                .set_len(input.word())
                .unwrap();
        }
        "corrupt" => {
            writable(&path);
            fs::write(&path, input.bytes()).unwrap();
        }
        "raw" | "original" => (),
        _ => panic!("bad export operation"),
    }
    while !input.0.is_empty() {
        match export_pack(&source, image.root, limits(input)) {
            Ok(wire) => println!("Ok({})", wire == image.bytes),
            Err(e) if detailed => println!("{}", code::<()>(Err(e), child, image.bytes)),
            Err(_) => println!("Err"),
        }
    }
    match damage {
        "sparse" => println!("{}", fs::metadata(path).unwrap().len()),
        "corrupt" => println!("{}", String::from_utf8(fs::read(&path).unwrap()).unwrap()),
        "link" => println!("{}", fs::read(outside).unwrap() == payload),
        _ => (),
    }
    println!("{} {}", count(&source, TMP), count(&source, QUARANTINE));
}

fn sparse(input: &mut Input<'_>) {
    let (_dir, store) = fixture();
    let payload = input.bytes();
    let id = store.put_blob(ARTIFACT, payload).unwrap().id;
    let path = store.object_path(&id);
    while !input.0.is_empty() {
        writable(&path);
        fs::OpenOptions::new()
            .write(true)
            .truncate(true)
            .open(&path)
            .unwrap()
            .set_len(input.word())
            .unwrap();
        let a = store.put_blob_expected(id, payload).unwrap();
        let data = store.read_blob(&id).unwrap();
        let b = store.put_blob_expected(id, payload).unwrap();
        println!("{} {} {}", a.newly_stored, data == payload, b.newly_stored);
    }
    println!("{}", count(&store, QUARANTINE));
}

fn repair(image: &Image<'_>, mode: &str) {
    let (dir, dest) = fixture();
    let (blob, payload) = image.records[0];
    let root_path = dest.object_path(&image.root);
    let import = || {
        import_pack(
            dest.root(),
            image.root,
            image.bytes,
            TransferLimits::default(),
        )
    };
    if mode == "blocked" {
        let shard = root_path.parent().unwrap();
        fs::create_dir_all(shard.parent().unwrap()).unwrap();
        fs::write(shard, b"not a directory").unwrap();
        println!(
            "{} {} {}",
            code(import(), image.root, image.bytes),
            dest.read_blob(&blob).unwrap() == payload,
            root_path.exists()
        );
        return;
    }
    import().unwrap();
    let path = dest.object_path(&blob);
    match mode {
        "long" => {
            writable(&path);
            fs::write(
                &path,
                b"corrupt and longer than the expected immutable payload",
            )
            .unwrap();
        }
        "same" => corrupt(&path, 0),
        "parent" => {
            corrupt(&path, payload.len() - 1);
            corrupt(
                &root_path,
                fs::metadata(&root_path).unwrap().len() as usize - 1,
            );
        }
        _ => panic!("bad repair"),
    }
    println!(
        "{} {}",
        dest.contains(&blob).unwrap(),
        export_pack(&dest, image.root, TransferLimits::default()).is_err()
    );
    report(import().unwrap(), image.root);
    report(import().unwrap(), image.root);
    println!(
        "{} {} {}",
        dest.read_blob(&blob).unwrap() == payload,
        image.exported(&dest),
        count(&dest, QUARANTINE)
    );
    if mode == "parent" {
        let workspace = dir.path().join("workspace");
        dest.materialize(&image.root, &workspace, Default::default())
            .unwrap();
        println!(
            "{} {}",
            dest.read_tree(&image.root).unwrap().len(),
            fs::read(workspace.join("a/file")).unwrap() == payload
        );
    }
}

pub fn observe(args: &[&str]) {
    if let ["child", mode] = args {
        return workers::child(mode);
    }
    let bytes = fs::read("packet").unwrap();
    let mut input = Input(&bytes);
    match args {
        ["round", mode] => roundtrip(&Image::parse(&bytes), mode),
        ["import", mode] => imports(&mut input, mode),
        ["precedence"] => precedence(&mut input),
        ["export", mode] => exports(&mut input, mode, true),
        ["export", mode, "summary"] => exports(&mut input, mode, false),
        ["sparse"] => sparse(&mut input),
        ["repair", mode] => repair(&Image::parse(&bytes), mode),
        ["race", count] => workers::race(&Image::parse(&bytes), count.parse().unwrap()),
        ["processes"] => workers::processes(&Image::parse(&bytes)),
        _ => panic!("unknown transfer operation"),
    }
}
