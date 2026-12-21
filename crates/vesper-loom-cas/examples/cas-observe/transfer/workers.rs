//! OS operations for the materialization, concurrent-import and pipe tests.
use super::{Image, Store, TransferLimits, export_pack, import_pack};
use std::fs;
use std::io::{Read, Write};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::sync::Barrier;
use std::thread;
use std::time::{Duration, Instant};
use vesper_loom_cas::{CopyStrategy, DerivationInputs, Domain, MaterializeOptions, ObjectId};

const SOURCE: &str = "source";
const DEST: &str = "destination";
const WORKSPACE: &str = "workspace";
const FILE: &str = "closure.pack";
const ROOT: &str = "VESPER_CASPACK_ROOT";
const EXPORT: &str = "transfer child export";
const IMPORT: &str = "transfer child import";
const POLL: Duration = Duration::from_millis(10);
const DEADLINE: Duration = Duration::from_secs(45);
const COPY: MaterializeOptions = MaterializeOptions {
    strategy: CopyStrategy::CopyOnly,
    verify_reflinks: true,
};

pub(super) fn workspace(image: &Image<'_>, store: &Store, path: &Path, mode: &str) {
    let (blob, payload) = image.records[0];
    let (second, program) = image.records[1];
    let (options, plain, executable, duplicate) = if mode == "dag" {
        (COPY, "a/plain.txt", "a/run.bin", "z/plain.txt")
    } else {
        let child = store.read_tree(&second).unwrap();
        println!("{:?}", child.get("file").unwrap().kind);
        (MaterializeOptions::default(), "loose", "a/file", "b/file")
    };
    let report = store.materialize(&image.root, path, options).unwrap();
    println!(
        "{} {} {} {}",
        report.directories,
        report.files,
        fs::read(path.join(plain)).unwrap() == payload,
        fs::read(path.join(duplicate)).unwrap() == payload
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        const EXEC: u32 = 0o111;
        let run =
            |name: &str| fs::metadata(path.join(name)).unwrap().permissions().mode() & EXEC != 0;
        println!("{} {}", run(executable), run(plain));
    }
    if mode == "dag" {
        crate::store::writable(&path.join(plain));
        fs::write(path.join(plain), b"independent workspace edit").unwrap();
        println!(
            "{} {} {} {} {}",
            store.read_blob(&blob).unwrap() == payload,
            store.read_blob(&second).unwrap() == program,
            fs::read(path.join(duplicate)).unwrap() == payload,
            fs::read(path.join(executable)).unwrap() == program,
            fs::read(path.join("z/run.bin")).unwrap() == program
        );
    } else {
        println!("{}", fs::read(path.join(executable)).unwrap() == payload);
    }
}

pub(super) fn race(image: &Image<'_>, workers: usize) {
    let dir = tempfile::tempdir().unwrap();
    let source = Store::open(dir.path().join(SOURCE)).unwrap();
    println!("{}", image.publish(&source));
    if image.root.domain == Domain::Artifact {
        let record = DerivationInputs::new(Domain::Artifact, "opaque-builder", "1")
            .with_input("artifact", image.root);
        source.publish_derivation(&record, image.root).unwrap();
    }
    let bytes = export_pack(&source, image.root, TransferLimits::default()).unwrap();
    println!("{}", bytes == image.bytes);
    let path = dir.path().join(DEST);
    let gate = Barrier::new(workers);
    let reports = thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                scope.spawn(|| {
                    gate.wait();
                    import_pack(&path, image.root, &bytes, TransferLimits::default()).unwrap()
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().unwrap())
            .collect::<Vec<_>>()
    });
    for report in &reports {
        println!("{} {}", report.objects, report.inserted + report.reused);
    }
    println!("{}", reports.iter().map(|r| r.inserted).sum::<usize>());
    let dest = Store::open(path).unwrap();
    let state = dest.verify_all().unwrap();
    println!(
        "{} {} {} {} {}",
        state.is_clean(),
        state.verified_objects,
        state.verified_derivations,
        dest.read_tree(&image.root).unwrap().len(),
        image.exported(&dest)
    );
}

pub(super) fn child(mode: &str) {
    let root: ObjectId = std::env::var(ROOT).unwrap().parse().unwrap();
    let limits = TransferLimits::default();
    match mode {
        "export" => {
            let store = Store::open(SOURCE).unwrap();
            fs::write(FILE, export_pack(&store, root, limits).unwrap()).unwrap();
        }
        "import" => {
            let mut bytes = Vec::new();
            std::io::stdin()
                .take(limits.max_pack_bytes as u64 + 1)
                .read_to_end(&mut bytes)
                .unwrap();
            let result = import_pack(DEST, root, &bytes, limits).unwrap();
            println!("{} {}", bytes.len(), result.objects);
            Store::open(DEST)
                .unwrap()
                .materialize(&root, WORKSPACE, COPY)
                .unwrap();
        }
        _ => panic!("bad child mode"),
    }
}

fn worker(root: ObjectId, mode: &str, dir: &Path) -> Command {
    let mut command = Command::new(std::env::current_exe().unwrap());
    command
        .arg(mode)
        .env(ROOT, root.to_string())
        .current_dir(dir);
    command
}

fn wait(mut child: Child) {
    let deadline = Instant::now() + DEADLINE;
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            println!("{}", status.success());
            break;
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("transfer worker timed out");
        }
        thread::sleep(POLL);
    }
}

pub(super) fn processes(image: &Image<'_>) {
    let dir = tempfile::tempdir().unwrap();
    let source = Store::open(dir.path().join(SOURCE)).unwrap();
    println!("{}", image.publish(&source));
    wait(worker(image.root, EXPORT, dir.path()).spawn().unwrap());
    let bytes = fs::read(dir.path().join(FILE)).unwrap();
    println!("{}", bytes == image.bytes);
    let mut importer = worker(image.root, IMPORT, dir.path())
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    importer.stdin.take().unwrap().write_all(&bytes).unwrap();
    wait(importer);
    let dest = Store::open(dir.path().join(DEST)).unwrap();
    let workspace = dir.path().join(WORKSPACE);
    println!(
        "{} {} {}",
        image.exported(&dest),
        fs::read(workspace.join("a/plain.txt")).unwrap() == image.records[0].1,
        fs::read(workspace.join("z/run.bin")).unwrap() == image.records[1].1
    );
}
