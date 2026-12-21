//! Synchronized host writers and process interruption. The caller chooses
//! concurrency and payload sizes; these records expose publication outcomes.
use crate::{
    records,
    store::{ARTIFACT, QUARANTINE, SOURCE, TMP, corrupt, count, fixture},
};
use std::fs;
use std::io::{self, Read};
use std::path::Path;
use std::process::{Child, Command};
use std::sync::{Arc, Barrier};
use std::thread;
use std::time::{Duration, Instant};
use vesper_loom_cas::{CasError, Store, blob_id};

const CHILD_ROOT: &str = "VESPER_CAS_CHILD_ROOT";
const SHARED: u8 = 0x5a;
const REPAIR: u8 = 0x42;
const COMMON: u8 = 0x33;
const STREAM: u8 = 0x77;
const CHUNK: usize = 1024;
const POLL: Duration = Duration::from_millis(10);
const PAUSE: Duration = Duration::from_millis(5);
const DEADLINE: Duration = Duration::from_secs(30);

fn duplicate(workers: usize, rounds: usize, len: usize) {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("store");
    let shared = vec![SHARED; len];
    let barrier = Arc::new(Barrier::new(workers));
    let mut handles = Vec::new();
    for i in 0..workers {
        let barrier = barrier.clone();
        let root = root.clone();
        let shared = shared.clone();
        handles.push(thread::spawn(move || {
            let store = Store::open(root).unwrap();
            barrier.wait();
            let mut results = Vec::new();
            for round in 0..rounds {
                results.push(store.put_blob(ARTIFACT, &shared).unwrap());
                let data = format!("thread {i} round {round}");
                results.push(store.put_blob(ARTIFACT, data.as_bytes()).unwrap());
            }
            results
        }));
    }
    let id = blob_id(ARTIFACT, &shared);
    let mut common = 0;
    let mut distinct = 0;
    for handle in handles {
        for value in handle.join().unwrap() {
            if value.id == id {
                common += usize::from(value.newly_stored);
            } else {
                distinct += usize::from(value.newly_stored);
            }
        }
    }
    let store = Store::open(root).unwrap();
    let scan = store.verify_all().unwrap();
    println!(
        "{common} {distinct} {} {} {} {}",
        store.read_blob(&id).unwrap() == shared,
        scan.is_clean(),
        scan.verified_objects,
        count(&store, TMP)
    );
}

fn record(workers: usize, repair: bool) {
    let (_dir, store) = fixture();
    let (inputs, a, b) = records::inputs(&store);
    if repair {
        let c = store.put_blob(ARTIFACT, b"object code C").unwrap().id;
        store.publish_derivation(&inputs, c).unwrap();
        records::flip(&store, &inputs);
    }
    let barrier = Arc::new(Barrier::new(workers));
    let mut handles = Vec::new();
    for i in 0..workers {
        let barrier = barrier.clone();
        let store = store.clone();
        let inputs = inputs.clone();
        handles.push(thread::spawn(move || {
            let store = if repair {
                store
            } else {
                Store::open(store.root()).unwrap()
            };
            let value = if i.is_multiple_of(2) { a } else { b };
            barrier.wait();
            store.publish_derivation(&inputs, value)
        }));
    }
    let results: Vec<_> = handles.into_iter().map(|h| h.join().unwrap()).collect();
    let winner = store.lookup_derivation(&inputs).unwrap().unwrap();
    let mut new = 0;
    let mut successes = 0;
    let mut conflicts = 0;
    let mut reported_winners = 0;
    let mut proposed_winners = 0;
    for result in results {
        match result {
            Ok(receipt) => {
                new += usize::from(receipt.newly_recorded);
                successes += 1;
                reported_winners += usize::from(receipt.output == winner);
            }
            Err(CasError::DerivationConflict {
                existing, proposed, ..
            }) => {
                conflicts += 1;
                reported_winners += usize::from(existing == winner);
                proposed_winners += usize::from(proposed == winner);
            }
            Err(e) => println!("{e:?}"),
        }
    }
    println!(
        "{new} {successes} {conflicts} {reported_winners} {proposed_winners} {} {}",
        count(&store, QUARANTINE),
        store.verify_all().unwrap().is_clean()
    );
}

fn repair(workers: usize, len: usize, index: usize) {
    let (_dir, store) = fixture();
    let data = vec![REPAIR; len];
    let id = store.put_blob(SOURCE, &data).unwrap().id;
    corrupt(&store.object_path(&id), index);
    let barrier = Arc::new(Barrier::new(workers));
    let mut handles = Vec::new();
    for _ in 0..workers {
        let barrier = barrier.clone();
        let store = store.clone();
        let data = data.clone();
        handles.push(thread::spawn(move || {
            barrier.wait();
            store.put_blob(SOURCE, &data).unwrap()
        }));
    }
    let published: usize = handles
        .into_iter()
        .map(|h| usize::from(h.join().unwrap().newly_stored))
        .sum();
    println!(
        "{published} {} {}",
        store.read_blob(&id).unwrap() == data,
        count(&store, QUARANTINE)
    );
}

struct Stream(Instant);
impl Read for Stream {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if self.0.elapsed() > DEADLINE {
            return Err(io::ErrorKind::TimedOut.into());
        }
        thread::sleep(PAUSE);
        let len = buf.len().min(CHUNK);
        buf[..len].fill(STREAM);
        Ok(len)
    }
}

fn child(root: &Path, request: &str) -> Child {
    Command::new(std::env::current_exe().unwrap())
        .arg(request)
        .env(CHILD_ROOT, root)
        .spawn()
        .unwrap()
}

fn processes(writers: usize, rounds: usize, length: usize) {
    let (_dir, store) = fixture();
    let request = format!("race child {rounds} {length}");
    let children: Vec<_> = (0..writers)
        .map(|_| child(store.root(), &request))
        .collect();
    let statuses = children
        .into_iter()
        .map(|mut c| c.wait().unwrap())
        .filter(|s| s.success())
        .count();
    let common = vec![COMMON; length];
    let id = blob_id(ARTIFACT, &common);
    let report = store.verify_all().unwrap();
    println!(
        "{statuses} {} {} {} {}",
        store.read_blob(&id).unwrap() == common,
        report.is_clean(),
        report.verified_objects,
        count(&store, TMP)
    );
}

fn interrupted() {
    let (_dir, store) = fixture();
    let before = store.verify_all().unwrap();
    let mut child = child(store.root(), "race stream");
    let staging = store.root().join(TMP);
    let start = Instant::now();
    let size = loop {
        let bytes = fs::read_dir(&staging)
            .unwrap()
            .filter_map(|e| fs::metadata(e.ok()?.path()).ok())
            .map(|m| m.len())
            .sum::<u64>();
        if bytes > 0 || start.elapsed() > DEADLINE {
            break bytes;
        }
        thread::sleep(POLL);
    };
    child.kill().unwrap();
    let status = child.wait().unwrap();
    let after = store.verify_all().unwrap();
    println!(
        "{} {} {} {} {} {}",
        size > 0,
        status.success(),
        before.verified_objects,
        after.verified_objects,
        after.is_clean(),
        count(&store, TMP)
    );
    let receipt = store.put_blob(ARTIFACT, b"after crash").unwrap();
    let swept = store.sweep_temporaries(Duration::ZERO).unwrap();
    println!("{} {swept} {}", receipt.newly_stored, count(&store, TMP));
}

pub fn observe(args: &[&str]) {
    let n = |s: &str| s.parse::<usize>().unwrap();
    match args {
        ["duplicate", workers, rounds, len] => duplicate(n(workers), n(rounds), n(len)),
        ["publish", workers] => record(n(workers), false),
        ["repair-record", workers, rounds] => {
            for _ in 0..n(rounds) {
                record(n(workers), true);
            }
        }
        ["repair-blob", workers, rounds, len, index] => {
            for _ in 0..n(rounds) {
                repair(n(workers), n(len), n(index));
            }
        }
        ["processes", workers, rounds, len] => processes(n(workers), n(rounds), n(len)),
        ["interrupt"] => interrupted(),
        ["child", rounds, length] => {
            let store = Store::open(std::env::var_os(CHILD_ROOT).expect("child root")).unwrap();
            for round in 0..n(rounds) {
                store.put_blob(ARTIFACT, &vec![COMMON; n(length)]).unwrap();
                let data = format!("pid {} round {round}", std::process::id());
                store.put_blob(ARTIFACT, data.as_bytes()).unwrap();
            }
        }
        ["stream"] => {
            let store = Store::open(std::env::var_os(CHILD_ROOT).expect("child root")).unwrap();
            store
                .put_blob_reader(ARTIFACT, Stream(Instant::now()))
                .unwrap();
        }
        _ => panic!("unknown concurrent operation"),
    }
}
