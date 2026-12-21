pub mod verdict;
use std::io::Write;
use std::path::{Path, PathBuf};
use verdict::{Trace, observe};

use vesper_chrono::{HopKind, ObligationHop, ObligationLineage};

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean")
}

observe!(
    lean_source_has_no_escape_hatches_and_audits_every_theorem,
    trace,
    {
        trace.bytes(&std::fs::read(root().join("ChronoReplay.lean")).expect("read model"));
    }
);

fn lineage_observations(trace: &mut Trace, log: &[(&'static str, u64)]) {
    let mut lineage = ObligationLineage::new();
    for (i, (kind, id)) in log.iter().enumerate() {
        let kind = match *kind {
            "mint" => HopKind::Mint { parent: None },
            "move" => HopKind::SinkMove,
            "proj" => HopKind::Projection { place_hash: 1 },
            "handoff" => HopKind::ChannelHandoff { to_fiber: 2 },
            "discharge" => HopKind::UnpackDischarge,
            "leak" => HopKind::Leak,
            _ => unreachable!(),
        };
        let hop = ObligationHop {
            lamport_seq: i as u64 + 1,
            fiber_id: 0,
            source_span_id: 0,
            kind,
        };
        if lineage.record(*id, hop).is_err() {
            trace.num(0);
            return;
        }
    }
    trace.num(1);
    trace.num(u64::from(lineage.audit_complete()));
    trace.count(lineage.len());
    for id in 1..=lineage.len() as u64 {
        trace.push(lineage.status(id).unwrap());
    }
}

/// Logs with monotonically minted ids (the Rust invariant the model does not
/// state), mixing valid hops with unknown ids, hops after a terminal and
/// double mints.
fn generate(cases: usize) -> Vec<Vec<(&'static str, u64)>> {
    let mut state = 0x00c4_0e0f_1a2b_3c4du64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let kinds = ["move", "proj", "handoff", "discharge", "leak"];
    (0..cases)
        .map(|_| {
            let mut log = Vec::new();
            let mut minted = 0u64;
            let len = 1 + next() % 12;
            for _ in 0..len {
                let r = next() % 100;
                if r < 30 || minted == 0 && r < 80 {
                    minted += 1;
                    log.push(("mint", minted));
                } else if r < 33 && minted > 0 {
                    log.push(("mint", 1 + next() % minted)); // double mint
                } else {
                    let id = 1 + next() % (minted + 1); // may be unminted
                    log.push((kinds[(next() % 5) as usize], id));
                }
            }
            log
        })
        .collect()
}

fn lean_path(lean: &str, dir: &Path) -> std::ffi::OsString {
    let mut paths = vec![dir.to_path_buf()];
    if let Ok(out) = std::process::Command::new(lean)
        .arg("--print-libdir")
        .output()
        && out.status.success()
    {
        let lib = String::from_utf8_lossy(&out.stdout).trim().to_string();
        if !lib.is_empty() {
            paths.push(PathBuf::from(lib));
        }
    }
    std::env::join_paths(paths).expect("LEAN_PATH")
}

observe!(lean_model_compiles_and_matches_rust_lineage, trace, {
    let Ok(lean) = std::env::var("VESPER_LEAN") else {
        eprintln!("VESPER_LEAN unset; Lean compilation and differential skipped");
        return;
    };
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("vesper-chrono-{}-{nanos}", std::process::id()));
    std::fs::create_dir(&dir).expect("private Lean output directory");
    struct Cleanup(PathBuf);
    impl Drop for Cleanup {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
    let _cleanup = Cleanup(dir.clone());

    let compiled = std::process::Command::new(&lean)
        .current_dir(root())
        .arg("-o")
        .arg(dir.join("ChronoReplay.olean"))
        .arg("ChronoReplay.lean")
        .output()
        .expect("spawn Lean");
    trace.num(u64::from(compiled.status.success()));
    trace.bytes(&compiled.stdout);
    trace.bytes(&compiled.stderr);
    if compiled.status.success() {
        let logs = generate(2_000);
        let input: String = logs
            .iter()
            .map(|log| {
                log.iter()
                    .map(|(k, id)| format!("{k}:{id}"))
                    .collect::<Vec<_>>()
                    .join(" ")
                    + "\n"
            })
            .collect();
        let mut child = std::process::Command::new(&lean)
            .env("LEAN_PATH", lean_path(&lean, &dir))
            .arg("--run")
            .arg(root().join("ChronoReplay/Fixture.lean"))
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .expect("spawn Lean");
        let mut stdin = child.stdin.take().expect("stdin");
        let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
        let output = child.wait_with_output().expect("wait for Lean");
        writer.join().expect("writer").expect("write stdin");
        trace.num(u64::from(output.status.success()));
        trace.bytes(&output.stdout);
        trace.bytes(&output.stderr);
        for log in &logs {
            lineage_observations(&mut trace, log);
        }
    }
});
