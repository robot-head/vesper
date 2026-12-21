use vesper_codegen_verified::seed::*;

fn read(op: &str, bytes: &[u8]) -> Result<(), SeedError> {
    if op == "seed" {
        let lock = SeedLock::parse(bytes)?;
        let roundtrip = SeedLock::parse(lock.to_toml().as_bytes())?;
        println!(
            "{} {} {} {} {}",
            lock == roundtrip,
            lock.seed.corpus_programs,
            lock.reproducibility.corpus_objects_identical,
            lock.ddc_semantic.results_agree,
            lock.ddc_semantic.path_b_results
        );
    } else {
        let mut halves = bytes.splitn(2, |b| *b == 0);
        let left = halves.next().unwrap();
        let right = halves.next().unwrap_or(left);
        if op == "objects" {
            let a = ObjectManifest::from_objects(&super::files(left))?;
            let b = ObjectManifest::from_objects(&super::files(right))?;
            a.require_identical(&b)?;
            println!("{}", a.digest() == b.digest());
        } else {
            let a = ResultTranscript::parse(left)?;
            let b = ResultTranscript::parse(right)?;
            a.require_agreement(&b)?;
            println!("{} {}", a.digest() == b.digest(), a.digest());
            print!("{}", a.canonical());
        }
    }
    Ok(())
}

pub(super) fn measure(op: &str, bytes: &[u8]) {
    match read(op, bytes) {
        Ok(()) => (),
        Err(SeedError::Syntax { .. }) => println!("Syntax"),
        Err(e) => println!("{e:?}"),
    }
}
