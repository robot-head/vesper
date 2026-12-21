//! Derivation inputs and lifecycle observations for the store.
use crate::store::{ARTIFACT, SOURCE, corrupt, fixture, status, writable};
use std::fs;
use vesper_loom_cas::{DerivationInputs, Domain, ObjectId, Store, blob_id};

const SHARD: usize = 2;
const SOURCE_NAME: &str = "source";
const INTERFACE_NAME: &str = "interface";

pub fn inputs(store: &Store) -> (DerivationInputs, ObjectId, ObjectId) {
    let src = store.put_blob(SOURCE, b"fn f() -> i64 { 1 }").unwrap();
    let iface = store.put_blob(Domain::Interface, b"fn f() -> i64").unwrap();
    let inputs = DerivationInputs::new(ARTIFACT, "vesper-codegen-clif", "0.1.0")
        .with_target("x86_64-unknown-linux-gnu")
        .with_option("abi", "AbiLayoutV1")
        .with_input(INTERFACE_NAME, iface.id)
        .with_input(SOURCE_NAME, src.id);
    let a = store.put_blob(ARTIFACT, b"object code A").unwrap();
    let b = store.put_blob(ARTIFACT, b"object code B").unwrap();
    (inputs, a.id, b.id)
}

pub fn flip(store: &Store, value: &DerivationInputs) {
    let hex = value.key().unwrap().0.to_hex();
    let record = store
        .root()
        .join("derivations/v1")
        .join(&hex[..SHARD])
        .join(&hex);
    let size = fs::metadata(&record).unwrap().len();
    corrupt(&record, (size - 1) as usize);
}

pub fn observe(ops: &[&str]) {
    let (_dir, store) = fixture();
    let (input, a, b) = inputs(&store);
    let mut current = a;
    let mut args = ops.iter().copied();
    while let Some(op) = args.next() {
        match op {
            "find" => match store.lookup_derivation(&input) {
                Ok(Some(output)) => println!("Hit({})", output == current),
                Ok(None) => println!("Miss"),
                Err(e) => println!("{}", status::<()>(Err(e), current)),
            },
            "bad-domain" => {
                let iface = input.inputs[INTERFACE_NAME];
                println!("{}", status(store.publish_derivation(&input, iface), iface));
            }
            "bad-input" => {
                let absent = blob_id(ARTIFACT, b"never stored");
                let invalid = input.clone().with_input("extra", absent);
                println!("{}", status(store.publish_derivation(&invalid, a), absent));
            }
            "bad-output" => {
                let absent = blob_id(ARTIFACT, b"ghost");
                println!(
                    "{}",
                    status(store.publish_derivation(&input, absent), absent)
                );
            }
            "publish" => {
                current = match args.next() {
                    Some("a") => a,
                    Some("b") => b,
                    _ => panic!("unknown output"),
                };
                let write = store.publish_derivation(&input, current).unwrap();
                println!(
                    "{} {} {}",
                    write.newly_recorded,
                    write.key == input.key().unwrap(),
                    write.output == current
                );
            }
            "body" => {
                let body = store
                    .put_blob(SOURCE, &fs::read("packet").unwrap())
                    .unwrap();
                let changed = input.clone().with_input(SOURCE_NAME, body.id);
                println!("{}", store.lookup_derivation(&changed).unwrap().is_some());
            }
            "target" => {
                let changed = input.clone().with_target(args.next().unwrap());
                println!("{}", store.lookup_derivation(&changed).unwrap().is_some());
            }
            "flip" => flip(&store, &input),
            "corrupt-count" => {
                println!("{}", store.verify_all().unwrap().corrupt_derivations.len())
            }
            "remove" => {
                let path = store.object_path(&current);
                writable(&path);
                fs::remove_file(path).unwrap();
            }
            _ => panic!("invalid record observation {op}"),
        }
    }
}
