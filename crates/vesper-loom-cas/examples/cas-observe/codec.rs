//! Serialize native API results using their public Debug/Display formats.
//! The Vesper caller supplies each operation, argument and edit.

use std::str::FromStr;
use vesper_loom_cas::{DerivationInputs, Digest, Domain, ObjectId, Tree, blob_id, validate_name};

const SOURCE: u64 = 0;
const INTERFACE: u64 = 1;
const ARTIFACT: u64 = 2;
const SCHEMA: usize = 4;
const OUTPUT_DOMAIN: usize = 8;
const OBJECT_BYTES: usize = 34;
pub(crate) const TREE_HEADER: &[u8] = b"VLTR\x01\0\0\0";
const DIRECTORY: u64 = 0;
const WRONG_KIND: u64 = 1;
const FILE: u64 = 2;

pub(crate) struct Input<'a>(pub(crate) &'a [u8]);

impl<'a> Input<'a> {
    pub(crate) fn word(&mut self) -> u64 {
        u64::from_le_bytes(
            self.0
                .split_off(..size_of::<u64>())
                .unwrap()
                .try_into()
                .unwrap(),
        )
    }

    pub(crate) fn bytes(&mut self) -> &'a [u8] {
        let len = self.word() as usize;
        self.0.split_off(..len).unwrap()
    }

    fn text(&mut self) -> &'a str {
        std::str::from_utf8(self.bytes()).unwrap()
    }

    fn domain(&mut self) -> Domain {
        match self.word() {
            SOURCE => Domain::Source,
            INTERFACE => Domain::Interface,
            ARTIFACT => Domain::Artifact,
            _ => panic!("unknown domain"),
        }
    }

    // Edits address the actual encoded length, which only the host sees.
    fn edits(&mut self, bytes: &[u8]) -> [Vec<u8>; 4] {
        let mut flipped = bytes.to_vec();
        let at = (self.word() % bytes.len() as u64) as usize;
        flipped[at] = self.word() as u8;
        let cut = (self.word() % bytes.len() as u64) as usize;
        let mut longer = bytes.to_vec();
        longer.push(self.word() as u8);
        [bytes.to_vec(), flipped, bytes[..cut].to_vec(), longer]
    }

    fn name(&mut self) {
        let raw = self.bytes();
        match std::str::from_utf8(raw) {
            Ok(s) => println!("name {s:?} {:?}", validate_name(s)),
            Err(_) => println!("name {raw:?} not utf8"),
        }
    }

    fn object(&mut self) {
        let d = self.domain();
        let bytes = self.bytes();
        let shown = blob_id(d, bytes).to_string();
        println!(
            "blob {d:?} {bytes:?} {shown} {:?}",
            ObjectId::from_str(&shown)
        );
        let tree = shown.replace(":blob:", ":tree:");
        println!("tree id {:?}", ObjectId::from_str(&tree));
        for m in self.edits(shown.as_bytes()) {
            if let Ok(s) = String::from_utf8(m) {
                println!("id {s:?} {:?}", ObjectId::from_str(&s));
                let hex = s.rsplit(':').next().unwrap_or("");
                println!("hex {:?}", Digest::from_hex(hex));
            }
        }
    }

    fn tree(&mut self) {
        let d = self.domain();
        let mut tree = Tree::new(d);
        for _ in 0..self.word() {
            let name = self.text();
            let result = match self.word() {
                DIRECTORY => {
                    let mut child = Tree::new(d);
                    let file = self.text();
                    let _ = child.insert_file(
                        file,
                        blob_id(d, file.as_bytes()),
                        file.len() as u64,
                        false,
                    );
                    tree.insert_dir(name, child.id())
                }
                WRONG_KIND => tree.insert_dir(name, blob_id(d, self.bytes())),
                FILE => tree.insert_file(
                    name,
                    blob_id(self.domain(), name.as_bytes()),
                    self.word(),
                    self.word() != 0,
                ),
                _ => panic!("unknown tree operation"),
            };
            println!("insert {name:?} {result:?}");
        }
        let bytes = tree.encode();
        println!("tree {bytes:?} {}", tree.id());
        for m in self.edits(&bytes) {
            println!("decode {:?}", Tree::decode(d, &m));
        }
        println!("decode1 {:?}", Tree::decode(d, self.bytes()));
        let a = self.text();
        let b = if self.word() != 0 {
            a.to_uppercase()
        } else {
            self.text().to_owned()
        };
        let mut names = [a, b.as_str()];
        if self.word() != 0 {
            names.sort();
        }
        let payload = self.bytes();
        let mut two = TREE_HEADER.to_vec();
        two.extend_from_slice(&(names.len() as u64).to_le_bytes());
        for n in names {
            two.extend_from_slice(&(n.len() as u16).to_le_bytes());
            two.extend_from_slice(n.as_bytes());
            two.extend_from_slice(payload);
        }
        println!("decode2 {:?}", Tree::decode(d, &two));
    }

    fn derivation(&mut self) {
        let mut v = DerivationInputs::new(self.domain(), self.text(), self.text());
        if self.word() != 0 {
            v = v.with_target(self.text());
        }
        for _ in 0..self.word() {
            v = v.with_option(self.text(), self.text());
        }
        for _ in 0..self.word() {
            let name = self.text();
            v = v.with_input(name, blob_id(self.domain(), name.as_bytes()));
        }
        let encoded = v.encode();
        println!("drv {v:?} {encoded:?} {:?}", v.key().map(|k| k.to_string()));
        if self.word() == 0 {
            return;
        }
        let bytes = encoded.expect("missing encoded input to decoder");
        let mut source = bytes.clone();
        source[OUTPUT_DOMAIN] = self.word() as u8;
        println!("decode-src {:?}", DerivationInputs::decode(&source));
        for m in self.edits(&bytes) {
            println!("decode {:?}", DerivationInputs::decode(&m));
        }
        for at in [SCHEMA, OUTPUT_DOMAIN] {
            let mut m = bytes.clone();
            let value = self.word() as u8;
            m[at] = value;
            println!("decode-at {at} {value} {:?}", DerivationInputs::decode(&m));
        }
        let id_at = bytes.len() - OBJECT_BYTES + self.word() as usize;
        let mut m = bytes.clone();
        m[id_at] = self.word() as u8;
        println!("decode-id {:?}", DerivationInputs::decode(&m));
    }

    fn reordered(&mut self) {
        let k1 = self.text();
        let k2 = self.text();
        let name = self.text();
        let id = blob_id(self.domain(), self.bytes());
        let mut bytes = DerivationInputs::new(self.domain(), self.text(), self.text())
            .with_input(name, id)
            .encode()
            .unwrap();
        let at = self.word() as usize;
        let count = size_of::<u32>();
        bytes.splice(at..at + count, self.bytes().iter().copied());
        println!("unsorted {k1} {k2} {:?}", DerivationInputs::decode(&bytes));
    }
}

pub fn observe(section: &str) {
    let bytes = std::fs::read("packet").unwrap();
    let mut input = Input(&bytes);
    while !input.0.is_empty() {
        match section {
            "names" => input.name(),
            "objects" => input.object(),
            "id" => {
                let s = input.text();
                println!("id {s:?} {:?}", ObjectId::from_str(s));
            }
            "trees" => input.tree(),
            "derivations" => input.derivation(),
            "maps" => input.reordered(),
            "strings" => println!("strings {:?}", DerivationInputs::decode(input.bytes())),
            _ => panic!("unknown codec request"),
        }
    }
}
