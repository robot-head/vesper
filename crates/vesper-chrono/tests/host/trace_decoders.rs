//! Whole-buffer qualification against the independent streaming decoders.
//! Compare complete packets/elements, byte offsets and the first typed error.

pub mod verdict;
use std::cell::RefCell;
use std::collections::HashMap;
use std::fmt::Debug;
use std::hash::{Hash, Hasher};
use std::hint::black_box;
use verdict::{Trace, observe};

use vesper_bench::{BenchCase, Invocation, RunConfig, run_abba};
use vesper_chrono::ete::{ASYNC_LEN, EteDecoder, EteElementAt, EteError};
use vesper_chrono::ipt::{PSB_BYTES, PtDecoder, PtError, PtPacketAt};
use vesper_chrono::trace;

const ASYNC: [u8; ASYNC_LEN] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80];
// PSBEND, MODE.Exec, TIP.PGE with a full IP, compressed TIP, TNT, TSC, CYC.
const PT_STATE: &[u8] = &[
    0x02, 0x23, 0x99, 1, 0xd1, 0, 1, 2, 3, 4, 5, 6, 7, 0x2d, 1, 2, 0x1e, 0x19, 1, 2, 3, 4, 5, 6, 7,
    0x07, 0x02,
];
// Trace Info and Trace On, VMID and context, long and short addresses,
// an exact-match reference, atoms, then full and partial timestamps.
const ETE_STATE: &[u8] = &[
    0x01, 3, 1, 2, 0x04, 0x81, 0xf2, 0xab, 1, 2, 3, 4, 0x9d, 0, 1, 2, 3, 4, 5, 6, 7, 0x95, 0x91, 1,
    0x91, 0xda, 0xf7, 0x02, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x03, 1, 2,
];

type Decode<T, E> = fn(&[u8], bool) -> Result<Vec<T>, E>;

struct Codec<T, E> {
    sync: &'static [u8],
    state: &'static [u8],
    rust: Decode<T, E>,
    vesper: Decode<T, E>,
}

const PT: Codec<PtPacketAt, PtError> = Codec {
    sync: &PSB_BYTES,
    state: PT_STATE,
    rust: |bytes, resync| {
        if resync {
            PtDecoder::sync(bytes)?.collect()
        } else {
            PtDecoder::new(bytes).collect()
        }
    },
    vesper: |bytes, resync| {
        if resync {
            trace::decode_packets(bytes, true)
        } else {
            vesper_chrono::ipt::decode_packets(bytes)
        }
    },
};

const ETE: Codec<EteElementAt, EteError> = Codec {
    sync: &ASYNC,
    state: ETE_STATE,
    rust: |bytes, resync| {
        if resync {
            EteDecoder::sync(bytes)?.collect()
        } else {
            EteDecoder::new(bytes).collect()
        }
    },
    vesper: |bytes, resync| {
        if resync {
            trace::decode_elements(bytes, true)
        } else {
            vesper_chrono::ete::decode_elements(bytes)
        }
    },
};

// A corpus includes hundreds of thousands of complete vectors. Intern
// exact typed results in a common table. Hash collisions are resolved by
// derived structural equality, including every offset and error field.
// Each nonzero symbol encodes a distinct result, with bit 0 denoting Ok.
#[derive(PartialEq, Eq)]
struct Outcome<T, E>(Result<Vec<T>, E>);

impl<T: Hash, E> Hash for Outcome<T, E> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match &self.0 {
            Ok(records) => records.hash(state),
            Err(error) => std::mem::discriminant(error).hash(state),
        }
    }
}

struct Symbols<T, E>(HashMap<Outcome<T, E>, u64>);

impl<T: Eq + Hash, E: Eq> Symbols<T, E> {
    fn new() -> Self {
        Self(HashMap::new())
    }

    fn intern(&mut self, result: Result<Vec<T>, E>) -> u64 {
        let next = self.0.len() as u64 + 1;
        let tag = (next << 1) | u64::from(result.is_ok());
        *self.0.entry(Outcome(result)).or_insert(tag)
    }
}

struct Corpus<T, E> {
    symbols: Symbols<T, E>,
    facts: Trace,
    count: usize,
}

impl<T: Eq + Hash, E: Eq> Corpus<T, E> {
    fn observe(&mut self, codec: &Codec<T, E>, bytes: &[u8], resync: bool) {
        self.facts
            .num(self.symbols.intern((codec.rust)(bytes, resync)));
        self.facts
            .num(self.symbols.intern((codec.vesper)(bytes, resync)));
        self.count += 1;
    }
}

impl<T: Eq + Hash + Debug, E: Eq + Debug> Codec<T, E> {
    fn qualify(&self, name: &str) {
        let mut corpus = Corpus {
            symbols: Symbols::new(),
            facts: Trace::default(),
            count: 0,
        };
        const LEAD_IN: &[u8] = &[0x82, 0x02, 0x82, 0, 0, 0x55];
        const CONTINUATION_BYTES: usize = 16;
        // Leave out the sync marker entirely. Strict decoding reports the
        // offending leading packet; scan mode reports a missing marker.
        for header in u16::MIN..=u16::MAX {
            let raw = header.to_le_bytes();
            corpus.observe(self, &raw, false);
            corpus.observe(self, &raw, true);
        }
        // Hit the same packet headers with and without prior decoding state.
        // The tails distinguish missing bytes, terminating zero fields and
        // unterminated continuation or overflowing cycle-count fields.
        let layouts = [
            (&[][..], &[][..]),
            (self.state, self.state),
            (self.state, &[0; CONTINUATION_BYTES][..]),
            (self.state, &[0xff; CONTINUATION_BYTES][..]),
        ];
        for (history, tail) in layouts {
            corpus.symbols = Symbols::new();
            let mut bytes = [LEAD_IN, self.sync, history].concat();
            let header_at = bytes.len();
            bytes.extend_from_slice(&u16::MIN.to_le_bytes());
            let tail_at = bytes.len();
            bytes.extend_from_slice(tail);

            for header in u16::MIN..=u16::MAX {
                bytes[header_at..tail_at].copy_from_slice(&header.to_le_bytes());
                corpus.observe(self, &bytes[LEAD_IN.len()..], false);
                corpus.observe(self, &bytes, true);
            }
        }

        // A damaged first sync may expose a later sync. Exercise that case
        // and state transitions spanning two synchronized regions.
        let mut bytes = [self.sync, self.state, self.sync, self.state].concat();
        for resync in [false, true] {
            corpus.observe(self, &bytes, resync);
            for cut in 0..bytes.len() {
                corpus.observe(self, &bytes[..cut], resync);
                for bit in 0..u8::BITS {
                    bytes[cut] ^= 1 << bit;
                    corpus.observe(self, &bytes, resync);
                    bytes[cut] ^= 1 << bit;
                }
            }
        }
        corpus.facts.verdict(name);
        println!(
            "flip-gate differential differences=0 cases={}",
            corpus.count
        );
    }

    fn time(&self, facts: &mut Trace, workload: &str) {
        const RECORDS: usize = 128;
        let bytes = [self.sync, self.state.repeat(RECORDS).as_slice()].concat();
        let expected = (self.rust)(&bytes, false).unwrap();
        facts.count(expected.len());
        let mut symbols = Symbols::<T, E>::new();
        facts.num(symbols.intern(Ok(expected)));
        let observations = RefCell::new((symbols, Vec::new()));
        let arm = |decode| DecodeArm {
            decode,
            bytes: &bytes,
            observations: &observations,
        };
        let config = RunConfig {
            epochs: 30,
            warmup_epochs: 2,
            operations_per_window: 8,
            max_total_calls: 100_000,
            max_elapsed_nanos: 600_000_000_000,
            layout_seed: 1,
        };
        let report = run_abba(config, &mut arm(self.rust), &mut arm(self.vesper)).unwrap();
        let pairs = report
            .pairs()
            .iter()
            .map(|pair| format!("{}:{}", pair.baseline_total(), pair.candidate_total()))
            .collect::<Vec<_>>();
        let (_, symbols) = observations.into_inner();
        facts.count(pairs.len());
        facts.words(&symbols);
        println!("flip-gate pairs {workload} {}", pairs.join(" "));
    }
}

struct DecodeArm<'a, T, E> {
    decode: Decode<T, E>,
    bytes: &'a [u8],
    observations: &'a RefCell<(Symbols<T, E>, Vec<u64>)>,
}

impl<T: Eq + Hash, E: Eq> BenchCase for DecodeArm<'_, T, E> {
    type Input = ();
    type Output = Vec<T>;
    type Error = E;

    fn setup(&mut self, _: Invocation) -> Result<(), E> {
        Ok(())
    }

    fn run(&mut self, (): ()) -> Result<Vec<T>, E> {
        (self.decode)(black_box(self.bytes), false)
    }

    fn teardown(&mut self, actual: Vec<T>) -> Result<(), E> {
        let (symbols, raw) = &mut *self.observations.borrow_mut();
        raw.push(symbols.intern(Ok(actual)));
        Ok(())
    }
}

#[test]
fn pt_matches_streaming_decoder() {
    PT.qualify("pt_matches_streaming_decoder");
}

#[test]
fn ete_matches_streaming_decoder() {
    ETE.qualify("ete_matches_streaming_decoder");
}

observe!(
    #[ignore = "release timing"]
    abba_pt,
    facts,
    {
        PT.time(&mut facts, "pt");
    }
);

observe!(
    #[ignore = "release timing"]
    abba_ete,
    facts,
    {
        ETE.time(&mut facts, "ete");
    }
);
