//! `lean/BeaconRedaction.lean`: source hygiene always; with `VESPER_LEAN` set
//! (as in CI) compile it, audit every theorem's axioms, and compare the Lean
//! `exportAttr` model under the `redact` policy with the Rust exporter on
//! generated attribute sets, through a full OTAP encode and decode.
//!
//! Anvil checks Lean's source and axiom inventory, fixture output, and
//! the independently observed OTAP wire bytes.

use std::path::PathBuf;

use vesper_beacon::*;
use vesper_beacon_arrow::otap::*;

pub mod observe;
use observe::Trace;
const CASES: usize = 500;
const SOURCE: &str = "redaction-source";
const EXAMPLES: &str = "redaction-examples";
const NESTED: &str = "redaction-nested";

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean")
}

#[test]
fn lean_source_has_no_escape_hatches_and_audits_every_theorem() {
    let mut t = Trace::default();
    t.bytes(&std::fs::read(root().join("BeaconRedaction.lean")).expect("read model"));
    t.verdict(SOURCE);
}

struct Case {
    /// (public?, key, value)
    attrs: Vec<(bool, &'static str, String)>,
}

fn generate(cases: usize) -> Vec<Case> {
    let mut state = 0x6265_6163_6f6e_0001u64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    const KEYS: [&str; 8] = [
        "user.email",
        "user.id",
        "route",
        "auth",
        "ip",
        "tenant",
        "card",
        "session",
    ];
    const ALPHABET: &[u8] = b"abcdefghijklmnopqrstuvwxyz0123456789@.-_";
    (0..cases)
        .map(|_| {
            let mut keys: Vec<&'static str> = KEYS.to_vec();
            let n = (next() % 6) as usize;
            let attrs = (0..n)
                .map(|_| {
                    let key = keys.remove((next() % keys.len() as u64) as usize);
                    let len = 1 + (next() % 24) as usize;
                    let value: String = (0..len)
                        .map(|_| ALPHABET[(next() % ALPHABET.len() as u64) as usize] as char)
                        .collect();
                    (next() % 2 == 0, key, value)
                })
                .collect();
            Case { attrs }
        })
        .collect()
}

/// Rust result in the fixture's output format: encode with the real
/// exporter, decode the OTAP batch, render the attributes.
fn rust_render(
    t: &mut Trace,
    case: &Case,
    encoder: &mut TraceEncoder,
    decoder: &mut OtapDecoder,
) -> String {
    let pool = SpanPool::<1>::new(1, core::num::NonZeroU64::new(1).unwrap(), 0).unwrap();
    let mut ring = TelemetryRing::<1>::default();
    pool.start_span(None, SpanSchema::Request, 0, 0)
        .unwrap()
        .finish_ok(&mut ring, 1, PrimaryAttribute::None)
        .unwrap();
    let mut span = OtapSpan::from(ring.records().next().unwrap());
    for (public, key, value) in &case.attrs {
        if *public {
            // Static vocabulary for the test only.
            let value: &'static str = Box::leak(value.clone().into_boxed_str());
            span.attributes.insert(key, value).unwrap();
        } else {
            span.attributes
                .insert_pii(key, Pii::new(value.clone()), &PiiPolicy::Redact)
                .unwrap();
        }
    }
    let batch = encoder.encode_spans(&[span]).unwrap();
    t.bytes(&vesper_beacon_arrow::otap::proto::ProtoMessage::encode_to_vec(&batch));
    for (public, key, value) in &case.attrs {
        t.words(&[u64::from(*public)]);
        t.bytes(key.as_bytes());
        t.bytes(value.as_bytes());
    }
    let decoded = decoder.decode(&batch).unwrap();
    decoded.spans[0]
        .attributes
        .iter()
        .map(|(k, v)| match v {
            DecodedValue::Str(s) => format!("{k}={s}"),
            other => panic!("unexpected value {other:?}"),
        })
        .collect::<Vec<_>>()
        .join(" ")
}

#[test]
fn lean_model_compiles_and_matches_rust_redaction() {
    if std::env::var_os("VESPER_LEAN").is_none() {
        eprintln!("VESPER_LEAN unset; Lean compilation and differential skipped");
        return;
    }
    let mut t = Trace::default();
    t.bytes(&std::fs::read(root().join("BeaconRedaction.lean")).expect("read model"));
    t.bytes(&std::fs::read(root().join("BeaconRedaction/Fixture.lean")).expect("read fixture"));
    t.bytes(
        std::env::temp_dir()
            .to_str()
            .expect("temporary directory")
            .as_bytes(),
    );
    // Dictionaries grow by deltas across all cases.
    let mut encoder = TraceEncoder::new(EncoderConfig::default());
    let mut decoder = OtapDecoder::default();
    let cases = generate(CASES);
    t.words(&[cases.len() as u64]);
    for case in cases {
        t.words(&[case.attrs.len() as u64]);
        if !case.attrs.is_empty() {
            let rendered = rust_render(&mut t, &case, &mut encoder, &mut decoder);
            t.bytes(rendered.as_bytes());
        }
    }
    t.verdict(EXAMPLES);
}

/// The run-time counterpart of `exported_texts_public` on real bytes: PII
/// leaves inside slices and maps go through the policy, so neither the
/// encoded OTAP batch nor its CBOR payload carries them, and the
/// decoded value holds the marker where the model's `exportVal` does.
#[test]
fn structured_pii_leaves_never_reach_the_wire() {
    let secret = "alice@example.com";
    let leaf = || PiiPolicy::Redact.apply(Pii::new(secret.to_owned()));
    let value = AttributeValue::map([
        ("route", AttributeValue::Static("/login")),
        ("email", leaf()),
        (
            "history",
            AttributeValue::slice([leaf(), AttributeValue::Int(3)]).unwrap(),
        ),
    ])
    .unwrap();
    let pool = SpanPool::<1>::new(1, core::num::NonZeroU64::new(1).unwrap(), 0).unwrap();
    let mut ring = TelemetryRing::<1>::default();
    pool.start_span(None, SpanSchema::Request, 0, 0)
        .unwrap()
        .finish_ok(&mut ring, 1, PrimaryAttribute::None)
        .unwrap();
    let mut span = OtapSpan::from(ring.records().next().unwrap());
    span.attributes.insert_value("user", value).unwrap();
    let batch = TraceEncoder::new(EncoderConfig::default())
        .encode_spans(std::slice::from_ref(&span))
        .unwrap();
    let wire = vesper_beacon_arrow::otap::proto::ProtoMessage::encode_to_vec(&batch);
    let decoded = OtapDecoder::default().decode(&batch).unwrap();
    let mut t = Trace::default();
    t.bytes(&wire);
    t.bytes(secret.as_bytes());
    t.bytes(format!("{:?}", decoded.spans[0].attributes).as_bytes());
    t.verdict(NESTED);
}
