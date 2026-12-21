pub mod verdict;
use verdict::observe;
use vesper_forge_runner::{quote_key, quote_record::RawRecord};
use vesper_loom_sandbox::{
    quote_transport as q,
    transport::{Diagnostic, Severity, TokenKind},
};
const PREFIX_BYTES: usize = 8;
const VERSION_OFFSET: usize = 4;
const FIRST_SPAN_PAYLOAD: usize = 76;
const FIRST_ITEM_TAGS: std::ops::Range<usize> = 72..76;
const ITEM_COUNT: std::ops::Range<usize> = 56..60;
const FIRST_TEXT_BYTE: usize = 101;

fn record() -> RawRecord {
    RawRecord {
        key: [7; 32],
        fuel_consumed: 19,
        peak_memory_bytes: 65536,
        outcome: q::Outcome {
            items: vec![
                q::Item::Generated(q::GeneratedToken {
                    kind: TokenKind::IntLiteral,
                    text: "42".into(),
                    reported_span: None,
                    claimed_def: None,
                }),
                q::Item::InputSlot(0),
            ],
            diagnostics: vec![Diagnostic {
                severity: Severity::Note,
                message: "😀note".into(),
                span: None,
            }],
        },
        stdout: b"out".to_vec(),
        stderr: vec![],
    }
}
observe!(
    actual_wire_record_roundtrip_every_truncation_and_canonical_tail,
    facts,
    {
        let record = record();
        let bytes = record.encode(q::Limits::default(), 1, 1024).unwrap();
        facts.words(&[u64::from_le_bytes(
            bytes[..PREFIX_BYTES].try_into().unwrap(),
        )]);
        facts.push(RawRecord::decode(&bytes, q::Limits::default(), 1, 1024).unwrap());
        facts.push(&record);
        facts.count(bytes.len());
        for end in 0..bytes.len() {
            facts.flag(RawRecord::decode(&bytes[..end], q::Limits::default(), 1, 1024).is_err());
        }
        let mut trailing = bytes.clone();
        trailing.push(0);
        facts.push(RawRecord::decode(&trailing, q::Limits::default(), 1, 1024).unwrap_err());
        let mut wrong = bytes.clone();
        wrong[VERSION_OFFSET] = 2;
        facts.push(RawRecord::decode(&wrong, q::Limits::default(), 1, 1024).unwrap_err());
        facts.flag(RawRecord::decode(&bytes, q::Limits::default(), 0, 1024).is_err());
    }
);
observe!(
    independent_single_slot_vector_and_unused_metadata_are_canonical,
    facts,
    {
        let mut bytes = b"VFRQ\x01\0\0\0".to_vec();
        bytes.extend([0; 32]);
        bytes.extend(0u64.to_le_bytes());
        bytes.extend(0u64.to_le_bytes());
        bytes.extend(1u32.to_le_bytes());
        bytes.extend(0u32.to_le_bytes());
        bytes.extend(0u32.to_le_bytes());
        bytes.extend(0u32.to_le_bytes());
        bytes.extend([1, 0, 0, 0, 0]);
        let decoded = RawRecord::decode(&bytes, q::Limits::default(), 1, 0).unwrap();
        facts.push(&decoded.outcome.items);
        facts.bytes(&decoded.encode(q::Limits::default(), 1, 0).unwrap());
        facts.bytes(&bytes);
        let mut bad = record().encode(q::Limits::default(), 1, 1024).unwrap();
        bad[FIRST_SPAN_PAYLOAD] = 1; // first generated span payload nonzero while has-span=0
        facts.push(RawRecord::decode(&bad, q::Limits::default(), 1, 1024).unwrap_err());
    }
);
observe!(
    malformed_tags_counts_utf8_and_budget_fail_before_output,
    facts,
    {
        let bytes = record().encode(q::Limits::default(), 1, 1024).unwrap();
        for offset in FIRST_ITEM_TAGS {
            let mut bad = bytes.clone();
            bad[offset] = 255;
            facts.flag(RawRecord::decode(&bad, q::Limits::default(), 1, 1024).is_err());
        }
        let mut count = bytes.clone();
        count[ITEM_COUNT].copy_from_slice(&u32::MAX.to_le_bytes());
        facts.flag(RawRecord::decode(&count, q::Limits::default(), 1, 1024).is_err());
        facts.flag(
            RawRecord::decode(
                &bytes,
                q::Limits {
                    max_work: 1,
                    ..q::Limits::default()
                },
                1,
                1024,
            )
            .is_err(),
        );
        facts.flag(
            RawRecord::decode(
                &bytes,
                q::Limits {
                    max_record_bytes: bytes.len() - 1,
                    ..q::Limits::default()
                },
                1,
                1024,
            )
            .is_err(),
        );
        facts.flag(RawRecord::decode(&bytes, q::Limits::default(), 1, 2).is_err());
        let mut utf8 = bytes.clone();
        utf8[FIRST_TEXT_BYTE] = 0xff;
        facts.push(RawRecord::decode(&utf8, q::Limits::default(), 1, 1024).unwrap_err());
        let mut error = record();
        error.outcome.diagnostics[0].severity = Severity::Error;
        facts.push(error.encode(q::Limits::default(), 1, 1024).unwrap_err());
    }
);
fn invocation() -> q::Invocation {
    q::Invocation {
        protocol_version: 1,
        kind: q::MacroKind::ProcMacro,
        entry: "identity".into(),
        args: vec![],
        slots: vec![q::InputSlot {
            category: q::Category::Expr,
            tokens: vec![q::InputToken {
                kind: TokenKind::Ident,
                text: "x".into(),
                reported_span: None,
            }],
        }],
    }
}
observe!(
    invocation_encoding_binds_order_boundaries_profile_and_size,
    facts,
    {
        let mut inv = invocation();
        let bytes = quote_key::canonical_invocation(&inv, q::Limits::default()).unwrap();
        facts.words(&[u64::from_le_bytes(
            bytes[..PREFIX_BYTES].try_into().unwrap(),
        )]);
        let mut other = inv.clone();
        other.slots.push(other.slots[0].clone());
        facts.bytes(&bytes);
        facts.bytes(&quote_key::canonical_invocation(&other, q::Limits::default()).unwrap());
        inv.args.push("x".into());
        facts.bytes(&bytes);
        facts.bytes(&quote_key::canonical_invocation(&inv, q::Limits::default()).unwrap());
        facts.flag(
            quote_key::canonical_invocation(
                &inv,
                q::Limits {
                    max_invocation_bytes: 1,
                    ..q::Limits::default()
                },
            )
            .is_err(),
        );
    }
);
