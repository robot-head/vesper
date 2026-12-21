pub mod verdict;
use verdict::observe;
use vesper_loom_sandbox::{
    quote_transport as q,
    transport::{Delimiter, Severity, TokenKind as K},
};
fn limits() -> q::Limits {
    q::Limits::default()
}
fn packed(text: &[u8]) -> q::PackedResult {
    q::PackedResult {
        items: vec![q::PackedItem::Generated(q::PackedGenerated {
            kind: K::Ident,
            text: q::Slice {
                offset: 0,
                len: text.len() as u32,
            },
            reported_span: None,
            claimed_def: None,
        })],
        text: text.to_vec(),
        ..Default::default()
    }
}
fn invocation() -> q::Invocation {
    q::Invocation {
        protocol_version: q::PROTOCOL_VERSION,
        kind: q::MacroKind::ProcMacro,
        entry: "quote".into(),
        args: vec![],
        slots: vec![q::InputSlot {
            category: q::Category::Expr,
            tokens: vec![q::InputToken {
                kind: K::Ident,
                text: "x".into(),
                reported_span: None,
            }],
        }],
    }
}
observe!(genuine_packed_claims_and_current_input_ordinals, facts, {
    let mut p = packed(b"xnote");
    if let q::PackedItem::Generated(t) = &mut p.items[0] {
        t.text.len = 1;
        t.claimed_def = Some(vesper_loom_sandbox::transport::DefId {
            package: 7,
            item: 9,
        });
    }
    p.items.push(q::PackedItem::InputSlot(0));
    p.diagnostics.push(q::PackedDiagnostic {
        severity: Severity::Note,
        message: q::Slice { offset: 1, len: 4 },
        reported_span: None,
    });
    let out = limits().unpack(&p, 1, false).unwrap();
    facts.count(out.items.len());
    facts.bytes(out.diagnostics[0].message.as_bytes());
    facts.push(&out.items[1]);
    limits().check_outcome(&out, 1, false).unwrap();
    facts.push(limits().unpack(&p, 0, false).err());
    facts.push(limits().unpack(&p, 1, true).err());
});
observe!(alias_bombs_are_charged_before_per_item_copy, facts, {
    let mut p = packed(b"abcdefgh");
    p.items.push(p.items[0].clone());
    let before = p.clone();
    let l = q::Limits {
        max_copied_output_text_bytes: 8,
        ..limits()
    };
    facts.push(l.unpack(&p, 0, false).err());
    facts.push(p);
    facts.push(before);
    let mut p = q::PackedResult {
        text: b"note".to_vec(),
        ..Default::default()
    };
    let d = q::PackedDiagnostic {
        severity: Severity::Note,
        message: q::Slice { offset: 0, len: 4 },
        reported_span: None,
    };
    p.diagnostics = vec![d.clone(), d];
    facts.push(
        q::Limits {
            max_diagnostic_text_bytes: 4,
            ..limits()
        }
        .unpack(&p, 0, false)
        .err(),
    );
});
observe!(hostile_slices_utf8_counts_and_work_fail_closed, facts, {
    let mut p = packed(b"x");
    if let q::PackedItem::Generated(t) = &mut p.items[0] {
        t.text.offset = u32::MAX;
        t.text.len = u32::MAX;
    }
    facts.push(limits().unpack(&p, 0, false).err());
    facts.push(limits().unpack(&packed(&[0xff]), 0, false).err());
    facts.push(
        q::Limits {
            max_output_items: 0,
            ..limits()
        }
        .unpack(&packed(b"x"), 0, false)
        .err(),
    );
    facts.push(
        q::Limits {
            max_work: 1,
            ..limits()
        }
        .unpack(&packed(b"x"), 0, false)
        .err(),
    );
    let p = q::PackedResult {
        items: vec![q::PackedItem::InputSlot(0); 2],
        ..Default::default()
    };
    facts.push(
        q::Limits {
            max_slot_occurrences: 1,
            ..limits()
        }
        .unpack(&p, 1, false)
        .err(),
    );
});
observe!(lexical_kind_text_and_unicode_escape_coherence, facts, {
    for s in ["x", "@pkg/path", "naïve", "true", "foo-bar"] {
        facts.flag(q::valid_token(K::Ident, s));
    }
    for s in ["", "x y", "0foo", "x::y", "a.b"] {
        facts.flag(q::valid_token(K::Ident, s));
    }
    for s in [
        "0",
        "1_000",
        "0xffff_ffff_ffff_ffff",
        "18446744073709551615",
    ] {
        facts.flag(q::valid_token(K::IntLiteral, s));
    }
    for s in [
        "",
        "_",
        "0x",
        "-1",
        "18446744073709551616",
        "0x10000000000000000",
        "1.0",
    ] {
        facts.flag(q::valid_token(K::IntLiteral, s));
    }
    for s in [
        r#""x""#,
        r#""\uD83D\uDE00""#,
        r#""\b\t\n\f\r\\\"\/""#,
        "\"é😀\"",
    ] {
        facts.flag(q::valid_token(K::StringLiteral, s));
    }
    for s in [
        r#""\uD800""#,
        r#""\uDC00""#,
        r#""\uD800\u1234""#,
        r#""\q""#,
        "\"x\n\"",
    ] {
        facts.flag(q::valid_token(K::StringLiteral, s));
    }
    facts.flag(q::valid_token(K::Open(Delimiter::Paren), "["));
    facts.flag(q::valid_token(K::Punct, "("));
    let s = r#""\uD83D\uDE00""#;
    for end in 0..s.len() {
        facts.flag(q::valid_token(K::StringLiteral, &s[..end]));
    }
});
observe!(invocation_caps_and_balanced_inputs, facts, {
    let mut inv = invocation();
    limits().check_invocation(&inv).unwrap();
    inv.slots[0].tokens.push(q::InputToken {
        kind: K::Close(Delimiter::Brace),
        text: "}".into(),
        reported_span: None,
    });
    facts.push(limits().check_invocation(&inv).err());
    let inv = invocation();
    for l in [
        q::Limits {
            max_slots: 0,
            ..limits()
        },
        q::Limits {
            max_input_tokens: 0,
            ..limits()
        },
        q::Limits {
            max_input_text_bytes: 0,
            ..limits()
        },
        q::Limits {
            max_work: 0,
            ..limits()
        },
    ] {
        facts.flag(l.check_invocation(&inv).is_err());
    }
    let mut inv = invocation();
    inv.protocol_version = 2;
    facts.push(limits().check_invocation(&inv).err());
    facts.push(
        q::Limits {
            max_record_bytes: usize::MAX,
            ..limits()
        }
        .validate()
        .err(),
    );
});
observe!(failed_guest_can_return_only_bounded_diagnostics, facts, {
    let p = q::PackedResult {
        diagnostics: vec![q::PackedDiagnostic {
            severity: Severity::Error,
            message: q::Slice { offset: 0, len: 3 },
            reported_span: None,
        }],
        text: b"bad".to_vec(),
        ..Default::default()
    };
    let out = limits().unpack(&p, 0, true).unwrap();
    facts.flag(out.items.is_empty());
    facts.push(out.diagnostics[0].severity);
});
