//! Acquire spans, wire bytes, renderings, palette measurements and
//! elapsed times from the public Rust API. The Vesper consumer owns
//! classification, cross-mode parity, losslessness and all thresholds.
mod frames;
mod verdict;
use frames::Frames;
use std::time::Instant;
use vesper_highlight::{
    ChromaPalette, FallbackReason, FieldLeafFact, HighlightSpan, HoverEntry, LinearBindingFact,
    SemanticFacts, ThemeSwatch, VesperTokenClass as C, ansi, color, css, flags, highlight_tier0,
    highlight_tier0_tokens, highlight_tier0_tokens_with_limit, highlight_tier0_with_limit,
    highlight_tier1, html, json, tier0_fallback, verify_lossless_spans,
    wire::{self, ChromaTokenSpanWire},
};

const SAMPLE: &str = r#"// A §43.2-style snippet.
linear effect Storage { fn begin_txn(in n: u64) -> WriteTxn; }
wire struct Header { len: u32be, tag: u16le }
fn append(inout broker.{index, metrics}: Broker, in config: Config, sink batch: Batch) -> u64 eff [Storage, Fail[IoError]] {
    let tx: WriteTxn = Storage::begin_txn(config.max);
    match validate(in batch) {
        Ok(()) => { broker.metrics += 1; tx.commit() }
        Err(e) => { tx.abort(); Fail::raise(e) }
    }
}
/* block /* nested */ comment */ @proof fn f[T: mod linear]() -> Str { "str\"ing" }
"#;

const HARD_TOKENS: usize = 262_144;
const HARD_DIAGNOSTICS: usize = 1024;
const STRESS_REPEATS: usize = 20_000;
const EFFECT_NAMES: usize = 5000;
const STRAY_BYTES: usize = 8;
const LUMINANCE_SCALE: f64 = 1000.0;

impl Frames {
    fn debug(&mut self, value: impl std::fmt::Debug) {
        self.push(format!("{value:?}"));
    }

    // Transfer every field independently of Chroma's wire encoder.
    fn spans(&mut self, src: &str, spans: &[HighlightSpan]) {
        self.debug(verify_lossless_spans(src.len(), spans));
        self.push(src);
        let mut raw = Vec::new();
        for s in spans {
            raw.extend_from_slice(&u32::try_from(s.start).unwrap().to_le_bytes());
            raw.extend_from_slice(&u32::try_from(s.end).unwrap().to_le_bytes());
            raw.extend_from_slice(&(s.class as u16).to_le_bytes());
            raw.extend_from_slice(&s.flags.to_le_bytes());
            raw.extend_from_slice(&s.semantic_flags().to_le_bytes());
            raw.push(u8::from(s.is_live_linear));
            raw.push(u8::from(s.hover_sym_id.is_some()));
            raw.extend_from_slice(&s.hover_sym_id.unwrap_or_default().to_le_bytes());
        }
        self.push(raw);
    }

    fn cst(&mut self, src: &str) {
        self.spans(src, &highlight_tier0(src).unwrap());
    }

    fn both(&mut self, src: &str) {
        self.cst(src);
        self.spans(src, &highlight_tier0_tokens(src).unwrap());
    }

    fn timed(&mut self, src: &str) {
        for mode in [highlight_tier0_tokens, highlight_tier0] {
            let start = Instant::now();
            let spans = mode(src).unwrap();
            let verified = verify_lossless_spans(src.len(), &spans);
            self.number(start.elapsed().as_millis());
            self.debug(verified);
        }
    }
}

macro_rules! observe {
    ($case:ident, $capture:ident, $body:block) => {
        #[test]
        fn $case() {
            let mut $capture = Frames::default();
            $body
            $capture.check(stringify!($case));
        }
    };
}

observe!(
    appended_operators_keep_real_tokens_and_parser_recovery,
    f,
    {
        for src in [
            "fn f() -> u64 { ~1 }",
            "fn f() { x |= 1; y &= 2; }",
            "fn # x",
        ] {
            f.both(src);
        }
    }
);

observe!(tier0_is_lossless_and_classifies_the_design_snippet, f, {
    f.cst(SAMPLE);
});

observe!(tier0_is_lossless_on_every_prefix_and_odd_inputs, f, {
    f.push(SAMPLE);
    for cut in 0..=SAMPLE.len() {
        if SAMPLE.is_char_boundary(cut) {
            f.cst(&SAMPLE[..cut]);
        }
    }
    for odd in [
        "",
        " ",
        "\n\n",
        "#",
        "fn (",
        "\"unterminated",
        "/* open",
        "é ü 日本 🦀",
        "fn f() { let x = 1 }}}}}",
        "\u{0}\u{7f}",
        &"(".repeat(4000),
        &"{".repeat(200),
    ] {
        f.cst(odd);
    }
    f.cst("fn # x");
});

observe!(token_mode_matches_cst_mode_boundaries_and_classes, f, {
    for src in [SAMPLE, "", "fn (", "/* open", "é 🦀 #"] {
        f.both(src);
    }
    f.push(SAMPLE);
    for cut in (0..SAMPLE.len()).filter(|c| SAMPLE.is_char_boundary(*c)) {
        f.spans(
            &SAMPLE[..cut],
            &highlight_tier0_tokens(&SAMPLE[..cut]).unwrap(),
        );
    }
    f.debug(highlight_tier0_tokens_with_limit("abc", 2));
});

observe!(unclosed_effect_rows_stay_linear_time, f, {
    f.timed(&"fn f() -> u64 eff [ A, ".repeat(STRESS_REPEATS));
    let names: String = (0..EFFECT_NAMES).map(|i| format!("E{i}, ")).collect();
    let src = format!("fn f() eff [{names}] {{}}");
    f.spans(&src, &highlight_tier0_tokens(&src).unwrap());
    let src: String = (0..STRESS_REPEATS)
        .map(|i| format!("effect E{i} {{ }}\nfn f{i}() eff [E{i}] {{ }}\n"))
        .collect();
    f.timed(&src);
});

observe!(oversized_input_is_a_typed_error, f, {
    f.debug(highlight_tier0_with_limit(&"a".repeat(64), 16));
});

observe!(
    lossless_verifier_rejects_gaps_overlaps_and_short_coverage,
    f,
    {
        let s = |a, b| HighlightSpan::new(a, b, C::Whitespace);
        for spans in [[s(0, 2), s(3, 4)], [s(0, 2), s(1, 4)], [s(0, 3), s(3, 2)]] {
            f.debug(verify_lossless_spans(4, &spans));
        }
        f.debug(verify_lossless_spans(4, &[s(0, 3)]));
        f.debug(verify_lossless_spans(0, &[]));
    }
);

observe!(wire_record_layout_is_16_bytes_little_endian, f, {
    let span = HighlightSpan {
        start: 0x0403_0201,
        end: 0x0403_0201 + 0x0807_0605,
        class: C::LinearBinding,
        is_live_linear: true,
        flags: flags::LIGATURE,
        hover_sym_id: Some(0x0D0C_0B0A),
    };

    let w = ChromaTokenSpanWire::from_span(&span).unwrap();
    let bytes = w.to_bytes();
    f.push(bytes);
    for value in [
        wire::RECORD_BYTES,
        wire::OFFSET_BYTE_START,
        wire::OFFSET_BYTE_LEN,
        wire::OFFSET_TOKEN_CLASS,
        wire::OFFSET_SEMANTIC_FLAGS,
        wire::OFFSET_HOVER_SYM_ID,
    ] {
        f.number(value);
    }
    f.debug(w);
    f.debug(ChromaTokenSpanWire::from_bytes(&bytes));
    f.debug(span);
    f.debug(w.to_span().unwrap());
    for (i, class) in C::ALL.iter().enumerate() {
        f.number(*class as u16);
        f.debug(class);
        f.debug(C::from_u16(i as u16).unwrap());
    }
    f.number(C::Whitespace as u16);
    f.debug(C::from_u16(18));
});

observe!(wire_round_trip_and_rejections, f, {
    let spans = highlight_tier0(SAMPLE).unwrap();
    let bytes = wire::encode(&spans).unwrap();
    f.number(bytes.len());
    f.spans(SAMPLE, &spans);
    f.spans(SAMPLE, &wire::decode(&bytes).unwrap());
    f.debug(wire::decode(&bytes[..15]));
    let mut bad = bytes[..16].to_vec();
    bad[8] = 99;
    f.debug(wire::decode(&bad));
    let mut bad = bytes[..16].to_vec();
    bad[11] = 0x80;
    f.debug(wire::decode(&bad));
    let mut bad = [0u8; 16];
    bad[0..4].copy_from_slice(&u32::MAX.to_le_bytes());
    bad[4..8].copy_from_slice(&2u32.to_le_bytes());
    f.debug(wire::decode(&bad));
    f.number(usize::BITS);
    #[cfg(target_pointer_width = "64")]
    {
        let huge = HighlightSpan::new(1 << 33, (1 << 33) + 1, C::Whitespace);
        let mut out = vec![7u8];
        f.debug(wire::encode_into(&[huge], &mut out));
        f.push(out);
    }
});

observe!(shipped_palettes_pass_contrast_and_fallback_audits, f, {
    for p in [ChromaPalette::vesper_dusk(), ChromaPalette::vesper_dawn()] {
        f.debug(p.verify_contrast_gates());
        f.debug(p.verify_oklch_fallbacks());
        let audit = p.audit();
        f.number(audit.foreground.len());
        for a in audit.foreground {
            eprintln!(
                "{} {} #{:06X} {:.2}:1 (gate {:.1}) Lc {:.2}",
                p.name,
                a.role.name(),
                a.srgb_hex,
                a.wcag_ratio,
                a.required_ratio,
                a.apca_lc
            );
            f.number(a.wcag_ratio.to_bits());
            f.number(a.required_ratio.to_bits());
            f.number(a.apca_lc.abs().to_bits());
        }
        f.number(audit.fallbacks.len());
        for (role, hex, computed, steps, clipped) in audit.fallbacks {
            eprintln!(
                "{} #{hex:06X} -> #{computed:06X} ({steps} steps, clipped {clipped})",
                role.name()
            );
            f.number(steps);
            f.number(u8::from(clipped));
        }
        for (_, sw) in p.swatches() {
            f.number(sw.rel_lum_x1000);
            f.number((color::relative_luminance(sw.srgb_hex) * LUMINANCE_SCALE).round() as u32);
        }
    }
});

observe!(
    design_dusk_oklch_values_are_reported_against_their_hex,
    f,
    {
        let design = [
            ("bg_canvas", 1450, 220, 265, 0x0B0E17, 9),
            ("bg_card", 1850, 260, 265, 0x111625, 16),
            ("fg_default", 9200, 180, 255, 0xE2E8F5, 790),
            ("linear_amber", 8350, 1580, 72, 0xFFB454, 552),
            ("inout_cyan", 8450, 1320, 205, 0x5CCFE6, 548),
            ("effect_iris", 8100, 1490, 298, 0xD2A6FF, 472),
            ("wire_emerald", 8500, 1450, 158, 0x6EE7B7, 660),
            ("keyword_rose", 7900, 1620, 18, 0xFF8F9C, 435),
            ("comment_slate", 6750, 280, 258, 0x8B97B3, 305),
        ];

        for (name, l, c, h, hex, listed_lum) in design {
            let sw = ThemeSwatch {
                oklch_l_bp: l,
                oklch_c_bp: c,
                oklch_hue_deg: h,
                srgb_hex: hex,
                rel_lum_x1000: listed_lum,
            };

            let (computed, clipped) = sw.oklch_srgb();
            let steps = sw.fallback_step_error();
            let lum = (color::relative_luminance(hex) * LUMINANCE_SCALE).round() as u32;
            eprintln!(
                "design {name} #{computed:06X} vs #{hex:06X}, {steps} steps, clipped {clipped}, luminance listed {listed_lum}, computed {lum}"
            );
            f.number(steps);
            f.number(u8::from(clipped));
        }
        let mut dawn = ChromaPalette::vesper_dawn();
        dawn.linear_amber = ThemeSwatch::new(0, 0, 0, 0xB85200);
        f.debug(dawn.verify_contrast_gates());
        for hex in [0xB85200, 0x006B80, 0x6B2FD6, 0x087443, 0xB4233C] {
            let r = color::contrast_ratio(hex, 0xFAF8F5);
            eprintln!("design dawn #{hex:06X}: {r:.2}:1 on #FAF8F5");
            f.number(r.to_bits());
        }
    }
);

observe!(low_contrast_palettes_are_rejected, f, {
    let mut p = ChromaPalette::vesper_dusk();
    p.keyword_rose = ThemeSwatch::new(3000, 100, 20, 0x3A2A30);
    f.debug(p.verify_contrast_gates());
    let mut p = ChromaPalette::vesper_dawn();
    p.comment_slate = ThemeSwatch::new(8000, 100, 260, 0xB0B4BE);
    f.debug(p.verify_contrast_gates());
    let mut p = ChromaPalette::vesper_dusk();
    p.comment_slate = ThemeSwatch::new(6000, 300, 260, 0x7A85A0);
    f.number(color::contrast_ratio(0x7A85A0, 0x111625).to_bits());
    f.debug(p.verify_contrast_gates());
    let mut p = ChromaPalette::vesper_dusk();
    p.linear_amber.oklch_l_bp = 5000;
    f.debug(p.verify_oklch_fallbacks());
});

observe!(swatch_mapping_follows_the_design, f, {
    let p = ChromaPalette::vesper_dusk();
    for (_, sw) in p.swatches() {
        f.debug(sw);
    }
    for class in [
        C::LinearBinding,
        C::PassModeSink,
        C::FieldLeafMut,
        C::EffectAbortable,
        C::DocProofAnchor,
        C::CommentTrivia,
        C::FieldLeafRead,
    ] {
        f.debug(p.swatch_for(class));
    }
    f.debug(ChromaPalette::role_for(C::KeywordControl));
});

observe!(
    html_copy_is_byte_exact_and_styled_only_by_custom_properties,
    f,
    {
        for src in [SAMPLE, "", "x", "a\n", "\n\nfn f() {}\n\n", "<&>\"'"] {
            let h = tier0_fallback(src, FallbackReason::NotRequested).unwrap();
            f.push(src);
            for line_numbers in [true, false] {
                f.push(html::render(
                    src,
                    &h,
                    &html::HtmlOptions {
                        theme: Some("dawn"),
                        line_numbers,
                    },
                ));
            }
        }
        f.push(css::stylesheet());
        f.number(css::TARGET_BYTES);
        for class in C::ALL {
            f.debug(css::class_name(class));
        }
    }
);

observe!(ansi_strip_round_trips, f, {
    let h = tier0_fallback(SAMPLE, FallbackReason::NotRequested).unwrap();
    f.push(SAMPLE);
    for p in [ChromaPalette::vesper_dusk(), ChromaPalette::vesper_dawn()] {
        let out = ansi::render(SAMPLE, &h, &p);
        f.push(&out);
        f.push(ansi::strip(&out));
    }
});

fn wal_facts(src: &str) -> SemanticFacts {
    let at = |needle: &str, nth: usize| {
        let mut from = 0;
        let mut found = 0;
        let ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
        loop {
            let i = src[from..].find(needle).unwrap() + from;
            let j = i + needle.len();
            let whole = (i == 0 || !ident(src.as_bytes()[i - 1]))
                && (j == src.len() || !ident(src.as_bytes()[j]));
            if whole {
                if found == nth {
                    return i..j;
                }
                found += 1;
            }
            from = i + 1;
        }
    };
    SemanticFacts {
        linear_bindings: vec![LinearBindingFact {
            name: "tx".into(),
            mint: at("tx", 0),
            occurrences: vec![at("tx", 1), at("tx", 2)],
            discharge: Some(at("tx", 2)),
            hover: Some(0),
        }],
        field_leaves: vec![
            FieldLeafFact {
                span: at("metrics", 1),
                mutated: true,
            },
            FieldLeafFact {
                span: at("max", 0),
                mutated: false,
            },
        ],
        effects: vec![vesper_highlight::EffectFact {
            name: "Storage".into(),
            linear: true,
        }],
        hovers: vec![HoverEntry {
            span: at("tx", 0),
            text: "tx : WriteTxn (mod linear)".into(),
        }],
    }
}

observe!(tier1_decorates_linear_inout_and_effect_classes, f, {
    let h = highlight_tier1(SAMPLE, &wal_facts(SAMPLE)).unwrap();
    f.debug(h.tier);
    f.spans(SAMPLE, &h.spans);
    f.push(html::render(SAMPLE, &h, &html::HtmlOptions::default()));
    f.push(json::render(&h, "vesper-dusk").unwrap());
    f.push(wire::encode(&h.spans).unwrap());
});

observe!(tier1_rejects_facts_outside_the_source, f, {
    let mut facts = wal_facts(SAMPLE);
    facts.field_leaves.push(FieldLeafFact {
        span: SAMPLE.len()..SAMPLE.len() + 3,
        mutated: true,
    });
    f.debug(highlight_tier1(SAMPLE, &facts).err());
    let mut facts = SemanticFacts::default();
    facts.hovers.push(HoverEntry {
        span: 5..6,
        text: "x".into(),
    });
    f.debug(highlight_tier1(SAMPLE, &facts).err());
});

fn two_hundred_lines() -> String {
    let unit = "fn step(inout s.{a, b}: State, in k: u64) -> u64 eff [Fail[E]] {\n    let t: Tx = Storage::begin(k);\n    s.a = wrapping_add(s.a, k); // comment\n    t.commit()\n}\n";
    let mut src = String::new();
    while src.lines().count() < 200 {
        src.push_str(unit);
    }
    src
}

#[test]
fn tier0_latency_on_a_200_line_file_is_measured() {
    let src = two_hundred_lines();
    for _ in 0..20 {
        highlight_tier0(&src).unwrap();
    }
    let runs = 200;
    let start = Instant::now();
    for _ in 0..runs {
        std::hint::black_box(highlight_tier0(std::hint::black_box(&src)).unwrap());
    }
    let per = start.elapsed() / runs;
    let start = Instant::now();
    for _ in 0..runs {
        std::hint::black_box(highlight_tier0_tokens(std::hint::black_box(&src)).unwrap());
    }
    let per_tokens = start.elapsed() / runs;
    eprintln!(
        "Tier 0, {} lines / {} bytes: CST mode {:?}, token mode {:?} per highlight ({} build)",
        src.lines().count(),
        src.len(),
        per,
        per_tokens,
        if cfg!(debug_assertions) {
            "debug"
        } else {
            "release"
        }
    );

    let mut f = Frames::default();
    f.number(per.as_millis());
    f.check("tier0_latency_on_a_200_line_file_is_measured");
}

observe!(generator_control_words_are_contextual, f, {
    let src =
        "fn gen() {} fn yield() {}\n gen fn values() -> i64 { yield 1; yield from inout source; }";

    f.both(src);
});

observe!(contextual_keywords_used_as_names_are_identifiers, f, {
    let src = "effect E { fn e() -> u64; }
fn effect() -> u64 { 1 }
fn handle(r#sink: u64, r#inout: u64) -> u64 { let handle = r#sink; s.effect(handle, r#inout) }
fn f(sink x: S, inout y: T) -> u64 { handle E in { g(sink x, inout y) } with { return v => v } }
";

    f.cst(src);
});

observe!(highlights_mod_according_to_its_context, f, {
    let src = "fn mod[T: mod copy, U: Ord + mod affine](mod: T) -> T { mod }";

    f.both(src);
});

observe!(
    sources_past_the_lexer_ceilings_keep_a_flat_lossless_stream,
    f,
    {
        let tokens = "a ".repeat(HARD_TOKENS);
        f.both(&tokens);
        let strays = "\u{1}".repeat(HARD_DIAGNOSTICS + STRAY_BYTES);
        f.spans(&strays, &highlight_tier0_tokens(&strays).unwrap());
    }
);

observe!(highlights_four_axis_modal_keywords_contextually, f, {
    let decls = "linear + lifo struct Guard { id: u64 }\n\
pinned + uncontended struct Cell { raw: u64 @@ copy + portable + uncontended + unordered }\n\
pub portable struct Msg { f: fn @linear + lifo(u64) }\n\
contended + unordered enum Kind { A }\n\
portable + lifo quotient Key\n\
fn f[T: mod portable, U: Ord + mod linear + lifo, V: copy + portable, W: linear + lifo](x: T @ portable + lifo) -> T { x }\n";

    f.both(decls);
    let negatives = "fn pinned() -> u64 {\n\
    let portable = dst;\n\
    let x = a + lifo;\n\
    let y = s.contended;\n\
    let z = M::unordered;\n\
    let s = S { uncontended: portable };\n\
    let lit = \"portable lifo pinned\";\n\
    // contended unordered uncontended\n\
    x\n\
}\n";

    f.both(negatives);
});

observe!(highlights_ghost_and_at_zero_contextually, f, {
    let positives = "ghost linear struct DmaSlotPerm {}\n\
pub ghost struct Witness {}\n\
ghost portable struct Tag {}\n\
ghost enum Ev { A }\n\
ghost effect ProofEff { fn p(); }\n\
ghost wire struct Frame {}\n\
ghost fn check(ghost in a: u64, ghost inout b: u64, ghost out c: u64, ghost sink d: Witness, ghost x: u64) -> ghost (u64, u64) {\n\
    ghost let w = ghost true;\n\
    ghost measure cost;\n\
    ghost calc;\n\
    let p: ghost Witness = ghost { w };\n\
    p\n\
}\n\
fn ret_prim(y: ghost u64, arr: ghost [u8; 4]) -> ghost u64 { y }\n\
@0 linear struct Z {}\n\
@0 fn zero_fn(@0 in a: u64, @0 p: Witness) -> u64 { @0 let q = a; 0 }\n";

    f.both(positives);
    let negatives = "struct Holder { ghost: u64 }\n\
fn ghost() -> u64 {\n\
    let ghost = true;\n\
    let a = ghost(1);\n\
    let b = s.ghost;\n\
    let c = M::ghost;\n\
    let d = ghost_mode;\n\
    let lit = \"ghost @0\";\n\
    // ghost @0\n\
    return ghost;\n\
}\n";

    f.both(negatives);
    for src in [
        "@00",
        "@0x1",
        "@0u64",
        "@len",
        "@",
        "@@",
        "@@0",
        "let z = 0;",
    ] {
        f.both(src);
    }
});

observe!(four_axis_mode_chain_stays_linear_on_adversarial_input, f, {
    let bare = "portable + ".repeat(STRESS_REPEATS);
    let start = Instant::now();
    let spans = highlight_tier0_tokens(&bare).unwrap();
    let verified = verify_lossless_spans(bare.len(), &spans);
    f.number(start.elapsed().as_millis());
    f.debug(verified);
    let src = format!("fn f() -> u64 {{ {bare}0 }}");
    let start = Instant::now();
    f.both(&src);
    f.number(start.elapsed().as_millis());
});

observe!(
    highlights_chapter3_generic_bounds_pub_at_zero_and_ghost_disambiguation,
    f,
    {
        for src in [
            "fn f[T: portable](x: T) -> T { x }",
            "fn f[T: portable + uncontended](x: T) -> T { x }",
            "fn f[T: Ord + copy + portable](x: T) -> T { x }",
            "fn f[T: Ord + portable](x: T) -> T { x }",
        ] {
            f.both(src);
        }
        let neg_bounds = "fn f() -> u64 {\n\
        let s = S { x: portable };\n\
        let a = x + lifo;\n\
        let b = CONST + lifo;\n\
        let c = S { x: a + portable };\n\
        a\n\
    }\n";

        f.both(neg_bounds);
        for src in [
            "pub @0 struct S {}",
            "pub @0 fn f() {}",
            "fn f() { let s = S { x: ghost(1) }; }",
            "fn f() { let s = S { x: ghost[0] }; }",
            "fn f(ghost: bool) -> u64 { if ghost { 1 } else { 0 } }",
            "fn f(ghost: bool) -> u64 { match ghost { true => 1, false => 0 } }",
            "fn f(x: ghost (u64, u64), y: ghost [u8; 4]) -> ghost (u64, u64) { x }",
        ] {
            f.both(src);
        }
    }
);

observe!(
    highlights_chapter3_bound_scan_and_ghost_block_regression,
    f,
    {
        for src in [
            "fn f[T: portable](x: T) -> T { x }",
            "fn f[T: portable + uncontended](x: T) -> T { x }",
            "fn f[T: portable + Ord](x: T) -> T { x }",
            "fn f[T: Ord + portable](x: T) -> T { x }",
            "fn f[T: Ord + copy + portable](x: T) -> T { x }",
            "fn f[T: Ord + portable + uncontended + unordered](x: T) -> T { x }",
            "fn f[T: Foo[U] + portable](x: T) -> T { x }",
            "fn f[T](x: T) -> T where T: portable + lifo { x }",
            "fn f[T: std::cmp::Ord + portable](x: T) -> T { x }",
            "fn f[T: portable + core::Ord](x: T) -> T { x }",
            "fn f[T: Ord + portable + core::Eq](x: T) -> T { x }",
            "fn f[T: portable + mod copy](x: T) -> T { x }",
        ] {
            f.both(src);
        }
        for src in [
            "fn f(a: [u64; 1], portable: u64) -> [u64; 1] { [a[0] + portable] }",
            "fn f(a: [u64; 1], portable: u64) -> u64 { g(a[0] + portable, 1) }",
            "fn f(lifo: u64) -> u64 { g(CONST + lifo, 1) }",
            "fn f(lifo: u64) -> [u64; 1] { [CONST + lifo] }",
            "fn f(lifo: u64) -> S { S { x: CONST + lifo, y: 1 } }",
            "fn f(portable: u64) -> S { S { x: portable } }",
            "fn f(a: u64, lifo: u64) -> u64 { a + lifo }",
            "fn f(lifo: u64) -> u64 { CONST + lifo }",
            "fn f(a: u64, portable: u64) -> S { S { x: a + portable } }",
        ] {
            f.both(src);
        }
        let ghost_block_positives = [
            "ghost { 1 }",
            "fn f() -> u64 { let x = ghost { 1 }; x }",
            "fn f() -> S { S { x: ghost { 1 } } }",
            "fn f() -> u64 { return ghost { 1 }; }",
            "fn f(b: bool) -> u64 { match b { true => ghost { 1 }, false => 0 } }",
            "fn f(b: bool) -> u64 { if b { 0 } else ghost { 1 } }",
            "fn f() -> u64 { g(ghost { 1 }) }",
            "fn f() -> [u64; 1] { [ghost { 1 }] }",
            "fn f(c: bool) { if c { a(); } ghost { b(); } }",
            "fn f() { loop { break; } ghost { b(); } }",
        ];

        for src in ghost_block_positives {
            f.both(src);
        }
        let ghost_block_negatives = [
            "fn f(ghost: bool) { while ghost { break; } }",
            "fn f(ghost: bool) -> u64 { if ghost { 1 } else { 0 } }",
            "fn f(ghost: bool) -> u64 { if !ghost { 1 } else { 0 } }",
            "fn f(a: bool, ghost: bool) -> u64 { if a && ghost { 1 } else { 0 } }",
            "fn f(x: u64, ghost: u64) -> u64 { if x == ghost { 1 } else { 0 } }",
            "fn f(ghost: bool) -> u64 { match ghost { true => 1, false => 0 } }",
            "fn f(x: u64, ghost: u64) -> u64 { match x + ghost { _ => 0 } }",
        ];

        for src in ghost_block_negatives {
            f.both(src);
        }
    }
);
