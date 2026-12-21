//! The QPACK data tables and the Required Insert Count encoding, through the
//! public API.
pub mod observations;

use vesper_prism_h3::qpack::{
    Decoded, Decoder, DecoderConfig, Encoder, EncoderConfig, Field, huffman,
};

/// The bit length of each symbol's code: eight copies of a byte encode to
/// exactly that many bytes.
fn code_len(b: u8) -> usize {
    huffman::encoded_len(&[b; 8])
}

#[test]
fn huffman_code_is_complete_and_round_trips() {
    crate::observations::collect(
        "qpack_tables/huffman_code_is_complete_and_round_trips",
        || {
            // Kraft equality over the 256 byte codes and EOS (30 bits): the code is
            // complete, so every bit string decodes.
            const MAX: usize = 30;
            let kraft: u64 = (0..=255u8)
                .map(|b| 1u64 << (MAX - code_len(b)))
                .sum::<u64>()
                + 1;
            crate::observations::pair("kraft", &kraft, &(1 << MAX));
            // RFC 7541 Appendix B spot checks: `0` is 5 bits, `a` 5, `A` 6, NUL 13.
            crate::observations::sample("code len b 0", &code_len(b'0'));
            crate::observations::sample("code len b a", &code_len(b'a'));
            crate::observations::sample("code len b A", &code_len(b'A'));
            crate::observations::sample("code len 0", &code_len(0));
            // Every symbol, alone and after each other symbol, decodes back.
            for b in 0..=255u8 {
                for data in [vec![b], vec![b'x', b], vec![b, 0xff, b]] {
                    let mut out = Vec::new();
                    huffman::encode(&data, &mut out);
                    crate::observations::pair(
                        "encoded length",
                        &out.len(),
                        &huffman::encoded_len(&data),
                    );
                    crate::observations::pair(
                        "decoded symbols",
                        &huffman::decode(&out, 64).unwrap(),
                        &data,
                    );
                }
            }
        },
    )
}

/// The one-field section `[0, 0, byte]`: an indexed static line, with no
/// dynamic table (Required Insert Count and Base both 0).
fn static_index(name: &str, value: &str) -> Option<u8> {
    let mut e = Encoder::new(EncoderConfig::default());
    match e.encode(0, &[Field::new(name, value)])[..] {
        [0, 0, b] if b & 0xc0 == 0xc0 => Some(b & 0x3f),
        _ => None,
    }
}

#[test]
fn static_table_matches_rfc_spot_checks() {
    crate::observations::collect("qpack_tables/static_table_matches_rfc_spot_checks", || {
        // RFC 9204 Appendix A.
        crate::observations::sample("static index", &static_index(":authority", ""));
        crate::observations::sample("static index 2", &static_index(":method", "GET"));
        crate::observations::sample("static index 3", &static_index(":status", "200"));
        crate::observations::sample(
            "static index 4",
            &static_index("accept-encoding", "gzip, deflate, br"),
        );
        crate::observations::sample("static index 5", &static_index(":path", "/index.html"));
    })
}

#[test]
fn required_insert_count_wraps_with_the_table() {
    crate::observations::collect(
        "qpack_tables/required_insert_count_wraps_with_the_table",
        || {
            // RFC 9204 §4.5.1.1: a 100-byte table holds MaxEntries = 3 entries, so
            // the Required Insert Count is sent modulo 2 * 3. Each section inserts
            // a new entry and references it; 40 of them wrap the encoding many
            // times, and each must decode to its full count.
            let mut e = Encoder::new(EncoderConfig {
                max_table_capacity: 100,
                max_entry_share: 256,
                ..EncoderConfig::default()
            });
            // Blocked streams allowed, so a section may reference the entry its
            // own encoder-stream bytes insert (they reach the decoder first here).
            e.apply_peer_settings(100, 10);
            let mut d = Decoder::new(DecoderConfig {
                max_table_capacity: 100,
                max_blocked_streams: 10,
                ..DecoderConfig::default()
            });
            for i in 0..40u64 {
                let field = Field::new("x", format!("{i}"));
                let section = e.encode(i * 4, std::slice::from_ref(&field));
                d.on_encoder_stream(&e.take_encoder_stream()).unwrap();
                let Decoded::Fields(s) = d.decode_section(i * 4, &section).unwrap() else {
                    panic!("section {i} blocked");
                };
                crate::observations::pair("round trip", &s.fields, &[field]);
                crate::observations::pair(
                    "required insert count",
                    &s.required_insert_count,
                    &(i + 1),
                );
                e.on_decoder_stream(&d.take_decoder_stream()).unwrap();
            }
        },
    )
}
