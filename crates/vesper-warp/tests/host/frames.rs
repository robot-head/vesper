//! Frame parse/encode round trips, Table 3 permissions, truncation at every
//! byte and random-byte robustness.

#[path = "sample.rs"]
pub mod sample;

#[path = "../common/mod.rs"]
mod common;
use common::Rng;
use vesper_warp::PacketType;
use vesper_warp::frame::{
    AckFrame, AckRange, ConnectionClose, EcnCounts, Frame, FrameError, StreamFrame, frames,
    parse_frame, scan_payload,
};

const ALL_TYPES: [PacketType; 4] = [
    PacketType::Initial,
    PacketType::ZeroRtt,
    PacketType::Handshake,
    PacketType::OneRtt,
];

fn ack_ranges() -> [AckRange; 3] {
    [
        AckRange {
            smallest: 95,
            largest: 100,
        },
        AckRange {
            smallest: 80,
            largest: 90,
        },
        AckRange {
            smallest: 0,
            largest: 3,
        },
    ]
}

fn sample_frames<'a>(ranges: &'a [AckRange]) -> Vec<Frame<'a>> {
    let mut v = vec![
        Frame::Padding { len: 3 },
        Frame::Ping,
        Frame::Ack(AckFrame::from_ranges(ranges, 1234, None).unwrap()),
        Frame::Ack(
            AckFrame::from_ranges(
                &ranges[..1],
                0,
                Some(EcnCounts {
                    ect0: 5,
                    ect1: 0,
                    ce: 70_000,
                }),
            )
            .unwrap(),
        ),
        Frame::Crypto {
            offset: 1 << 40,
            data: b"client hello",
        },
        Frame::MaxData(1 << 30),
        Frame::MaxStreamData {
            stream_id: 4,
            max: 65_536,
        },
        Frame::ConnectionClose(ConnectionClose {
            error_code: 0x0a,
            frame_type: Some(0x08),
            reason: b"bad",
        }),
        Frame::ConnectionClose(ConnectionClose {
            error_code: 7,
            frame_type: None,
            reason: b"",
        }),
        Frame::HandshakeDone,
    ];
    for (offset, fin) in [(0, false), (0, true), (77, false), (1 << 50, true)] {
        v.push(Frame::Stream(StreamFrame {
            stream_id: 8,
            offset,
            data: b"stream data",
            fin,
            has_length: true,
        }));
    }
    v
}

fn parse_all(buf: &[u8], pt: PacketType) -> Result<Vec<Frame<'_>>, FrameError> {
    frames(buf, pt).collect()
}

#[test]
fn roundtrip_every_supported_frame() {
    sample::collect("frames/roundtrip_every_supported_frame", || {
        let ranges = ack_ranges();
        for frame in sample_frames(&ranges) {
            let mut buf = [0u8; 128];
            let n = frame.encode(&mut buf).unwrap();
            let (parsed, used) = parse_frame(&buf[..n], PacketType::OneRtt).unwrap();
            sample::pair("size", &(used), &(n));
            // ACK frames compare by content: wire vs decoded representation.
            match (&frame, &parsed) {
                (Frame::Ack(a), Frame::Ack(b)) => {
                    sample::pair("largest", &(a.largest), &(b.largest));
                    sample::pair("delay", &(a.ack_delay), &(b.ack_delay));
                    sample::pair("ecn", &(a.ecn), &(b.ecn));
                    sample::pair("count", &(a.range_count()), &(b.range_count()));
                    sample::sample("ranges", &(a.ranges().eq(b.ranges())));
                    sample::pair(
                        "smallest",
                        &(b.smallest()),
                        &(a.ranges().last().unwrap().smallest),
                    );
                }
                _ => sample::pair("parsed", &(frame), &(parsed)),
            }
            // Encoding the parsed frame reproduces the bytes.
            let mut again = [0u8; 128];
            sample::pair("round trip", &(parsed.encode(&mut again)), &(Ok(n)));
            sample::pair("bytes", &(&again[..n]), &(&buf[..n]));
            // Too-small output buffers are an error.
            sample::pair(
                "short buffer",
                &(frame.encode(&mut buf[..n - 1])),
                &(Err(FrameError::Encode)),
            );
        }
    })
}

#[test]
fn stream_without_length_runs_to_end_and_all_type_bits() {
    sample::collect(
        "frames/stream_without_length_runs_to_end_and_all_type_bits",
        || {
            for ty in 0x08u8..=0x0f {
                let mut buf = vec![ty, 0x04];
                if ty & 0x04 != 0 {
                    buf.push(0x05);
                }
                if ty & 0x02 != 0 {
                    buf.push(0x03);
                }
                buf.extend_from_slice(b"abc");
                let (frame, used) = parse_frame(&buf, PacketType::OneRtt).unwrap();
                sample::pair("size", &(used), &(buf.len()));
                let Frame::Stream(s) = frame else { panic!() };
                sample::sample("stream", &(s.stream_id));
                sample::pair("offset", &(s.offset), &(if ty & 0x04 != 0 { 5 } else { 0 }));
                sample::pair("fin", &(s.fin), &(ty & 0x01 != 0));
                sample::pair("length", &(s.has_length), &(ty & 0x02 != 0));
                sample::pair("data", &(s.data), &(b"abc"));
            }
        },
    )
}

#[test]
fn ack_wire_ranges_decode() {
    sample::collect("frames/ack_wire_ranges_decode", || {
        // largest 100, delay 2, 2 extra ranges, first range 5 → [95,100];
        // gap 3, len 10 → largest 95-3-2=90, [80,90]; gap 75, len 3 → [0,3].
        let wire = [
            0x02, 0x40, 0x64, 0x02, 0x02, 0x05, 0x03, 0x0a, 0x40, 0x4b, 0x03,
        ];
        let (Frame::Ack(a), _) = parse_frame(&wire, PacketType::Initial).unwrap() else {
            panic!()
        };
        sample::pair("ranges", &(a.ranges().collect::<Vec<_>>()), &(ack_ranges()));
        // A range running below zero is malformed.
        let bad = [0x02, 0x05, 0x00, 0x00, 0x06];
        sample::pair(
            "first",
            &(parse_frame(&bad, PacketType::Initial)),
            &(Err(FrameError::Malformed { frame_type: 2 })),
        );
        let bad = [0x02, 0x05, 0x00, 0x01, 0x00, 0x04, 0x00];
        sample::pair(
            "gap",
            &(parse_frame(&bad, PacketType::Initial)),
            &(Err(FrameError::Malformed { frame_type: 2 })),
        );
        // from_ranges rejects adjacent or unordered ranges.
        let adjacent = [
            AckRange {
                smallest: 5,
                largest: 6,
            },
            AckRange {
                smallest: 1,
                largest: 4,
            },
        ];
        sample::sample(
            "adjacent",
            &(AckFrame::from_ranges(&adjacent, 0, None).is_err()),
        );
        sample::sample("empty", &(AckFrame::from_ranges(&[], 0, None).is_err()));
    })
}

#[test]
fn table_3_permissions() {
    sample::collect("frames/table_3_permissions", || {
        let ranges = ack_ranges();
        for frame in sample_frames(&ranges) {
            let mut buf = [0u8; 128];
            let n = frame.encode(&mut buf).unwrap();
            for pt in ALL_TYPES {
                let expected = match frame {
                    Frame::Padding { .. } | Frame::Ping => true,
                    Frame::ConnectionClose(c) if c.frame_type.is_some() => true,
                    Frame::Ack(_) | Frame::Crypto { .. } => pt != PacketType::ZeroRtt,
                    Frame::HandshakeDone => pt == PacketType::OneRtt,
                    _ => matches!(pt, PacketType::ZeroRtt | PacketType::OneRtt),
                };
                let result = parse_frame(&buf[..n], pt);
                sample::pair("allowed", &(result.is_ok()), &(expected));
                if !expected {
                    sample::sample(
                        "error",
                        &(matches!(result, Err(FrameError::NotAllowed { .. }))),
                    );
                }
            }
        }
    })
}

#[test]
fn unknown_unsupported_and_non_minimal_types() {
    sample::collect("frames/unknown_unsupported_and_non_minimal_types", || {
        sample::pair(
            "unknown",
            &(parse_frame(&[0x1f], PacketType::OneRtt)),
            &(Err(FrameError::UnknownType(0x1f))),
        );
        sample::pair(
            "long unknown",
            &(parse_frame(&[0x41, 0x00], PacketType::OneRtt)),
            &(Err(FrameError::UnknownType(0x100))),
        );
        // Short or malformed encodings of these RFC 9000 frames are typed
        // errors.
        for ty in [0x07u8, 0x18, 0x19, 0x1a, 0x1b] {
            let wire = [ty, 0, 0, 0];
            let r = parse_frame(&wire, PacketType::OneRtt);
            if ty == 0x19 {
                // RETIRE_CONNECTION_ID with sequence number 0 is well formed.
                sample::sample("max streams", &(r.is_ok()));
            } else {
                sample::sample(
                    "unsupported",
                    &(matches!(
                        r,
                        Err(FrameError::Truncated { .. } | FrameError::Malformed { .. })
                    )),
                );
            }
        }
        // PING as a two-byte varint.
        sample::pair(
            "nonminimal",
            &(parse_frame(&[0x40, 0x01], PacketType::OneRtt)),
            &(Err(FrameError::NonMinimalType(1))),
        );
        sample::pair(
            "empty",
            &(scan_payload(&[], PacketType::OneRtt, |_| {})),
            &(Err(FrameError::EmptyPayload)),
        );
    })
}

#[test]
fn offset_overflow_is_rejected() {
    sample::collect("frames/offset_overflow_is_rejected", || {
        // CRYPTO at offset 2^62-1 with one byte of data.
        let wire = [
            0x06, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01, 0xaa,
        ];
        sample::pair(
            "overflow",
            &(parse_frame(&wire, PacketType::Initial)),
            &(Err(FrameError::OffsetOverflow { frame_type: 6 })),
        );
        let f = Frame::Crypto {
            offset: (1 << 62) - 1,
            data: b"x",
        };
        sample::pair(
            "encoding",
            &(f.encode(&mut [0u8; 32])),
            &(Err(FrameError::Encode)),
        );
    })
}

#[test]
fn payload_scan_summarises_ack_eliciting_and_in_flight() {
    sample::collect(
        "frames/payload_scan_summarises_ack_eliciting_and_in_flight",
        || {
            let mut buf = [0u8; 64];
            let ranges = ack_ranges();
            let ack = Frame::Ack(AckFrame::from_ranges(&ranges, 0, None).unwrap());
            let n = ack.encode(&mut buf).unwrap();
            let info = scan_payload(&buf[..n], PacketType::OneRtt, |_| {}).unwrap();
            sample::sample("idle", &(!info.ack_eliciting && !info.in_flight));
            let m = Frame::Padding { len: 4 }.encode(&mut buf[n..]).unwrap();
            let info = scan_payload(&buf[..n + m], PacketType::OneRtt, |_| {}).unwrap();
            sample::sample("padding", &(!info.ack_eliciting && info.in_flight));
            sample::sample("frames", &(info.frames));
            let k = Frame::Ping.encode(&mut buf[n + m..]).unwrap();
            let mut seen = 0;
            let info = scan_payload(&buf[..n + m + k], PacketType::OneRtt, |_| seen += 1).unwrap();
            sample::sample("ping", &(info.ack_eliciting && info.in_flight));
            sample::sample("seen", &(seen));
        },
    )
}

#[test]
fn every_truncation_point_is_an_error_not_a_panic() {
    sample::collect(
        "frames/every_truncation_point_is_an_error_not_a_panic",
        || {
            let ranges = ack_ranges();
            for frame in sample_frames(&ranges) {
                let mut buf = [0u8; 128];
                let n = frame.encode(&mut buf).unwrap();
                for cut in 1..n {
                    let result = parse_frame(&buf[..cut], PacketType::OneRtt);
                    match (frame, result) {
                        // PADDING runs are any length.
                        (Frame::Padding { .. }, Ok((Frame::Padding { len }, _))) => {
                            sample::pair("padding length", &(len), &(cut))
                        }
                        (_, Ok(parsed)) => sample::sample("unexpected frame", &parsed),
                        (_, Err(FrameError::Truncated { .. })) => {}
                        (_, Err(e)) => sample::sample("unexpected error", &e),
                    }
                }
            }
        },
    )
}

#[test]
fn random_bytes_never_panic() {
    sample::collect("frames/random_bytes_never_panic", || {
        // Keep the deterministic run bounded in memory: maximum absolute
        // difference and independent counts preserve every equality.
        let mut range_difference = 0;
        let mut decoded = 0u64;
        let mut encoded = 0u64;
        let mut rng = Rng(0x77a2_0201);
        let ranges = ack_ranges();
        let mut seeds = Vec::new();
        for frame in sample_frames(&ranges) {
            let mut buf = [0u8; 128];
            let n = frame.encode(&mut buf).unwrap();
            seeds.push(buf[..n].to_vec());
        }
        for i in 0..300_000u32 {
            let buf = if i.is_multiple_of(2) {
                let len = rng.below(48) as usize;
                let mut b = rng.bytes(len);
                if let Some(first) = b.first_mut() {
                    *first &= 0x1f; // mostly known frame types
                }
                b
            } else {
                let mut p = seeds[rng.below(seeds.len() as u64) as usize].clone();
                let at = rng.below(p.len() as u64) as usize;
                p[at] = rng.next() as u8;
                p
            };
            let pt = ALL_TYPES[rng.below(4) as usize];
            let mut consumed = 0;
            for frame in frames(&buf, pt) {
                let Ok(frame) = frame else { break };
                consumed += 1;
                if let Frame::Ack(a) = frame {
                    // Validated ranges iterate without arithmetic surprises.
                    let count = a.ranges().count() as u64;
                    range_difference = range_difference.max(count.abs_diff(a.range_count()));
                    let _ = a.smallest();
                }
                let mut out = vec![0u8; buf.len() + 16];
                encoded += u64::from(frame.encode(&mut out).is_ok());
            }
            decoded += consumed;
            let _ = parse_all(&buf, pt);
        }
        sample::sample("range difference", &range_difference);
        sample::pair("encoded", &encoded, &decoded);
    })
}
