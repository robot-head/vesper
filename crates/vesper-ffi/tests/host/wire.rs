#[path = "sample.rs"]
pub mod sample;

use vesper_ffi::*;
fn unsigned(bits: u16, endian: Endian) -> WireType {
    WireType::Integer(Integer::unsigned(bits, endian))
}
fn signed(bits: u16, endian: Endian) -> WireType {
    WireType::Integer(Integer::signed(bits, endian))
}
fn layout(fields: Vec<Field>) -> Result<WireLayout, LayoutError> {
    Registry::new([Declaration::new("Record", fields)])
        .unwrap()
        .compile("Record")
}
fn kafka() -> WireLayout {
    layout(vec![
        Field::new("base_offset", signed(64, Endian::Big)),
        Field::new("batch_length", signed(32, Endian::Big)),
        Field::new("partition_leader_epoch", signed(32, Endian::Big)),
        Field::new("magic", unsigned(8, Endian::Native)),
        Field::new("crc", unsigned(32, Endian::Big)),
        Field::new("attributes", unsigned(16, Endian::Big)),
        Field::new("last_offset_delta", signed(32, Endian::Big)),
        Field::new("base_timestamp", signed(64, Endian::Big)),
        Field::new("max_timestamp", signed(64, Endian::Big)),
        Field::new("producer_id", signed(64, Endian::Big)),
        Field::new("producer_epoch", signed(16, Endian::Big)),
        Field::new("base_sequence", signed(32, Endian::Big)),
        Field::new("records_count", signed(32, Endian::Big)),
    ])
    .unwrap()
}
#[test]
fn kafka_is_exactly_61_bytes_and_projects_unaligned_bytes_without_copying() {
    sample::collect(
        "wire/kafka_is_exactly_61_bytes_and_projects_unaligned_bytes_without_copying",
        || {
            let layout = kafka();
            sample::sample("bytes", &(layout.size()));
            sample::sample("alignment", &(layout.alignment()));
            sample::pair(
                "offsets",
                &(layout
                    .fields()
                    .iter()
                    .map(FieldLayout::offset)
                    .collect::<Vec<_>>()),
                &(vec![0, 8, 12, 16, 17, 21, 23, 27, 35, 43, 51, 53, 57]),
            );
            let mut packet = [0xaa; 68];
            let base = packet.as_ptr();
            let (mut header, payload) = initialize_wire(&layout, &mut packet[1..]).unwrap();
            sample::pair(
                "alias",
                &(header.as_bytes().as_ptr() as usize),
                &(base as usize + 1),
            );
            sample::pair("payload", &(payload), &(&[0xaa; 6]));
            header.write_i64(&["base_offset"], -123_456).unwrap();
            header.write_u64(&["crc"], 0x12345678).unwrap();
            header
                .write_i64(&["producer_epoch"], i16::MIN as i64)
                .unwrap();
            sample::pair(
                "checksum",
                &(&header.as_bytes()[17..21]),
                &(&[0x12, 0x34, 0x56, 0x78]),
            );
            sample::pair(
                "base",
                &(header.read_i64(&["base_offset"])),
                &(Ok(-123_456)),
            );
            sample::pair(
                "epoch",
                &(header.read_i64(&["producer_epoch"])),
                &(Ok(i16::MIN as i64)),
            );
            payload[0] = 0x42;
            sample::pair("prefix", &(packet[0]), &(0xaa));
            sample::pair("suffix", &(packet[62]), &(0x42));
            sample::pair(
                "word",
                &(view_wire(&layout, &packet[1..]).unwrap().read_u64(&["crc"])),
                &(Ok(0x12345678)),
            );
        },
    )
}
#[test]
fn endian_and_signed_width_boundaries_round_trip_and_reject_truncation() {
    sample::collect(
        "wire/endian_and_signed_width_boundaries_round_trip_and_reject_truncation",
        || {
            for endian in [Endian::Little, Endian::Big, Endian::Native] {
                for bits in [8, 16, 32, 64] {
                    let layout = layout(vec![
                        Field::new("u", unsigned(bits, endian)),
                        Field::new("i", signed(bits, endian)),
                    ])
                    .unwrap();
                    #[repr(align(8))]
                    struct Aligned([u8; 16]);
                    let mut buffer = Aligned([0; 16]);
                    let (mut view, _) = initialize_wire(&layout, &mut buffer.0).unwrap();
                    let max_u = u64::MAX >> (64 - bits);
                    let max_i = i64::MAX >> (64 - bits);
                    let min_i = i64::MIN >> (64 - bits);
                    for value in [0, 1, max_u] {
                        view.write_u64(&["u"], value).unwrap();
                        sample::pair("unsigned", &(view.read_u64(&["u"])), &(Ok(value)));
                    }
                    for value in [min_i, -1, 0, 1, max_i] {
                        view.write_i64(&["i"], value).unwrap();
                        sample::pair("signed", &(view.read_i64(&["i"])), &(Ok(value)));
                    }
                    let before = view.as_bytes().to_vec();
                    if bits < 64 {
                        sample::pair(
                            "above maximum",
                            &(view.write_u64(&["u"], max_u + 1)),
                            &(Err(ViewError::OutOfRange)),
                        );
                        sample::pair(
                            "above signed",
                            &(view.write_i64(&["i"], max_i + 1)),
                            &(Err(ViewError::OutOfRange)),
                        );
                        sample::pair(
                            "below minimum",
                            &(view.write_i64(&["i"], min_i - 1)),
                            &(Err(ViewError::OutOfRange)),
                        );
                    }
                    sample::pair(
                        "signedness",
                        &(view.write_i64(&["u"], 0)),
                        &(Err(ViewError::SignednessMismatch)),
                    );
                    sample::pair(
                        "unsignedness",
                        &(view.write_u64(&["i"], 0)),
                        &(Err(ViewError::SignednessMismatch)),
                    );
                    sample::pair("unchanged", &(view.as_bytes()), &(before));
                    sample::pair(
                        "read",
                        &(view.read_i64(&["u"])),
                        &(Err(ViewError::SignednessMismatch)),
                    );
                }
            }
        },
    )
}
#[test]
fn natural_alignment_requires_explicit_internal_and_tail_padding() {
    sample::collect(
        "wire/natural_alignment_requires_explicit_internal_and_tail_padding",
        || {
            let err = layout(vec![
                Field::new("a", unsigned(8, Endian::Native)),
                Field::new("b", unsigned(32, Endian::Native)),
            ])
            .unwrap_err();
            sample::pair("field", &(err.field.as_deref()), &(Some("b")));
            sample::pair(
                "layout",
                &(err.kind),
                &(LayoutErrorKind::ImplicitPadding {
                    offset: 1,
                    alignment: 4,
                    suggested_bytes: 3,
                }),
            );
            sample::sample("padding", &(err.to_string()));
            let err = layout(vec![
                Field::new("a", unsigned(32, Endian::Native)),
                Field::new("b", unsigned(8, Endian::Native)),
            ])
            .unwrap_err();
            sample::sample("tail", &(err.field));
            sample::pair(
                "offset",
                &(err.kind),
                &(LayoutErrorKind::ImplicitPadding {
                    offset: 5,
                    alignment: 4,
                    suggested_bytes: 3,
                }),
            );
            let padded = layout(vec![
                Field::new("a", unsigned(8, Endian::Native)),
                Field::new("pad", WireType::ZeroPad(3)),
                Field::new("b", unsigned(32, Endian::Native)),
            ])
            .unwrap();
            sample::sample("bytes", &(padded.size()));
            sample::sample("alignment", &(padded.alignment()));
        },
    )
}
#[test]
fn views_check_length_and_natural_base_alignment() {
    sample::collect("wire/views_check_length_and_natural_base_alignment", || {
        let layout = layout(vec![Field::new("word", unsigned(64, Endian::Native))]).unwrap();
        #[repr(align(8))]
        struct Aligned([u8; 24]);
        let mut buffer = Aligned([0; 24]);
        sample::sample(
            "short",
            &(matches!(
                view_wire(&layout, &buffer.0[..7]),
                Err(ViewError::ShortBuffer {
                    needed: 8,
                    actual: 7
                })
            )),
        );
        sample::sample(
            "unaligned",
            &(matches!(
                view_wire(&layout, &buffer.0[1..]),
                Err(ViewError::Misaligned { required: 8 })
            )),
        );
        sample::sample(
            "unaligned split",
            &(matches!(
                split_wire_mut(&layout, &mut buffer.0[1..]),
                Err(ViewError::Misaligned { required: 8 })
            )),
        );
        let (mut header, payload) = split_wire_mut(&layout, &mut buffer.0).unwrap();
        header.write_u64(&["word"], 42).unwrap();
        payload.fill(7);
        sample::pair("write", &(header.read_u64(&["word"])), &(Ok(42)));
        sample::pair("payload", &(payload), &(&[7; 16]));
        let (read, tail) = split_wire(&layout, &buffer.0).unwrap();
        sample::pair("read", &(read.read_u64(&["word"])), &(Ok(42)));
        sample::pair("tail", &(tail), &(&[7; 16]));
    })
}
#[test]
fn nested_views_mutate_the_original_and_padding_has_explicit_canonical_validation() {
    sample::collect(
        "wire/nested_views_mutate_the_original_and_padding_has_explicit_canonical_validation",
        || {
            let inner = Declaration::new(
                "Inner",
                vec![
                    Field::new("v", unsigned(16, Endian::Big)),
                    Field::new("pad", WireType::ZeroPad(2)),
                    Field::new("bytes", WireType::ByteArray(2)),
                ],
            );
            let outer = Declaration::new(
                "Outer",
                vec![
                    Field::new("tag", unsigned(8, Endian::Native)),
                    Field::new("inner", WireType::Struct("Inner".into())),
                    Field::new("pad", WireType::ZeroPad(1)),
                ],
            );
            let layout = Registry::new([inner, outer])
                .unwrap()
                .compile("Outer")
                .unwrap();
            let mut buffer = [0xaa; 8];
            let (mut view, _) = initialize_wire(&layout, &mut buffer).unwrap();
            sample::pair("padding", &(view.validate_padding()), &(Ok(())));
            view.write_u64(&["inner", "v"], 0x1234).unwrap();
            view.bytes_mut(&["inner", "bytes"])
                .unwrap()
                .copy_from_slice(&[5, 6]);
            view.project_mut(&["inner"])
                .unwrap()
                .write_u64(&["v"], 0xabcd)
                .unwrap();
            sample::pair(
                "project",
                &(view.as_view().project(&["inner"]).unwrap().read_u64(&["v"])),
                &(Ok(0xabcd)),
            );
            sample::pair(
                "bytes",
                &(view.as_bytes()),
                &(&[0, 0xab, 0xcd, 0, 0, 5, 6, 0]),
            );
            sample::pair(
                "mutable",
                &(view.bytes_mut(&["pad"])),
                &(Err(ViewError::ExpectedBytes)),
            );
            let mut other = buffer;
            other[3] = 1;
            other[7] = 2;
            let foreign = view_wire(&layout, &other).unwrap();
            sample::pair(
                "foreign",
                &(foreign.validate_padding()),
                &(Err(ViewError::NonZeroPadding { offset: 3 })),
            );
            sample::pair("equal", &(layout.semantic_eq(&buffer, &other)), &(Ok(true)));
            other[2] ^= 1;
            sample::pair(
                "different",
                &(layout.semantic_eq(&buffer, &other)),
                &(Ok(false)),
            );
        },
    )
}
#[test]
fn invalid_types_names_nesting_and_size_overflow_fail_closed() {
    sample::collect(
        "wire/invalid_types_names_nesting_and_size_overflow_fail_closed",
        || {
            for ty in [
                WireType::Bool,
                WireType::SparseEnum,
                WireType::Unsupported("pointer".into()),
            ] {
                sample::sample(
                    "invalid",
                    &(matches!(
                        layout(vec![Field::new("invalid", ty)]).unwrap_err().kind,
                        LayoutErrorKind::UnsupportedType(_)
                    )),
                );
            }
            sample::pair(
                "width",
                &(layout(vec![Field::new("a", unsigned(7, Endian::Big))])
                    .unwrap_err()
                    .kind),
                &(LayoutErrorKind::InvalidIntegerWidth(7)),
            );
            sample::sample(
                "size",
                &(layout(vec![
                    Field::new("a", WireType::ByteArray(usize::MAX)),
                    Field::new("b", WireType::ByteArray(1)),
                ])
                .unwrap_err()
                .kind),
            );
            sample::sample(
                "duplicate",
                &(layout(vec![
                    Field::new("a", unsigned(8, Endian::Native)),
                    Field::new("a", unsigned(8, Endian::Native)),
                ])
                .unwrap_err()
                .kind),
            );
            sample::sample(
                "empty",
                &(layout(vec![Field::new("", WireType::ZeroPad(0))])
                    .unwrap_err()
                    .kind),
            );
            sample::pair(
                "unknown",
                &(layout(vec![Field::new("x", WireType::Struct("Missing".into()))])
                    .unwrap_err()
                    .kind),
                &(LayoutErrorKind::UnknownStruct("Missing".into())),
            );
            sample::sample(
                "declaration",
                &(Registry::new([Declaration::new("A", vec![]), Declaration::new("A", vec![])])
                    .err()
                    .unwrap()
                    .kind),
            );
            let cycle = Registry::new([
                Declaration::new("A", vec![Field::new("b", WireType::Struct("B".into()))]),
                Declaration::new("B", vec![Field::new("a", WireType::Struct("A".into()))]),
            ])
            .unwrap()
            .compile("A")
            .unwrap_err();
            sample::pair(
                "recursion",
                &(cycle.kind),
                &(LayoutErrorKind::RecursiveStruct(vec!["A".into(), "B".into(), "A".into()])),
            );
        },
    )
}
#[test]
fn projections_reject_invalid_paths_and_field_kinds() {
    sample::collect(
        "wire/projections_reject_invalid_paths_and_field_kinds",
        || {
            let layout = layout(vec![
                Field::new("n", unsigned(8, Endian::Big)),
                Field::new("bytes", WireType::ByteArray(2)),
            ])
            .unwrap();
            let mut bytes = [0; 3];
            let (mut view, _) = initialize_wire(&layout, &mut bytes).unwrap();
            sample::pair("empty", &(view.read_u64(&[])), &(Err(ViewError::EmptyPath)));
            sample::pair(
                "absent",
                &(view.read_u64(&["missing"])),
                &(Err(ViewError::UnknownField("missing".into()))),
            );
            sample::pair(
                "nesting",
                &(view.read_u64(&["n", "x"])),
                &(Err(ViewError::ExpectedStruct)),
            );
            sample::pair(
                "integer",
                &(view.read_u64(&["bytes"])),
                &(Err(ViewError::ExpectedInteger)),
            );
            sample::pair(
                "bytes",
                &(view.bytes_mut(&["n"])),
                &(Err(ViewError::ExpectedBytes)),
            );
            sample::sample(
                "projection",
                &(matches!(view.project_mut(&["n"]), Err(ViewError::ExpectedStruct))),
            );
        },
    )
}

#[test]
fn adversarial_nesting_and_zero_sized_expansion_are_bounded() {
    sample::collect(
        "wire/adversarial_nesting_and_zero_sized_expansion_are_bounded",
        || {
            let deep = (0..130)
                .map(|i| {
                    Declaration::new(
                        format!("D{i}"),
                        if i == 129 {
                            vec![]
                        } else {
                            vec![Field::new("child", WireType::Struct(format!("D{}", i + 1)))]
                        },
                    )
                })
                .collect::<Vec<_>>();
            sample::sample(
                "depth",
                &(Registry::new(deep).unwrap().compile("D0").unwrap_err().kind),
            );
            let repeated = (0..18)
                .map(|i| {
                    Declaration::new(
                        format!("D{i}"),
                        if i == 0 {
                            vec![Field::new("empty", WireType::ByteArray(0))]
                        } else {
                            vec![
                                Field::new("left", WireType::Struct(format!("D{}", i - 1))),
                                Field::new("right", WireType::Struct(format!("D{}", i - 1))),
                            ]
                        },
                    )
                })
                .collect::<Vec<_>>();
            sample::sample(
                "complexity",
                &(Registry::new(repeated)
                    .unwrap()
                    .compile("D17")
                    .unwrap_err()
                    .kind),
            );
        },
    )
}
#[test]
fn failed_construction_and_writes_leave_bytes_unchanged() {
    sample::collect(
        "wire/failed_construction_and_writes_leave_bytes_unchanged",
        || {
            let layout = layout(vec![Field::new("word", unsigned(32, Endian::Native))]).unwrap();
            #[repr(align(4))]
            struct Aligned([u8; 8]);
            let mut buffer = Aligned([0x7b; 8]);
            sample::sample(
                "short",
                &(initialize_wire(&layout, &mut buffer.0[..3]).is_err()),
            );
            sample::pair("after length", &(buffer.0), &([0x7b; 8]));
            sample::sample(
                "unaligned",
                &(initialize_wire(&layout, &mut buffer.0[1..]).is_err()),
            );
            sample::pair("after alignment", &(buffer.0), &([0x7b; 8]));
            let (mut view, _) = split_wire_mut(&layout, &mut buffer.0).unwrap();
            sample::pair(
                "overflow",
                &(view.write_u64(&["word"], u64::MAX)),
                &(Err(ViewError::OutOfRange)),
            );
            sample::pair("after write", &(view.as_bytes()), &(&[0x7b; 4]));
        },
    )
}
