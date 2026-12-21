pub mod sample;

use vesper_bench::wire::{
    AvailabilityMask, PMU_SAMPLE_WIRE_BYTES, PmuField, PmuSample, PmuSampleWire, WireError,
    backend_bound_bp,
};

#[test]
fn layout_is_exactly_one_padding_free_cache_line() {
    crate::sample::collect("wire/layout_is_exactly_one_padding_free_cache_line", || {
        crate::sample::sample("width", &(PMU_SAMPLE_WIRE_BYTES));
        let mut next = 0;
        for field in PmuField::ALL {
            let (offset, width) = field.span();
            crate::sample::pair("field offset", &(offset), &(next));
            crate::sample::sample("alignment", &(offset % width));
            next = offset + width;
        }
        crate::sample::sample("final byte", &(next));
    })
}

#[test]
fn encoding_is_little_endian_and_round_trips() {
    crate::sample::collect("wire/encoding_is_little_endian_and_round_trips", || {
        let wire = PmuSampleWire {
            ref_cycles: 0x0102_0304_0506_0708,
            instructions_retired: 2,
            l1d_read_misses: 3,
            llc_misses: 4,
            branch_mispredicts: 5,
            simd_vec_uops_retired: 6,
            arena_bump_bytes: u64::MAX,
            tma_backend_bound_slots_bp: 10_000,
            icache_rand_offset_bytes: 4032,
        };
        let bytes = wire.encode().unwrap();
        crate::sample::sample("cycles", &(&bytes[..8]));
        crate::sample::sample("arena bytes", &(&bytes[48..56]));
        crate::sample::sample("basis points", &(&bytes[56..60]));
        crate::sample::sample("cache offset", &(&bytes[60..64]));
        crate::sample::pair(
            "round trip",
            &(PmuSampleWire::decode(&bytes).unwrap()),
            &(wire),
        );
    })
}

#[test]
fn malformed_records_are_typed_errors() {
    crate::sample::collect("wire/malformed_records_are_typed_errors", || {
        crate::sample::sample("truncated", &(PmuSampleWire::decode(&[0; 63])));
        crate::sample::sample("trailing", &(PmuSampleWire::decode(&[0; 65])));
        let mut bytes = [0u8; 64];
        bytes[56..60].copy_from_slice(&10_001u32.to_le_bytes());
        crate::sample::sample("basis points overflow", &(PmuSampleWire::decode(&bytes)));
        for bad in [4096u32, 65, 1] {
            let mut bytes = [0u8; 64];
            bytes[60..64].copy_from_slice(&bad.to_le_bytes());
            crate::sample::pair(
                "invalid layout",
                &(PmuSampleWire::decode(&bytes)),
                &(Err(WireError::LayoutOffsetOutOfRange(u64::from(bad)))),
            );
        }
        let wire = PmuSampleWire {
            icache_rand_offset_bytes: 100,
            ..PmuSampleWire::default()
        };
        crate::sample::sample("invalid encoding", &(wire.encode().is_err()));
    })
}

#[test]
fn unavailable_fields_are_never_encoded_as_measured_zeroes() {
    crate::sample::collect(
        "wire/unavailable_fields_are_never_encoded_as_measured_zeroes",
        || {
            let mut sample = PmuSample::new();
            sample.set(PmuField::InstructionsRetired, 42).unwrap();
            sample.set(PmuField::ArenaBumpBytes, 0).unwrap();
            if let Err(WireError::Unavailable(missing)) = sample.to_wire() {
                crate::sample::sample("missing count", &missing.len());
                crate::sample::sample(
                    "instructions missing",
                    &missing.contains(&PmuField::InstructionsRetired),
                );
            }
            let (wire, mask) = sample.to_wire_masked().unwrap();
            crate::sample::sample("instruction count", &(wire.instructions_retired));
            crate::sample::sample(
                "zero is available",
                &(mask.contains(PmuField::ArenaBumpBytes)),
            );
            crate::sample::sample("cycles available", &(mask.contains(PmuField::RefCycles)));
            crate::sample::pair(
                "masked sample",
                &(PmuSample::from_wire_masked(&wire, mask)),
                &(sample),
            );
            crate::sample::sample("unknown bit", &(AvailabilityMask::new(1 << 9).is_err()));
            crate::sample::sample(
                "basis points overflow",
                &(sample.set(PmuField::TmaBackendBoundSlotsBp, 10_001)),
            );
            crate::sample::sample(
                "offset overflow",
                &(sample.set(PmuField::IcacheRandOffsetBytes, u64::from(u32::MAX) + 1)),
            );
            for field in PmuField::ALL {
                sample.set(field, 0).unwrap();
            }
            crate::sample::pair(
                "zero record",
                &(sample.to_wire().unwrap()),
                &(PmuSampleWire::default()),
            );
        },
    )
}

#[test]
fn backend_bound_share_is_exact_and_checked() {
    crate::sample::collect("wire/backend_bound_share_is_exact_and_checked", || {
        crate::sample::sample("one third", &(backend_bound_bp(1, 3)));
        crate::sample::sample("one", &(backend_bound_bp(5, 5)));
        crate::sample::sample("maximum", &(backend_bound_bp(u64::MAX, u64::MAX)));
        crate::sample::sample("zero denominator", &(backend_bound_bp(1, 0)));
        crate::sample::sample("above one", &(backend_bound_bp(6, 5)));
    })
}
