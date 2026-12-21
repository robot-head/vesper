pub mod observe;
use arrow2::{
    array::PrimitiveArray,
    io::ipc::read::{StreamReader, StreamState},
};
use core::num::NonZeroU64;
use observe::Trace;
use std::io::Cursor;
use vesper_beacon::*;
use vesper_beacon_arrow::*;

fn nz(n: u64) -> NonZeroU64 {
    NonZeroU64::new(n).unwrap()
}
fn limits() -> ExportLimits {
    ExportLimits {
        max_rows: MAX_ROWS,
        max_attribute_bytes: MAX_ROWS * 10,
        max_intermediate_bytes: 16 * 1024 * 1024,
        max_output_bytes: 8 * 1024 * 1024,
    }
}
fn verify(bytes: &[u8], records: &[SpanRecord]) {
    let mut t = Trace::default();
    t.words(&[records.len() as u64]);
    descriptors(&mut t, bytes);
    let mut input = Cursor::new(bytes);
    let metadata = arrow2::io::ipc::read::read_stream_metadata(&mut input).unwrap();
    t.bytes(SCHEMA_VERSION.as_bytes());
    for key in [
        "vesper.schema",
        "vesper.schema_codes",
        "vesper.status_codes",
        "vesper.redacted_marker",
        "vesper.error_codes",
        "vesper.attribute_codes",
    ] {
        t.bytes(metadata.schema.metadata[key].as_bytes());
    }
    t.words(&[metadata.schema.fields.len() as u64]);
    for field in &metadata.schema.fields {
        t.bytes(field.name.as_bytes());
        t.words(&[field.is_nullable as u64]);
        t.bytes(format!("{:?}", field.data_type).as_bytes());
    }
    let mut reader = StreamReader::new(input, metadata, None);
    let StreamState::Some(chunk) = reader.next().unwrap().unwrap() else {
        panic!("missing record batch")
    };
    t.words(&[chunk.len() as u64, chunk.arrays().len() as u64]);
    for column in chunk.arrays() {
        t.words(&[column.null_count() as u64]);
    }
    for (row, record) in records.iter().enumerate() {
        let (status, error) = match record.status {
            SpanStatus::Ok => (0, 0),
            SpanStatus::Error(code) => (
                1,
                match code {
                    ErrorCode::InvalidInput => 1,
                    ErrorCode::Storage => 2,
                    ErrorCode::Timeout => 3,
                    ErrorCode::Cancelled => 4,
                },
            ),
        };
        let (attribute, value) = match record.attribute {
            PrimaryAttribute::None => (0, 0),
            PrimaryAttribute::ItemCount(n) => (1, n),
            PrimaryAttribute::ByteCount(n) => (2, n),
            PrimaryAttribute::Redacted(_) => (3, 0),
        };
        let expected_wide = [
            (record.context.trace_id() >> 64) as u64,
            record.context.trace_id() as u64,
            record.context.span_id(),
            record.parent_span_id,
            record.start_unix_ns,
            record.duration_ns,
            value,
        ];
        for (i, expected) in [0, 1, 2, 3, 4, 5, 11].into_iter().zip(expected_wide) {
            let column = chunk.arrays()[i]
                .as_any()
                .downcast_ref::<PrimitiveArray<u64>>()
                .unwrap();
            t.words(&[column.value(row), expected]);
        }
        let schema = match record.schema {
            SpanSchema::Request => 0,
            SpanSchema::StorageAppend => 1,
            SpanSchema::Background => 2,
        };
        for (i, expected) in (6..11).zip([
            record.context.trace_flags(),
            schema,
            status,
            error,
            attribute,
        ]) {
            let column = chunk.arrays()[i]
                .as_any()
                .downcast_ref::<PrimitiveArray<u8>>()
                .unwrap();
            t.words(&[column.value(row).into(), expected.into()]);
        }
    }
    t.words(&[reader.next().is_none() as u64]);
    t.verdict("columns");
}
fn sample_ring() -> TelemetryRing<8> {
    let pool = SpanPool::<1>::new(u128::MAX, nz(1), 0xfe).unwrap();
    let mut ring = TelemetryRing::default();
    let attributes = [
        PrimaryAttribute::None,
        PrimaryAttribute::ItemCount(u64::MAX),
        PrimaryAttribute::ByteCount(0),
        PrimaryAttribute::Redacted(Secret::new("must not leak").redact()),
        PrimaryAttribute::ItemCount(0),
        PrimaryAttribute::ByteCount(u64::MAX),
    ];
    for (i, attribute) in attributes.into_iter().enumerate() {
        let parent = if i == 0 {
            None
        } else {
            Some(W3cSpanContext::new(u128::MAX, u64::MAX, 0xff).unwrap())
        };
        let span = pool
            .start_span(
                parent,
                [
                    SpanSchema::Request,
                    SpanSchema::StorageAppend,
                    SpanSchema::Background,
                ][i % 3],
                u64::MAX - i as u64,
                0,
            )
            .unwrap();
        match i {
            0 => span.finish_ok(&mut ring, u64::MAX, attribute).unwrap(),
            1 => span
                .finish_err(&mut ring, 1, ErrorCode::InvalidInput, attribute)
                .unwrap(),
            2 => span
                .finish_err(&mut ring, 2, ErrorCode::Storage, attribute)
                .unwrap(),
            3 => span
                .finish_err(&mut ring, 3, ErrorCode::Timeout, attribute)
                .unwrap(),
            4 => span.cancel(&mut ring, 4).unwrap(),
            _ => span.finish_ok(&mut ring, 5, attribute).unwrap(),
        }
    }
    ring
}
#[test]
fn independent_arrow2_reader_compares_every_column_and_metadata() {
    let mut ring = sample_ring();
    let records: Vec<_> = ring.records().collect();
    let bytes = export_ring(&mut ring, usize::MAX, limits()).unwrap();
    let mut t = Trace::default();
    t.words(&[ring.is_empty() as u64]);
    verify(&bytes, &records);
    t.bytes(&bytes);
    t.verdict("privacy");
}
#[test]
fn empty_partial_owned_batch_and_fifo_wraparound() {
    let mut ring = sample_ring();
    let expected: Vec<_> = ring.records().collect();
    let empty = export_ring(&mut ring, 0, limits()).unwrap();
    verify(&empty, &[]);
    let mut t = Trace::default();
    t.words(&[ring.len() as u64]);
    let partial = export_ring(&mut ring, 2, limits()).unwrap();
    verify(&partial, &expected[..2]);
    let batch = ring.drain::<2>();
    let bytes = export_batch(&batch, limits()).unwrap();
    verify(&bytes, &expected[2..4]);
    t.words(&[batch.len() as u64]); // Export borrows and preserves batch on success.
    let rest = export_ring(&mut ring, 8, limits()).unwrap();
    verify(&rest, &expected[4..]);
    verify(&export_ring(&mut ring, 8, limits()).unwrap(), &[]);
    let pool = SpanPool::<1>::new(1, nz(u64::MAX), 0).unwrap();
    pool.start_span(None, SpanSchema::Request, 0, 0)
        .unwrap()
        .cancel(&mut ring, 0)
        .unwrap();
    let expected: Vec<_> = ring.records().collect();
    verify(&export_ring(&mut ring, 8, limits()).unwrap(), &expected);
    t.words(&[expected[0].context.span_id()]);
    t.verdict("fifo");
}
#[test]
fn all_preflight_errors_preserve_records_for_retry_and_exact_reservations_pass() {
    let mut ring = sample_ring();
    let expected: Vec<_> = ring.records().collect();
    let plan = plan_ring(&ring, 8, limits()).unwrap();
    let mut t = Trace::default();
    t.words(&[
        plan.rows as u64,
        plan.values_bytes as u64,
        plan.attribute_bytes as u64,
    ]);
    t.bytes(format!("{expected:?}").as_bytes());
    for (bad, kind) in [
        (
            ExportLimits {
                max_rows: 5,
                ..limits()
            },
            "rows",
        ),
        (
            ExportLimits {
                max_attribute_bytes: 33,
                ..limits()
            },
            "attribute",
        ),
        (
            ExportLimits {
                max_intermediate_bytes: plan.intermediate_reservation - 1,
                ..limits()
            },
            "intermediate",
        ),
        (
            ExportLimits {
                max_output_bytes: plan.output_reservation - 1,
                ..limits()
            },
            "output",
        ),
    ] {
        let error = export_ring(&mut ring, 8, bad).unwrap_err();
        t.bytes(kind.as_bytes());
        t.bytes(format!("{error:?}").as_bytes());
        t.bytes(format!("{:?}", ring.records().collect::<Vec<_>>()).as_bytes());
    }
    let exact = ExportLimits {
        max_rows: 6,
        max_attribute_bytes: 34,
        max_intermediate_bytes: plan.intermediate_reservation,
        max_output_bytes: plan.output_reservation,
    };
    let bytes = export_ring(&mut ring, 8, exact).unwrap();
    t.words(&[bytes.len() as u64, plan.output_reservation as u64]);
    verify(&bytes, &expected);
    t.words(&[ring.is_empty() as u64]);
    let mut ring = sample_ring();
    let batch = ring.drain::<8>();
    t.words(&[export_batch(
        &batch,
        ExportLimits {
            max_rows: 0,
            ..limits()
        },
    )
    .is_err() as u64]);
    t.verdict("preflight");
    verify(&export_batch(&batch, limits()).unwrap(), &expected);
}
#[test]
fn bitmap_alignment_and_hard_row_boundary_interoperate() {
    for count in [0, 1, 7, 8, 9, 63, 64, 65] {
        let pool = SpanPool::<1>::new(1, nz(1), 1).unwrap();
        let mut ring = TelemetryRing::<65>::default();
        for _ in 0..count {
            pool.start_span(None, SpanSchema::Request, 0, 0)
                .unwrap()
                .finish_ok(&mut ring, 0, PrimaryAttribute::None)
                .unwrap();
        }
        let records: Vec<_> = ring.records().collect();
        let plan = plan_ring(&ring, usize::MAX, limits()).unwrap();
        let bytes = export_ring(&mut ring, usize::MAX, limits()).unwrap();
        let mut t = Trace::default();
        t.words(&[bytes.len() as u64, plan.output_reservation as u64]);
        t.verdict("boundary");
        verify(&bytes, &records);
    }
    // Fixed-capacity core rings are caller-owned. A larger test thread stack
    // accommodates the maximum-size input without changing core allocation policy.
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
            let pool = SpanPool::<1>::new(1, nz(1), 1).unwrap();
            let mut ring = TelemetryRing::<MAX_ROWS>::default();
            for _ in 0..MAX_ROWS {
                pool.start_span(None, SpanSchema::Request, 0, 0)
                    .unwrap()
                    .finish_ok(&mut ring, 0, PrimaryAttribute::None)
                    .unwrap();
            }
            let records: Vec<_> = ring.records().collect();
            let plan = plan_ring(&ring, usize::MAX, limits()).unwrap();
            let bytes = export_ring(&mut ring, usize::MAX, limits()).unwrap();
            let mut t = Trace::default();
            t.words(&[bytes.len() as u64, plan.output_reservation as u64]);
            t.verdict("boundary");
            verify(&bytes, &records);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn zero_capacity_inputs_are_valid_empty_arrow_streams() {
    let mut ring = TelemetryRing::<0>::default();
    let limits = ExportLimits {
        max_rows: 0,
        max_attribute_bytes: 0,
        ..limits()
    };
    verify(&export_ring(&mut ring, usize::MAX, limits).unwrap(), &[]);
    let batch = ColumnBatch::<0>::default();
    verify(&export_batch(&batch, limits).unwrap(), &[]);
}

// Preserve the independent FlatBuffers reader and numeric conversions.
// Anvil checks the descriptor layout and bounds against the row count.
fn descriptors(t: &mut Trace, bytes: &[u8]) {
    t.words(&[bytes.len() as u64, METADATA_ALLOWANCE as u64]);
    t.bytes(&bytes[..4]);
    let schema_len = u32::from_le_bytes(bytes[4..8].try_into().unwrap()) as usize;
    t.words(&[schema_len as u64]);
    let offset = 8 + schema_len;
    t.bytes(&bytes[offset..offset + 4]);
    let message_len =
        u32::from_le_bytes(bytes[offset + 4..offset + 8].try_into().unwrap()) as usize;
    let body_start = offset + 8 + message_len;
    let message = arrow_ipc::root_as_message(&bytes[offset + 8..body_start]).unwrap();
    let batch = message.header_as_record_batch().unwrap();
    let nodes = batch.nodes().unwrap();
    let buffers = batch.buffers().unwrap();
    let body_len = usize::try_from(message.bodyLength()).unwrap();
    t.words(&[
        message_len as u64,
        body_start as u64,
        batch.length() as u64,
        nodes.len() as u64,
        buffers.len() as u64,
        body_len as u64,
    ]);
    for i in 0..nodes.len() {
        t.words(&[
            nodes.get(i).length() as u64,
            nodes.get(i).null_count() as u64,
        ]);
    }
    for i in 0..buffers.len() {
        let descriptor = buffers.get(i);
        let offset = usize::try_from(descriptor.offset()).unwrap();
        let len = usize::try_from(descriptor.length()).unwrap();
        t.words(&[offset as u64, len as u64]);
    }
}
