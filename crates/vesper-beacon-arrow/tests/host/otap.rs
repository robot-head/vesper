//! OTAP encode/decode, dictionary deltas, schema reset, transport and PII
//! redaction acceptance tests.

pub mod observe;
use arrow_ipc::root_as_message;
use core::num::NonZeroU64;
use observe::{record, Trace};
use std::net::{TcpListener, TcpStream};
use vesper_beacon::*;
use vesper_beacon_arrow::otap::proto::ProtoMessage;
use vesper_beacon_arrow::otap::proto::{ArrowPayloadType, BatchArrowRecords, BatchStatus};
use vesper_beacon_arrow::otap::*;

fn nz(n: u64) -> NonZeroU64 {
    NonZeroU64::new(n).unwrap()
}

/// Completed records: a parentless OK request, an error child, a cancelled
/// background span and a redacted primary attribute.
fn records() -> Vec<SpanRecord> {
    let pool = SpanPool::<4>::new(0x0123_4567_89ab_cdef_fedc_ba98_7654_3210, nz(10), 1).unwrap();
    let mut ring = TelemetryRing::<8>::default();
    let root = pool
        .start_span(None, SpanSchema::Request, 1_700_000_000_000, 100)
        .unwrap();
    let child = pool
        .start_span(
            Some(root.context()),
            SpanSchema::StorageAppend,
            1_700_000_000_050,
            150,
        )
        .unwrap();
    child
        .finish_err(
            &mut ring,
            175,
            ErrorCode::Storage,
            PrimaryAttribute::ByteCount(4096),
        )
        .unwrap();
    let bg = pool
        .start_span(None, SpanSchema::Background, 1_700_000_000_060, 160)
        .unwrap();
    bg.cancel(&mut ring, 161).unwrap();
    let secret = Secret::new("token");
    root.finish_ok(&mut ring, 400, PrimaryAttribute::Redacted(secret.redact()))
        .unwrap();
    let other = pool
        .start_span(None, SpanSchema::Request, 1_700_000_000_070, 170)
        .unwrap();
    other
        .finish_ok(&mut ring, 171, PrimaryAttribute::ItemCount(3))
        .unwrap();
    ring.records().collect()
}

fn roundtrip(batch: &BatchArrowRecords) -> BatchArrowRecords {
    BatchArrowRecords::decode(batch.encode_to_vec().as_slice()).unwrap()
}

fn observe_span(t: &mut Trace, decoded: &DecodedSpan, expected: &SpanRecord) {
    t.bytes(&decoded.trace_id.to_be_bytes());
    t.bytes(&expected.context.trace_id().to_be_bytes());
    t.words(&[decoded.span_id, expected.context.span_id()]);
    record(t, decoded.parent_span_id);
    record(
        t,
        (expected.parent_span_id != 0).then_some(expected.parent_span_id),
    );
    t.words(&[
        decoded.start_unix_ns,
        expected.start_unix_ns,
        decoded.duration_ns,
        expected.duration_ns,
        u64::from(decoded.flags.unwrap()),
        u64::from(expected.context.trace_flags()),
    ]);
    t.bytes(decoded.name.as_bytes());
    t.bytes(span_name(expected.schema).as_bytes());
    t.words(&[decoded.status_code.unwrap() as u64]);
    record(t, &decoded.status_message);
    match expected.status {
        SpanStatus::Ok => t.bytes(b"Ok"),
        SpanStatus::Error(code) => {
            t.bytes(b"Error");
            record(t, Some(error_message(code)));
        }
    }
}

/// Keep the framing bytes as well as the decoded IPC header and dictionary metadata.
fn messages(t: &mut Trace, mut rest: &[u8]) {
    let mut packets = Vec::new();
    while !rest.is_empty() {
        let len = u32::from_le_bytes(rest[4..8].try_into().unwrap()) as usize;
        let message = root_as_message(&rest[8..8 + len]).unwrap();
        let (delta, rows) = match message.header_as_dictionary_batch() {
            Some(d) => (d.isDelta(), d.data().unwrap().length()),
            None => (false, 0),
        };
        packets.push((
            u32::from_le_bytes(rest[..4].try_into().unwrap()),
            message.header_type().0,
            delta,
            rows,
        ));
        rest = &rest[8 + len + message.bodyLength() as usize..];
    }
    t.words(&[packets.len() as u64]);
    for (marker, kind, delta, rows) in packets {
        t.words(&[marker as u64, kind as u64, delta as u64, rows as u64]);
    }
}

#[test]
fn spans_round_trip_with_primary_and_user_attributes() {
    let records = records();
    let mut spans: Vec<OtapSpan> = records.iter().copied().map(OtapSpan::from).collect();
    spans[0]
        .attributes
        .insert("http.method", "POST")
        .unwrap()
        .insert("retry", 2_i64)
        .unwrap()
        .insert("cached", false)
        .unwrap()
        .insert("ratio", 0.25_f64)
        .unwrap();
    let mut encoder = TraceEncoder::new(EncoderConfig::default());
    let batch = roundtrip(&encoder.encode_spans(&spans).unwrap());
    let mut t = Trace::default();
    t.words(&[
        batch.batch_id as u64,
        batch.arrow_payloads.len() as u64,
        batch.arrow_payloads[0].r#type as u64,
        batch.arrow_payloads[1].r#type as u64,
    ]);
    t.bytes(batch.arrow_payloads[0].schema_id.as_bytes());
    let decoded = OtapDecoder::default().decode(&batch).unwrap();
    t.words(&[decoded.spans.len() as u64, records.len() as u64]);
    for (d, r) in decoded.spans.iter().zip(&records) {
        observe_span(&mut t, d, r);
        record(&mut t, &d.attributes);
    }
    t.verdict("otap-spans");
}

#[test]
fn empty_batches_and_missing_attribute_payloads_round_trip() {
    let mut encoder = TraceEncoder::new(EncoderConfig::default());
    let mut decoder = OtapDecoder::default();
    let empty = encoder.encode_spans(&[]).unwrap();
    let mut t = Trace::default();
    t.words(&[
        empty.arrow_payloads.len() as u64,
        decoder.decode(&roundtrip(&empty)).unwrap().spans.len() as u64,
    ]);
    let records = records();
    let plain = OtapSpan::from(SpanRecord {
        attribute: PrimaryAttribute::None,
        ..records[1]
    });
    let batch = encoder.encode_spans(&[plain]).unwrap();
    t.words(&[batch.batch_id as u64, batch.arrow_payloads.len() as u64]);
    let decoded = decoder.decode(&batch).unwrap();
    observe_span(&mut t, &decoded.spans[0], &records[1]);
    t.verdict("otap-empty");
}

#[test]
fn stream_limit_is_inclusive_and_resets_after_failure() {
    let mut encoder = TraceEncoder::new(EncoderConfig::default());
    let first = encoder.encode_spans(&[]).unwrap();
    let second = encoder.encode_spans(&[]).unwrap();
    let exact = first.arrow_payloads[0].record.len() + second.arrow_payloads[0].record.len();
    let decoder = |max_stream_bytes| {
        OtapDecoder::new(DecodeLimits {
            max_stream_bytes,
            ..DecodeLimits::default()
        })
    };
    let mut fits = decoder(exact);
    fits.decode(&first).unwrap();
    fits.decode(&second).unwrap();
    let mut short = decoder(exact - 1);
    short.decode(&first).unwrap();
    let mut t = Trace::default();
    record(&mut t, short.decode(&second).unwrap_err());
    t.words(&[short.stream_count() as u64]);
    short.decode(&first).unwrap();
    t.verdict("otap-limit");
}

#[test]
fn later_batches_carry_only_delta_dictionaries_and_no_schema() {
    let records = records();
    let mut encoder = TraceEncoder::new(EncoderConfig::default());
    let mut decoder = OtapDecoder::default();
    // Batch 0: names {request}; batch 1: request again (no dictionary
    // message at all); batch 2: adds storage_append and background.
    let first = encoder.encode_spans(&[records[2].into()]).unwrap();
    let same = encoder.encode_spans(&[records[2].into()]).unwrap();
    let grown = encoder
        .encode_spans(&[records[0].into(), records[1].into(), records[2].into()])
        .unwrap();
    let mut t = Trace::default();
    for batch in [&first, &same, &grown] {
        t.bytes(batch.arrow_payloads[0].schema_id.as_bytes());
        messages(&mut t, &batch.arrow_payloads[0].record);
    }
    for batch in [&first, &same] {
        messages(&mut t, &batch.arrow_payloads[1].record);
    }
    for batch in [first, same, grown.clone()] {
        decoder.decode(&roundtrip(&batch)).unwrap();
    }
    let decoded = decoder
        .decode(&encoder.encode_spans(&[records[0].into()]).unwrap())
        .unwrap();
    t.bytes(decoded.spans[0].name.as_bytes());
    // A fresh decoder cannot resolve a delta-only payload: typed error.
    let mut late = OtapDecoder::default();
    t.words(&[late.decode(&grown).is_err() as u64]);
    t.verdict("otap-deltas");
}

#[test]
fn dictionary_growth_past_the_limit_resets_the_stream() {
    let key = || PiiPolicy::Fingerprint(FingerprintKey::new([7; 32]));
    let mut encoder = TraceEncoder::new(EncoderConfig {
        max_dictionary_entries: 3,
        ..EncoderConfig::default()
    });
    let mut decoder = OtapDecoder::default();
    let base = records()[1];
    let span = |email: &str| {
        let mut s = OtapSpan::from(base);
        s.attributes
            .insert_pii("user.email", Pii::new(email.to_owned()), &key())
            .unwrap();
        s
    };
    // byte_count is an int, so `str` holds only fingerprints: 3 fit.
    let mut t = Trace::default();
    for email in ["a@x", "b@x", "c@x", "d@x", "a@x"] {
        let batch = encoder.encode_spans(&[span(email)]).unwrap();
        let attrs = &batch.arrow_payloads[1];
        t.bytes(attrs.schema_id.as_bytes());
        let decoded = decoder.decode(&roundtrip(&batch)).unwrap();
        let DecodedValue::Str(fp) = &decoded.spans[0].attributes[0].1 else {
            panic!("fingerprint is a string")
        };
        t.bytes(fp.as_bytes());
        t.bytes(email.as_bytes());
    }
    t.words(&[encoder.resets(), decoder.stream_count() as u64]);
    // A single batch needing more than the limit is a typed error found
    // while planning, before any stream is touched: the streams carry on.
    let too_many: Vec<OtapSpan> = ["p", "q", "r", "s"].iter().map(|e| span(e)).collect();
    record(&mut t, encoder.encode_spans(&too_many).unwrap_err());
    t.words(&[encoder.resets()]);
    let next = encoder.encode_spans(&[span("a@x")]).unwrap();
    t.bytes(next.arrow_payloads[0].schema_id.as_bytes());
    messages(&mut t, &next.arrow_payloads[0].record);
    decoder.decode(&next).unwrap();
    // The splitting entry point cuts the same input into batches that fit.
    let split = encoder.encode_spans_split(&too_many).unwrap();
    t.words(&[split.len() as u64]);
    let mut fingerprints = 0;
    for batch in &split {
        fingerprints += decoder.decode(batch).unwrap().spans.len();
    }
    t.words(&[fingerprints as u64]);
    t.verdict("otap-growth");
}

#[test]
fn values_outside_the_signed_otlp_domain_are_rejected() {
    let mut r = records()[3];
    r.attribute = PrimaryAttribute::ItemCount(u64::MAX);
    let mut encoder = TraceEncoder::new(EncoderConfig::default());
    let mut t = Trace::default();
    record(&mut t, encoder.encode_spans(&[r.into()]).unwrap_err());
    r.attribute = PrimaryAttribute::None;
    r.start_unix_ns = u64::MAX;
    record(&mut t, encoder.encode_spans(&[r.into()]).unwrap_err());
    let mut small = TraceEncoder::new(EncoderConfig {
        max_rows: 1,
        ..EncoderConfig::default()
    });
    let two = [records()[0].into(), records()[1].into()];
    record(&mut t, small.encode_spans(&two).unwrap_err());
    t.verdict("otap-range");
}

// ---------------------------------------------------------------- redaction

const EMAIL: &str = "alice.sensitive@example.com";
const TOKEN: &str = "Bearer sk_live_51HxQ_secret_token";

fn pii_span(email: &str, token: &str, policy: &PiiPolicy) -> OtapSpan {
    let mut span = OtapSpan::from(records()[0]);
    span.attributes
        .insert("route", "/login")
        .unwrap()
        .insert_pii("user.email", Pii::new(email.to_owned()), policy)
        .unwrap()
        .insert_pii("auth", Secret::new(token.as_bytes().to_vec()), policy)
        .unwrap();
    span
}

#[test]
fn pii_bytes_never_reach_an_exported_batch() {
    let mut t = Trace::default();
    t.bytes(EMAIL.as_bytes());
    t.bytes(TOKEN.as_bytes());
    for policy in [
        PiiPolicy::Redact,
        PiiPolicy::Fingerprint(FingerprintKey::new([42; 32])),
    ] {
        let mut encoder = TraceEncoder::new(EncoderConfig::default());
        let mut wire = Vec::new();
        for _ in 0..3 {
            let batch = encoder
                .encode_spans(&[pii_span(EMAIL, TOKEN, &policy)])
                .unwrap();
            wire.extend(batch.encode_to_vec());
        }
        t.bytes(&wire);
        record(&mut t, pii_span(EMAIL, TOKEN, &policy).attributes);
    }
    t.verdict("otap-hidden");
}

#[test]
fn redacted_export_is_byte_identical_for_different_pii() {
    let run = |email: &str, token: &str| -> Vec<u8> {
        let mut encoder = TraceEncoder::new(EncoderConfig::default());
        let mut out = Vec::new();
        for _ in 0..2 {
            out.extend(
                encoder
                    .encode_spans(&[pii_span(email, token, &PiiPolicy::Redact)])
                    .unwrap()
                    .encode_to_vec(),
            );
        }
        out
    };
    let mut t = Trace::default();
    t.bytes(&run(EMAIL, TOKEN));
    t.bytes(&run("bob@example.org", "x"));
    let decoded = OtapDecoder::default()
        .decode(
            &TraceEncoder::new(EncoderConfig::default())
                .encode_spans(&[pii_span(EMAIL, TOKEN, &PiiPolicy::Redact)])
                .unwrap(),
        )
        .unwrap();
    let attrs = &decoded.spans[0].attributes;
    record(&mut t, &attrs[1]);
    record(&mut t, &attrs[2]);
    t.verdict("otap-redact");
}

#[test]
fn fingerprints_are_keyed_and_stable() {
    let fp = |key: u8, email: &str| {
        let policy = PiiPolicy::Fingerprint(FingerprintKey::new([key; 32]));
        let mut attrs = SpanAttributes::new();
        attrs
            .insert_pii("user.email", Pii::new(email.to_owned()), &policy)
            .unwrap();
        let value = attrs.iter().next().unwrap().1;
        value.export_str().unwrap()
    };
    let mut t = Trace::default();
    for value in [
        fp(1, EMAIL),
        fp(1, EMAIL),
        fp(2, EMAIL),
        fp(1, "bob@example.org"),
    ] {
        t.bytes(value.as_bytes());
    }
    t.verdict("otap-fingerprints");
}

#[test]
fn attribute_keys_are_validated_before_storage() {
    let mut attrs = SpanAttributes::new();
    let mut t = Trace::default();
    record(&mut t, attrs.insert("", 1_i64).unwrap_err());
    record(
        &mut t,
        attrs.insert("vesper.item_count", 1_i64).unwrap_err(),
    );
    attrs.insert("k", 1_i64).unwrap();
    record(
        &mut t,
        attrs
            .insert_pii("k", Pii::new(EMAIL), &PiiPolicy::Redact)
            .unwrap_err(),
    );
    let long: &'static str = Box::leak("x".repeat(MAX_KEY_BYTES + 1).into_boxed_str());
    record(&mut t, attrs.insert(long, 1_i64).unwrap_err());
    const KEYS: [&str; MAX_ATTRIBUTES_PER_SPAN] = {
        let mut k = [""; MAX_ATTRIBUTES_PER_SPAN];
        let names = [
            "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7", "a8", "a9", "b0", "b1", "b2", "b3",
            "b4", "b5", "b6", "b7", "b8", "b9", "c0", "c1", "c2", "c3", "c4", "c5", "c6", "c7",
            "c8", "c9", "d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7", "d8", "d9", "e0", "e1",
            "e2", "e3", "e4", "e5", "e6", "e7", "e8", "e9", "f0", "f1", "f2", "f3", "f4", "f5",
            "f6", "f7", "f8", "f9", "g0", "g1", "g2", "g3",
        ];
        let mut i = 0;
        while i < MAX_ATTRIBUTES_PER_SPAN {
            k[i] = names[i];
            i += 1;
        }
        k
    };
    for key in &KEYS[..MAX_ATTRIBUTES_PER_SPAN - 1] {
        attrs.insert(key, true).unwrap();
    }
    t.words(&[attrs.len() as u64, MAX_ATTRIBUTES_PER_SPAN as u64]);
    record(&mut t, attrs.insert("one_more", true).unwrap_err());
    t.verdict("otap-keys");
}

// ---------------------------------------------------------------- metrics

#[test]
fn histograms_round_trip_with_explicit_bounds() {
    let mut latency = FastLogHistogram::default();
    for v in [0, 3, 15, 16, 1_000, 1_000, 123_456_789] {
        latency.record_with_exemplar(v, nz(1)).unwrap();
    }
    let empty = FastLogHistogram::default();
    let mut encoder = MetricsEncoder::new(EncoderConfig::default());
    let points = [
        HistogramPoint {
            name: "vesper.append.latency",
            unit: "ns",
            start_unix_ns: 10,
            time_unix_ns: 20,
            histogram: &latency,
            attributes: Attributes::new(),
            exemplars: Vec::new(),
        },
        HistogramPoint {
            name: "vesper.idle",
            unit: "",
            start_unix_ns: 10,
            time_unix_ns: 20,
            histogram: &empty,
            attributes: Attributes::new(),
            exemplars: Vec::new(),
        },
    ];
    let mut decoder = OtapDecoder::default();
    let mut t = Trace::default();
    for _ in 0..2 {
        let batch = roundtrip(&encoder.encode_histograms(&points).unwrap());
        t.words(&[batch.batch_id as u64, batch.arrow_payloads.len() as u64]);
        for p in &batch.arrow_payloads {
            t.words(&[p.r#type as u64]);
        }
        let decoded = decoder.decode(&batch).unwrap();
        let h = &decoded.histograms[0];
        t.bytes(h.name.as_bytes());
        t.bytes(h.unit.as_deref().unwrap().as_bytes());
        t.words(&[
            h.start_unix_ns.unwrap(),
            h.time_unix_ns,
            h.count.unwrap(),
            FastLogHistogram::bucket_index(123_456_789) as u64,
            h.bucket_counts.len() as u64,
        ]);
        for (i, &count) in h.bucket_counts.iter().enumerate() {
            t.words(&[count, latency.count(i).unwrap()]);
        }
        t.words(&[h.explicit_bounds.len() as u64]);
        for (i, bound) in h.explicit_bounds.iter().enumerate() {
            t.words(&[
                bound.to_bits(),
                (FastLogHistogram::bin_range(i).unwrap().upper as f64).to_bits(),
            ]);
        }
        let idle = &decoded.histograms[1];
        t.words(&[
            idle.unit.is_some() as u64,
            idle.count.unwrap(),
            idle.bucket_counts.len() as u64,
            idle.bucket_counts[0],
            idle.explicit_bounds.len() as u64,
        ]);
    }
    t.verdict("otap-histograms");
}

// ---------------------------------------------------------------- transport

#[test]
fn framed_tcp_export_commits_the_ring_only_after_ack() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let server = std::thread::spawn(move || {
        let (stream, _) = listener.accept().unwrap();
        let mut receiver = OtapReceiver::default();
        let mut seen = Vec::new();
        let summary = receiver.serve(stream, |b| seen.push(b)).unwrap();
        (summary, seen)
    });
    let stream = TcpStream::connect(addr).unwrap();
    let mut exporter = TraceExporter::new(
        TraceEncoder::new(EncoderConfig::default()),
        FramedTransport::new(stream),
    );
    let pool = SpanPool::<2>::new(9, nz(1), 1).unwrap();
    let mut ring = TelemetryRing::<4>::default();
    for i in 0..3 {
        pool.start_span(None, SpanSchema::Request, i, i)
            .unwrap()
            .finish_ok(&mut ring, i + 5, PrimaryAttribute::ItemCount(i))
            .unwrap();
    }
    let expected: Vec<SpanRecord> = ring.records().collect();
    let mut t = Trace::default();
    t.words(&[
        exporter.export_ring(&mut ring, 2).unwrap() as u64,
        ring.len() as u64,
        exporter.export_ring(&mut ring, 8).unwrap() as u64,
        ring.is_empty() as u64,
    ]);
    // A batch the receiver cannot decode: forged delta-only payload of a
    // stream it never saw. The exporter reports the rejection and resets.
    let mut forged = TraceEncoder::new(EncoderConfig::default());
    forged.encode_spans(&[expected[0].into()]).unwrap();
    let mut bad = forged.encode_spans(&[expected[0].into()]).unwrap();
    bad.arrow_payloads[0].schema_id = "spans:999".into();
    bad.batch_id = 2;
    let status = exporter.transport_mut().exchange(&bad).unwrap();
    t.words(&[status.is_ok() as u64, status.batch_id as u64]);
    drop(exporter);
    let (summary, seen) = server.join().unwrap();
    t.words(&[summary.accepted, summary.rejected]);
    let spans: Vec<DecodedSpan> = seen.into_iter().flat_map(|b| b.spans).collect();
    t.words(&[spans.len() as u64]);
    for (d, r) in spans.iter().zip(&expected) {
        observe_span(&mut t, d, r);
    }
    t.verdict("otap-framed");
}

struct FailingTransport {
    fail: bool,
    inner: LoopbackTransport<fn(DecodedBatch)>,
}
impl BatchTransport for FailingTransport {
    fn exchange(&mut self, batch: &BatchArrowRecords) -> Result<BatchStatus, TransportError> {
        if self.fail {
            return Err(TransportError::UnexpectedEof);
        }
        self.inner.exchange(batch)
    }
}

#[test]
fn transport_failure_keeps_records_and_restarts_streams() {
    let mut exporter = TraceExporter::new(
        TraceEncoder::new(EncoderConfig::default()),
        FailingTransport {
            fail: false,
            inner: LoopbackTransport {
                decoder: OtapDecoder::default(),
                sink: |_| {},
            },
        },
    );
    let pool = SpanPool::<1>::new(5, nz(1), 0).unwrap();
    let mut ring = TelemetryRing::<2>::default();
    let push = |ring: &mut TelemetryRing<2>, schema| {
        pool.start_span(None, schema, 1, 1)
            .unwrap()
            .finish_ok(ring, 2, PrimaryAttribute::None)
            .unwrap();
    };
    push(&mut ring, SpanSchema::Request);
    exporter.export_ring(&mut ring, 1).unwrap();
    push(&mut ring, SpanSchema::Background);
    let before: Vec<SpanRecord> = ring.records().collect();
    exporter.transport_mut().fail = true;
    let mut t = Trace::default();
    record(&mut t, exporter.export_ring(&mut ring, 1).unwrap_err());
    record(&mut t, ring.records().collect::<Vec<_>>());
    record(&mut t, before);
    // The lost batch carried a delta the receiver never applied; the retry
    // must start a fresh stream that the receiver can decode on its own.
    exporter.transport_mut().fail = false;
    t.words(&[
        exporter.export_ring(&mut ring, 1).unwrap() as u64,
        ring.is_empty() as u64,
        exporter.encoder().resets(),
    ]);
    t.verdict("otap-retry");
}

#[test]
fn framing_rejects_oversized_compressed_and_truncated_frames() {
    let mut big = vec![0u8];
    big.extend_from_slice(&(DEFAULT_MAX_FRAME as u32 + 1).to_be_bytes());
    let mut t = Trace::default();
    record(
        &mut t,
        read_frame(&mut big.as_slice(), DEFAULT_MAX_FRAME).unwrap_err(),
    );
    for mut data in [
        &[1u8, 0, 0, 0, 0][..],
        &[7, 0, 0, 0, 0],
        &[0, 0, 0],
        &[0, 0, 0, 0, 4, 1, 2],
    ] {
        record(&mut t, read_frame(&mut data, 16).unwrap_err());
    }
    t.words(&[read_frame(&mut [].as_slice(), 16).unwrap().is_some() as u64]);
    let mut out = Vec::new();
    write_frame(&mut out, &BatchStatus::ok(7)).unwrap();
    let body = read_frame(&mut out.as_slice(), 16).unwrap().unwrap();
    record(&mut t, BatchStatus::decode(body.as_slice()).unwrap());
    record(&mut t, BatchStatus::ok(7));
    t.verdict("otap-framing");
}

// ---------------------------------------------------------------- untrusted input

fn sample_batches() -> Vec<BatchArrowRecords> {
    let mut encoder = TraceEncoder::new(EncoderConfig::default());
    let records = records();
    let mut spans: Vec<OtapSpan> = records.iter().copied().map(OtapSpan::from).collect();
    spans[1].attributes.insert("k", "v").unwrap();
    vec![
        encoder.encode_spans(&spans[..2]).unwrap(),
        encoder.encode_spans(&spans).unwrap(),
    ]
}

#[test]
fn malformed_batches_are_typed_errors() {
    let good = sample_batches();
    let mut d = OtapDecoder::default();
    let mut b = good[0].clone();
    b.headers = vec![1];
    let mut t = Trace::default();
    record(&mut t, d.decode(&b).unwrap_err());
    let mut b = good[0].clone();
    b.arrow_payloads[0].r#type = 99;
    record(&mut t, d.decode(&b).unwrap_err());
    let mut b = good[0].clone();
    b.arrow_payloads[0].r#type = ArrowPayloadType::SummaryDataPoints as i32;
    record(&mut t, d.decode(&b).unwrap_err());
    let mut b = good[0].clone();
    b.arrow_payloads.push(b.arrow_payloads[0].clone());
    record(&mut t, d.decode(&b).unwrap_err());
    let mut b = good[0].clone();
    b.arrow_payloads[0].schema_id.clear();
    record(&mut t, d.decode(&b).unwrap_err());
    let mut b = good[0].clone();
    b.arrow_payloads.remove(0);
    record(&mut t, d.decode(&b).unwrap_err());
    let mut b = good[0].clone();
    let len = b.arrow_payloads[0].record.len();
    b.arrow_payloads[0].record.truncate(len - 3);
    t.words(&[d.decode(&b).is_err() as u64]);
    let mut tight = OtapDecoder::new(DecodeLimits {
        max_payload_bytes: 64,
        ..DecodeLimits::default()
    });
    record(&mut t, tight.decode(&good[0]).unwrap_err());
    let mut few = OtapDecoder::new(DecodeLimits {
        max_rows: 1,
        ..DecodeLimits::default()
    });
    record(&mut t, few.decode(&good[0]).unwrap_err());
    // A schema id reused for another payload type.
    let mut d = OtapDecoder::default();
    d.decode(&good[0]).unwrap();
    let mut b = good[1].clone();
    b.arrow_payloads[1].schema_id = b.arrow_payloads[0].schema_id.clone();
    record(&mut t, d.decode(&b).unwrap_err());
    t.words(&[d.stream_count() as u64]);
    t.verdict("otap-malformed");
}

/// Raise with `BEACON_FUZZ_CASES` for a longer local run.
fn fuzz_cases() -> usize {
    std::env::var("BEACON_FUZZ_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(3000)
}

#[test]
fn corrupted_payload_bytes_never_panic() {
    let cases = fuzz_cases();
    let good = sample_batches();
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut rejected = 0u64;
    let mut panics = 0u64;
    for _ in 0..cases {
        let mut batches = good.clone();
        let which = (next() % 2) as usize;
        let payload = (next() % batches[which].arrow_payloads.len() as u64) as usize;
        let record = &mut batches[which].arrow_payloads[payload].record;
        match next() % 4 {
            0 => {
                let i = (next() % record.len() as u64) as usize;
                record[i] ^= 1 << (next() % 8);
            }
            3 => {
                for _ in 0..1 + next() % 8 {
                    let i = (next() % record.len() as u64) as usize;
                    record[i] = next() as u8;
                }
            }
            1 => {
                let i = (next() % record.len() as u64) as usize;
                record[i] = next() as u8;
            }
            _ => {
                let keep = (next() % record.len() as u64) as usize;
                record.truncate(keep);
            }
        }
        let mut decoder = OtapDecoder::default();
        for batch in &batches {
            match decoder.decode(batch) {
                Ok(_) => {}
                Err(DecodeError::DecoderPanic) => {
                    panics += 1;
                    break;
                }
                Err(_) => {
                    rejected += 1;
                    break;
                }
            }
        }
    }
    let mut t = Trace::default();
    t.words(&[cases as u64, rejected, panics]);
    t.verdict("otap-corrupt");
}

#[test]
fn protobuf_garbage_is_a_typed_error() {
    let mut t = Trace::default();
    for bytes in [
        &[0xff_u8, 0xff, 0xff][..],
        &[0x0a, 0x05, 0x01],
        &[0x12, 0x80],
    ] {
        t.words(&[BatchArrowRecords::decode(bytes).is_err() as u64]);
    }
    t.verdict("otap-protobuf");
}

// ---------------------------------------------------------------- independent readers

/// The concatenated `SPANS` payloads of one stream are a standard Arrow IPC
/// stream. arrow2 0.18, an independent implementation, reads a stream's first
/// payload (schema, full dictionaries, batch). It does not implement delta
/// dictionaries and says so with a typed error on the second payload.
#[test]
fn arrow2_reads_the_first_payload_and_rejects_deltas_it_lacks() {
    use arrow2::io::ipc::read::{read_stream_metadata, StreamReader, StreamState};
    let records = records();
    let mut encoder = TraceEncoder::new(EncoderConfig::default());
    let first = encoder
        .encode_spans(&[records[2].into(), records[3].into()])
        .unwrap();
    let second = encoder
        .encode_spans(&[records[0].into(), records[1].into()])
        .unwrap();
    let eos = [0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0];
    let read = |bytes: Vec<u8>| {
        let mut input = std::io::Cursor::new(bytes);
        let metadata = read_stream_metadata(&mut input).unwrap();
        let fields: Vec<String> = metadata
            .schema
            .fields
            .iter()
            .map(|f| f.name.clone())
            .collect();
        let mut names = Vec::new();
        for state in StreamReader::new(input, metadata, None) {
            let StreamState::Some(chunk) = state? else {
                panic!("waiting on a complete stream")
            };
            let dict = chunk.arrays()[11]
                .as_any()
                .downcast_ref::<arrow2::array::DictionaryArray<u8>>()
                .unwrap();
            let values = dict
                .values()
                .as_any()
                .downcast_ref::<arrow2::array::Utf8Array<i32>>()
                .unwrap();
            for key in dict.keys().values_iter() {
                names.push(values.value(*key as usize).to_owned());
            }
        }
        Ok::<_, arrow2::error::Error>((fields, names))
    };
    let mut stream = first.arrow_payloads[0].record.clone();
    stream.extend(eos);
    let (fields, names) = read(stream.clone()).unwrap();
    let mut t = Trace::default();
    t.words(&[fields.len() as u64]);
    for field in fields {
        t.bytes(field.as_bytes());
    }
    t.words(&[names.len() as u64]);
    for name in names {
        t.bytes(name.as_bytes());
    }
    stream.truncate(stream.len() - 8);
    stream.extend(&second.arrow_payloads[0].record);
    stream.extend(eos);
    record(&mut t, read(stream).unwrap_err());
    t.verdict("otap-arrow2");
}

// ---------------------------------------------------------------- reference schema

/// Upstream column tables transcribed from open-telemetry/otel-arrow `main`
/// on 2026-11-13 and extended on 2026-11-14: `go/pkg/otel/traces/arrow/`
/// `traces.go` (`TracesSchema`), `status.go` (`StatusDT`), `event.go`
/// (`EventSchema`), `link.go` (`LinkSchema`); `go/pkg/otel/common/arrow/`
/// `resource.go` (`ResourceDT`), `scope.go` (`ScopeDT`), `attributes_16.go`
/// (`AttrsSchema16`), `attributes_32.go` (`AttrsSchema32`);
/// `go/pkg/otel/metrics/arrow/metrics.go` (`MetricsSchema`),
/// `histogram_dp.go` (`HistogramDataPointSchema`) and
/// `go/pkg/otel/logs/arrow/logs.go` (`LogsSchema`).
/// `(name, type, required)`; `string` admits plain or dictionary-encoded
/// utf8, since upstream picks the encoding adaptively.
type Columns = &'static [(&'static str, &'static str, bool)];
const RESOURCE: &str = "struct{id:u16,schema_url:string,dropped_attributes_count:u32}";
const SCOPE: &str = "struct{id:u16,name:string,version:string,dropped_attributes_count:u32}";
const ATTRS16: Columns = &[
    ("parent_id", "u16", true),
    ("key", "string", true),
    ("type", "u8", true),
    ("str", "string", false),
    ("int", "i64", false),
    ("double", "f64", false),
    ("bool", "bool", false),
    ("bytes", "binary", false),
    ("ser", "binary", false),
];
const ATTRS32: Columns = &[
    ("parent_id", "u32", true),
    ("key", "string", true),
    ("type", "u8", true),
    ("str", "string", false),
    ("int", "i64", false),
    ("double", "f64", false),
    ("bool", "bool", false),
    ("bytes", "binary", false),
    ("ser", "binary", false),
];
const REFERENCE: [(&str, Columns); 8] = [
    (
        "SPANS",
        &[
            ("id", "u16", false),
            ("resource", RESOURCE, false),
            ("scope", SCOPE, false),
            ("schema_url", "string", false),
            ("start_time_unix_nano", "timestamp_ns", true),
            ("duration_time_unix_nano", "duration_ns", true),
            ("trace_id", "fsb16", true),
            ("span_id", "fsb8", true),
            ("trace_state", "string", false),
            ("parent_span_id", "fsb8", false),
            ("flags", "u32", false),
            ("name", "string", true),
            ("kind", "i32", false),
            ("dropped_attributes_count", "u32", false),
            ("dropped_events_count", "u32", false),
            ("dropped_links_count", "u32", false),
            ("status", "struct{code:i32,status_message:string}", false),
        ],
    ),
    ("ATTRS16", ATTRS16),
    ("ATTRS32", ATTRS32),
    (
        "SPAN_EVENTS",
        &[
            ("id", "u32", false),
            ("parent_id", "u16", true),
            ("time_unix_nano", "timestamp_ns", false),
            ("name", "string", true),
            ("dropped_attributes_count", "u32", false),
        ],
    ),
    (
        "SPAN_LINKS",
        &[
            ("id", "u32", false),
            ("parent_id", "u16", true),
            ("trace_id", "fsb16", true),
            ("span_id", "fsb8", true),
            ("trace_state", "string", false),
            ("dropped_attributes_count", "u32", false),
            ("flags", "u32", false),
        ],
    ),
    (
        "UNIVARIATE_METRICS",
        &[
            ("id", "u16", true),
            ("resource", RESOURCE, false),
            ("scope", SCOPE, false),
            ("schema_url", "string", false),
            ("metric_type", "u8", true),
            ("name", "string", true),
            ("description", "string", false),
            ("unit", "string", false),
            ("aggregation_temporality", "i32", false),
            ("is_monotonic", "bool", false),
        ],
    ),
    (
        "HISTOGRAM_DATA_POINTS",
        &[
            ("id", "u32", false),
            ("parent_id", "u16", true),
            ("start_time_unix_nano", "timestamp_ns", false),
            ("time_unix_nano", "timestamp_ns", true),
            ("count", "u64", false),
            ("sum", "f64", false),
            ("bucket_counts", "list<u64>", false),
            ("explicit_bounds", "list<f64>", false),
            ("flags", "u32", false),
            ("min", "f64", false),
            ("max", "f64", false),
        ],
    ),
    (
        "LOGS",
        &[
            ("id", "u16", false),
            ("resource", RESOURCE, false),
            ("scope", SCOPE, false),
            ("schema_url", "string", false),
            ("time_unix_nano", "timestamp_ns", false),
            ("observed_time_unix_nano", "timestamp_ns", false),
            ("trace_id", "fsb16", false),
            ("span_id", "fsb8", false),
            ("severity_number", "i32", false),
            ("severity_text", "string", false),
            (
                "body",
                "struct{type:u8,str:string,int:i64,double:f64,bool:bool,bytes:binary,ser:binary}",
                false,
            ),
            ("dropped_attributes_count", "u32", false),
            ("flags", "u32", false),
            ("event_name", "string", false),
        ],
    ),
];

fn token(t: &arrow_schema::DataType) -> String {
    use arrow_schema::{DataType as D, TimeUnit};
    match t {
        D::UInt8 => "u8".into(),
        D::UInt16 => "u16".into(),
        D::UInt32 => "u32".into(),
        D::UInt64 => "u64".into(),
        D::Int32 => "i32".into(),
        D::Int64 => "i64".into(),
        D::Float64 => "f64".into(),
        D::Boolean => "bool".into(),
        D::Utf8 => "string".into(),
        D::Dictionary(_, v) if **v == D::Utf8 => "string".into(),
        D::Binary => "binary".into(),
        D::FixedSizeBinary(n) => format!("fsb{n}"),
        D::Timestamp(TimeUnit::Nanosecond, None) => "timestamp_ns".into(),
        D::Duration(TimeUnit::Nanosecond) => "duration_ns".into(),
        D::List(f) => format!("list<{}>", token(f.data_type())),
        D::Struct(fields) => format!(
            "struct{{{}}}",
            fields
                .iter()
                .map(|f| format!("{}:{}", f.name(), token(f.data_type())))
                .collect::<Vec<_>>()
                .join(",")
        ),
        other => format!("{other:?}"),
    }
}

#[test]
fn emitted_schemas_are_subsets_of_the_upstream_otap_schemas() {
    let ours = [
        schema::spans_schema(),
        schema::attrs16_schema(),
        schema::attrs32_schema(),
        schema::span_events_schema(),
        schema::span_links_schema(),
        schema::metrics_schema(),
        schema::histogram_points_schema(),
        schema::logs_schema(),
    ];
    let mut t = Trace::default();
    for ((_, reference), ours) in REFERENCE.iter().zip(ours) {
        t.words(&[reference.len() as u64]);
        for (name, ty, required) in reference.iter() {
            t.bytes(name.as_bytes());
            t.bytes(ty.as_bytes());
            t.words(&[*required as u64]);
        }
        t.words(&[ours.fields().len() as u64]);
        for field in ours.fields() {
            t.bytes(field.name().as_bytes());
            t.bytes(token(field.data_type()).as_bytes());
            t.words(&[field.is_nullable() as u64]);
        }
    }
    t.verdict("otap-schemas");
}

// ---------------------------------------------------------------- review fixes

#[test]
fn receiver_scopes_schema_ids_to_one_connection() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let server = std::thread::spawn(move || {
        let mut receiver = OtapReceiver::default();
        let mut summaries = Vec::new();
        for _ in 0..2 {
            let (stream, _) = listener.accept().unwrap();
            summaries.push(receiver.serve(stream, |_| {}).unwrap());
        }
        summaries
    });
    let record = records()[0];
    for _ in 0..2 {
        // A fresh encoder per connection reuses `spans:0`.
        let mut exporter = TraceExporter::new(
            TraceEncoder::new(EncoderConfig::default()),
            FramedTransport::new(TcpStream::connect(addr).unwrap()),
        );
        exporter.export_spans(&[record.into()]).unwrap();
    }
    let summaries = server.join().unwrap();
    let mut t = Trace::default();
    t.words(&[summaries.len() as u64]);
    for s in summaries {
        t.words(&[s.accepted, s.rejected]);
    }
    t.verdict("otap-scopes");
}

#[test]
fn attribute_rows_are_bounded_at_the_encoder() {
    const KEYS: [&str; 17] = [
        "k0", "k1", "k2", "k3", "k4", "k5", "k6", "k7", "k8", "k9", "k10", "k11", "k12", "k13",
        "k14", "k15", "k16",
    ];
    let mut span = OtapSpan::from(SpanRecord {
        attribute: PrimaryAttribute::None,
        ..records()[1]
    });
    for (i, key) in KEYS.iter().enumerate() {
        span.attributes.insert(key, i as i64).unwrap();
    }
    let spans = vec![span; 4096]; // 69,632 attribute rows
    let mut encoder = TraceEncoder::new(EncoderConfig::default());
    let mut t = Trace::default();
    record(&mut t, encoder.encode_spans(&spans).unwrap_err());
    // At the bound, the default decoder accepts what the encoder produced.
    let fits = &spans[..MAX_BATCH_ROWS / KEYS.len()];
    let batch = encoder.encode_spans(fits).unwrap();
    let decoded = OtapDecoder::default().decode(&batch).unwrap();
    t.words(&[decoded.spans.len() as u64, fits.len() as u64]);
    t.verdict("otap-attributes");
}

#[test]
fn dictionary_expansion_is_charged_against_a_decoded_string_budget() {
    // Many rows referencing one dictionary value: the encoded batch is
    // small, the decoded strings are not.
    let mut spans = Vec::new();
    for _ in 0..1000 {
        let mut s = OtapSpan::from(SpanRecord {
            attribute: PrimaryAttribute::None,
            ..records()[1]
        });
        s.attributes
            .insert("route", "/a/very/long/route/name")
            .unwrap();
        spans.push(s);
    }
    let batch = TraceEncoder::new(EncoderConfig::default())
        .encode_spans(&spans)
        .unwrap();
    let mut tight = OtapDecoder::new(DecodeLimits {
        max_decoded_string_bytes: 20_000,
        ..DecodeLimits::default()
    });
    let mut t = Trace::default();
    record(&mut t, tight.decode(&batch).unwrap_err());
    let mut roomy = OtapDecoder::new(DecodeLimits {
        max_decoded_string_bytes: 100_000,
        ..DecodeLimits::default()
    });
    t.words(&[roomy.decode(&batch).unwrap().spans.len() as u64]);
    t.verdict("otap-expansion");
}
