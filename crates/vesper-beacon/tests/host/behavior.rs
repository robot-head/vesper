pub mod observe;
use core::num::NonZeroU64;
use observe::Trace;
use vesper_beacon::*;

const HEADER: &[u8; 55] = b"00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01";
fn nz(n: u64) -> NonZeroU64 {
    NonZeroU64::new(n).unwrap()
}
fn pool<const N: usize>() -> SpanPool<N> {
    SpanPool::new(99, nz(1), 1).unwrap()
}

fn context(t: &mut Trace, c: W3cSpanContext) {
    crate::observe::wide(t, c.trace_id());
    t.words(&[c.span_id(), c.trace_flags().into()]);
}

fn ids(t: &mut Trace, values: &[u64]) {
    t.words(&[values.len() as u64]);
    t.words(values);
}

fn debug(t: &mut Trace, value: impl std::fmt::Debug) {
    t.bytes(format!("{value:?}").as_bytes());
}

fn rejection(t: &mut Trace, result: Result<W3cSpanContext, TraceError>) {
    match result.unwrap_err() {
        TraceError::InvalidLength { actual } => {
            t.bytes(b"InvalidLength");
            t.words(&[actual as u64]);
        }
        TraceError::MissingHyphen { offset } => {
            t.bytes(b"MissingHyphen");
            t.words(&[offset as u64]);
        }
        TraceError::InvalidHex { offset } => {
            t.bytes(b"InvalidHex");
            t.words(&[offset as u64]);
        }
        TraceError::UnsupportedVersion { version } => {
            t.bytes(b"UnsupportedVersion");
            t.words(&[version.into()]);
        }
        error => debug(t, error),
    }
}

#[test]
fn actual_header_bytes_and_all_opaque_flags_roundtrip() {
    let mut t = Trace::default();
    let p = parse_traceparent_55(HEADER).unwrap();
    context(&mut t, p);
    t.words(&[p.sampled() as u64]);
    t.bytes(&p.to_traceparent());
    for flags in 0..=255 {
        let ctx = W3cSpanContext::new(u128::MAX, u64::MAX, flags).unwrap();
        context(&mut t, ctx);
        context(&mut t, parse_traceparent_55(&ctx.to_traceparent()).unwrap());
        t.words(&[ctx.sampled() as u64]);
    }
    let unknown = W3cSpanContext::new(1, 1, 0xfe).unwrap();
    t.words(&[
        unknown.sampled() as u64,
        parse_traceparent_55(&unknown.to_traceparent())
            .unwrap()
            .trace_flags()
            .into(),
    ]);
    t.verdict("header");
}

#[test]
fn lengths_separators_lowercase_version_and_nonzero_are_strict() {
    let mut t = Trace::default();
    for len in 0..55 {
        rejection(&mut t, parse_traceparent_55(&HEADER[..len]));
    }
    rejection(&mut t, parse_traceparent_55(&[0; 56]));
    for offset in [2, 35, 52] {
        let mut h = *HEADER;
        h[offset] = b' ';
        rejection(&mut t, parse_traceparent_55(&h));
    }
    for offset in (0..55).filter(|p| ![2, 35, 52].contains(p)) {
        for bad in [b'A', b'G', b'/', 0, 0xff, b' '] {
            let mut h = *HEADER;
            h[offset] = bad;
            rejection(&mut t, parse_traceparent_55(&h));
        }
    }
    for version in [b"01", b"fe", b"ff"] {
        let mut h = *HEADER;
        h[..2].copy_from_slice(version);
        rejection(&mut t, parse_traceparent_55(&h));
    }
    let mut h = *HEADER;
    h[3..35].fill(b'0');
    rejection(&mut t, parse_traceparent_55(&h));
    h = *HEADER;
    h[36..52].fill(b'0');
    rejection(&mut t, parse_traceparent_55(&h));
    rejection(&mut t, W3cSpanContext::new(0, 1, 0));
    rejection(&mut t, W3cSpanContext::new(1, 0, 0));
    t.words(&[SpanPool::<1>::new(0, nz(1), 0).is_err() as u64]);
    t.verdict("strict");
}

#[test]
fn explicit_parent_and_error_attribution_preserve_columns() {
    let mut t = Trace::default();
    let pool = pool::<2>();
    let incoming = parse_traceparent_55(HEADER).unwrap();
    let root = pool
        .start_span(Some(incoming), SpanSchema::Request, 1000, 100)
        .unwrap();
    let root_context = root.context();
    let child = pool
        .start_span(Some(root_context), SpanSchema::StorageAppend, 1001, 101)
        .unwrap();
    context(&mut t, incoming);
    context(&mut t, root_context);
    context(&mut t, child.context());
    let batch = {
        let mut queue = TelemetryRing::<2>::default();
        let secret = Secret::new("sensitive");
        child
            .finish_err(
                &mut queue,
                120,
                ErrorCode::Storage,
                PrimaryAttribute::Redacted(secret.redact()),
            )
            .unwrap();
        root.finish_ok(&mut queue, 130, PrimaryAttribute::ByteCount(100))
            .unwrap();
        queue.drain::<2>()
    };
    t.words(&[pool.unclosed_count() as u64, batch.len() as u64]);
    for &id in batch.trace_ids() {
        crate::observe::wide(&mut t, id);
    }
    t.words(batch.parent_span_ids());
    t.bytes(batch.flags());
    t.words(batch.start_unix_ns());
    t.words(batch.duration_ns());
    debug(&mut t, batch.schemas());
    debug(&mut t, batch.statuses());
    debug(&mut t, batch.attributes());
    t.verdict("columns");
}

#[test]
fn backpressure_returns_same_owner_retry_is_exactly_once_and_cancel_is_explicit() {
    let mut t = Trace::default();
    let pool = pool::<2>();
    let mut queue = TelemetryRing::<1>::default();
    let a = pool.start_span(None, SpanSchema::Request, 0, 10).unwrap();
    let id_a = a.context().span_id();
    t.words(&[id_a]);
    a.finish_ok(&mut queue, 20, PrimaryAttribute::None).unwrap();
    let b = pool.start_span(None, SpanSchema::Request, 0, 30).unwrap();
    let id_b = b.context().span_id();
    t.words(&[id_b]);
    let failed = b
        .finish_err(&mut queue, 40, ErrorCode::Timeout, PrimaryAttribute::None)
        .unwrap_err();
    debug(&mut t, failed.error);
    t.words(&[failed.span.context().span_id()]);
    t.words(&[pool.unclosed_count() as u64]);
    ids(&mut t, queue.drain::<1>().span_ids());
    failed
        .span
        .finish_err(&mut queue, 40, ErrorCode::Timeout, PrimaryAttribute::None)
        .unwrap();
    let owned = queue.drain::<8>();
    ids(&mut t, owned.span_ids());
    debug(&mut t, owned.statuses());
    t.words(&[queue.drain::<8>().is_empty() as u64]);
    let c = pool
        .start_span(None, SpanSchema::Background, 0, 10)
        .unwrap();
    let mut full = TelemetryRing::<0>::default();
    let failed = c
        .finish_ok(&mut full, 9, PrimaryAttribute::None)
        .unwrap_err();
    debug(&mut t, failed.error);
    let failed = failed
        .span
        .finish_ok(&mut full, 10, PrimaryAttribute::None)
        .unwrap_err();
    debug(&mut t, failed.error);
    let id_c = failed.span.context().span_id();
    t.words(&[id_c]);
    let failed = failed.span.cancel(&mut full, 9).unwrap_err();
    debug(&mut t, failed.error);
    let failed = failed.span.cancel(&mut full, 10).unwrap_err();
    debug(&mut t, failed.error);
    t.words(&[failed.span.context().span_id()]);
    t.words(&[pool.unclosed_count() as u64]);
    failed.span.cancel(&mut queue, 10).unwrap();
    let cancellation = queue.drain::<2>();
    ids(&mut t, cancellation.span_ids());
    debug(&mut t, cancellation.statuses());
    t.words(&[queue.drain::<2>().is_empty() as u64]);
    t.words(&[pool.unclosed_count() as u64]);
    t.words(&[full.drain::<1>().is_empty() as u64]);
    t.verdict("retry");
}

#[test]
fn abandoned_spans_stay_observable_and_capacity_is_bounded() {
    let mut t = Trace::default();
    let pool = pool::<1>();
    {
        let abandoned = pool.start_span(None, SpanSchema::Request, 0, 0).unwrap();
        t.words(&[abandoned.context().span_id()]);
    }
    t.words(&[pool.unclosed_count() as u64]);
    debug(
        &mut t,
        pool.start_span(None, SpanSchema::Request, 0, 0)
            .unwrap_err(),
    );
    debug(
        &mut t,
        SpanPool::<0>::new(1, nz(1), 0)
            .unwrap()
            .start_span(None, SpanSchema::Request, 0, 0)
            .unwrap_err(),
    );
    t.verdict("abandoned");
}

#[test]
fn ids_never_wrap_or_repeat_and_imported_self_parent_is_skipped() {
    let mut t = Trace::default();
    let pool = SpanPool::<1>::new(1, nz(u64::MAX), 0).unwrap();
    let final_span = pool.start_span(None, SpanSchema::Request, 0, 0).unwrap();
    let mut queue = TelemetryRing::<1>::default();
    final_span.cancel(&mut queue, 0).unwrap();
    ids(&mut t, queue.drain::<1>().span_ids());
    debug(
        &mut t,
        pool.start_span(None, SpanSchema::Request, 0, 0)
            .unwrap_err(),
    );
    let pool = SpanPool::<1>::new(1, nz(5), 0).unwrap();
    let parent = W3cSpanContext::new(1, 5, 0xfe).unwrap();
    let child = pool
        .start_span(Some(parent), SpanSchema::Request, 0, 0)
        .unwrap();
    t.words(&[child.context().span_id()]);
    t.words(&[child.context().trace_flags().into()]);
    child.cancel(&mut queue, 0).unwrap();
    ids(&mut t, queue.drain::<1>().span_ids());
    pool.start_span(None, SpanSchema::Request, 0, 0)
        .unwrap()
        .cancel(&mut queue, 0)
        .unwrap();
    ids(&mut t, queue.drain::<1>().span_ids());
    let pool = SpanPool::<1>::new(1, nz(u64::MAX), 0).unwrap();
    let parent = W3cSpanContext::new(1, u64::MAX, 0).unwrap();
    debug(
        &mut t,
        pool.start_span(Some(parent), SpanSchema::Request, 0, 0)
            .unwrap_err(),
    );
    t.words(&[pool.unclosed_count() as u64]);
    t.verdict("ids");
}

#[test]
fn drain_wraparound_partial_zero_and_fifo_ownership() {
    let mut t = Trace::default();
    let pool = pool::<1>();
    let mut ring = TelemetryRing::<3>::default();
    for _ in 0..3 {
        pool.start_span(None, SpanSchema::Request, 0, 0)
            .unwrap()
            .finish_ok(&mut ring, 1, PrimaryAttribute::ItemCount(1))
            .unwrap();
    }
    t.words(&[ring.drain::<0>().is_empty() as u64]);
    t.words(&[ring.len() as u64]);
    ids(&mut t, ring.drain::<1>().span_ids());
    pool.start_span(None, SpanSchema::Request, 0, 0)
        .unwrap()
        .finish_ok(&mut ring, 1, PrimaryAttribute::None)
        .unwrap();
    let batch = ring.drain::<5>();
    ids(&mut t, batch.span_ids());
    t.words(&[ring.is_empty() as u64]);
    t.words(&[pool.unclosed_count() as u64]);
    t.verdict("drain");
}

#[test]
fn redaction_marker_does_not_depend_on_payload() {
    let mut t = Trace::default();
    let a = Secret::new("password A");
    let b = Secret::new([0xff_u8; 100]);
    t.bytes(a.redact().as_bytes());
    t.bytes(b.redact().as_bytes());
    t.bytes(a.declassify().as_bytes());
    t.verdict("redaction");
}

#[test]
fn cancellation_cannot_bypass_full_queue_or_duplicate_records() {
    let mut t = Trace::default();
    let pool = pool::<1>();
    let mut ring = TelemetryRing::<1>::default();
    pool.start_span(None, SpanSchema::Request, 0, 0)
        .unwrap()
        .finish_ok(&mut ring, 1, PrimaryAttribute::None)
        .unwrap();
    let cancelled = pool.start_span(None, SpanSchema::Request, 0, 2).unwrap();
    let original = cancelled.context();
    context(&mut t, original);
    let failed = cancelled.cancel(&mut ring, 3).unwrap_err();
    debug(&mut t, failed.error);
    context(&mut t, failed.span.context());
    t.words(&[pool.unclosed_count() as u64]);
    let existing = ring.drain::<2>();
    ids(&mut t, existing.span_ids());
    debug(&mut t, existing.statuses());
    failed.span.cancel(&mut ring, 3).unwrap();
    t.words(&[pool.unclosed_count() as u64]);
    let owned = ring.drain::<2>();
    ids(&mut t, owned.span_ids());
    debug(&mut t, owned.statuses());
    t.words(owned.duration_ns());
    t.words(&[ring.drain::<2>().is_empty() as u64]);
    t.verdict("cancel");
}

#[test]
fn prefix_consumer_failure_preserves_fifo_after_partial_inspection() {
    let mut t = Trace::default();
    let pool = pool::<1>();
    let mut ring = TelemetryRing::<3>::default();
    for _ in 0..3 {
        pool.start_span(None, SpanSchema::Request, 0, 0)
            .unwrap()
            .cancel(&mut ring, 1)
            .unwrap();
    }
    let before: Vec<_> = ring.records().collect();
    t.words(&[before.len() as u64]);
    for row in &before {
        debug(&mut t, row);
    }
    let error = ring
        .try_consume_prefix(2, |mut records| {
            t.words(&[records.len() as u64]);
            debug(&mut t, records.next().unwrap());
            Err::<(), _>("retry")
        })
        .unwrap_err();
    t.bytes(error.as_bytes());
    t.words(&[ring.records().len() as u64]);
    for row in ring.records() {
        debug(&mut t, row);
    }
    let copied = ring
        .try_consume_prefix(2, |records| Ok::<_, ()>(records.collect::<Vec<_>>()))
        .unwrap();
    t.words(&[copied.len() as u64]);
    for row in copied {
        debug(&mut t, row);
    }
    t.words(&[ring.records().len() as u64]);
    for row in ring.records() {
        debug(&mut t, row);
    }
    ring.try_consume_prefix(0, |records| {
        t.words(&[records.count() as u64]);
        Ok::<_, ()>(())
    })
    .unwrap();
    t.words(&[ring.len() as u64]);
    t.verdict("prefix");
}
