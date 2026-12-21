//! gRPC loopback: OTAP streams (traces, metrics, logs) and OTLP exports over
//! real HTTP/2 on 127.0.0.1, through the tonic client and server in
//! `vesper_beacon_arrow::grpc`. Covers acknowledgements, the client's
//! in-flight window, receiver admission control (RESOURCE_EXHAUSTED),
//! malformed batches (INVALID_ARGUMENT) and the blocking transport used by
//! the existing exporters.
#![cfg(feature = "grpc")]

pub mod observe;
use core::num::NonZeroU64;
use observe::Trace;
use prost::Message;
use std::time::Duration;
use tokio::net::TcpListener;
use tokio::sync::{mpsc, oneshot};
use vesper_beacon::*;
use vesper_beacon_arrow::grpc::*;
use vesper_beacon_arrow::otap::proto::{ArrowPayload, ArrowPayloadType, BatchArrowRecords};
use vesper_beacon_arrow::otap::*;
use vesper_beacon_arrow::otlp;

fn nz(n: u64) -> NonZeroU64 {
    NonZeroU64::new(n).unwrap()
}
fn span(span_id: u64, parent: u64) -> OtapSpan {
    let pool =
        SpanPool::<2>::new(0xfeed_0000_0000_0000_0000_0000_0000_0001, nz(span_id), 1).unwrap();
    let mut ring = TelemetryRing::<2>::default();
    pool.start_span(None, SpanSchema::Request, 1_000 + span_id, 10)
        .unwrap()
        .finish_ok(&mut ring, 25, PrimaryAttribute::ItemCount(span_id))
        .unwrap();
    let mut r = ring.records().next().unwrap();
    r.parent_span_id = parent;
    let mut s = OtapSpan::from(r);
    s.kind = SpanKind::Server;
    s.attributes.insert("http.route", "/users").unwrap();
    s.events.push(SpanEvent::new("accepted", 1_001));
    s
}
fn groups(spans: Vec<OtapSpan>) -> Vec<ResourceGroup<OtapSpan>> {
    let mut resource = Resource::default();
    resource
        .attributes
        .insert("service.name", "vesper-test")
        .unwrap();
    vec![ResourceGroup {
        resource,
        scopes: vec![ScopeGroup {
            scope: Scope {
                name: Some("vesper.grpc.test"),
                version: Some("1"),
                ..Scope::default()
            },
            items: spans,
        }],
    }]
}
fn log(text: &'static str) -> LogRecord {
    let mut l = LogRecord {
        time_unix_ns: Some(5),
        severity: Severity::WARN,
        severity_text: Some("WARN"),
        ..LogRecord::default()
    };
    l.set_body(text);
    l.attributes.insert("component", "grpc").unwrap();
    l
}

struct Server {
    endpoint: String,
    stop: Option<oneshot::Sender<()>>,
    task: tokio::task::JoinHandle<()>,
}
impl Server {
    async fn stop(mut self) {
        let _ = self.stop.take().unwrap().send(());
        self.task.await.unwrap();
    }
}
async fn otap_server(config: ServerConfig) -> (Server, mpsc::Receiver<Received>) {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let endpoint = format!("http://{}", listener.local_addr().unwrap());
    let (service, rx) = OtapService::new(config);
    let (stop, stopped) = oneshot::channel::<()>();
    let task = tokio::spawn(async move {
        serve_otap(listener, service, async {
            let _ = stopped.await;
        })
        .await
        .unwrap();
    });
    (
        Server {
            endpoint,
            stop: Some(stop),
            task,
        },
        rx,
    )
}
async fn otlp_server(config: ServerConfig) -> (Server, mpsc::Receiver<OtlpReceived>) {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let endpoint = format!("http://{}", listener.local_addr().unwrap());
    let (service, rx) = OtlpService::new(config);
    let (stop, stopped) = oneshot::channel::<()>();
    let task = tokio::spawn(async move {
        serve_otlp(listener, service, async {
            let _ = stopped.await;
        })
        .await
        .unwrap();
    });
    (
        Server {
            endpoint,
            stop: Some(stop),
            task,
        },
        rx,
    )
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn otap_traces_metrics_and_logs_round_trip_over_grpc() {
    let mut t = Trace::default();
    let (server, mut rx) = otap_server(ServerConfig::default()).await;
    let config = ClientConfig {
        max_in_flight: 2,
        ..ClientConfig::default()
    };

    // Traces: three batches on one stream, so later batches carry
    // dictionary deltas that only decode with the stream's earlier state.
    let mut traces = OtapStream::connect(&server.endpoint, OtapSignal::Traces, config)
        .await
        .unwrap();
    let mut encoder = TraceEncoder::new(EncoderConfig::default());
    let mut acks = Vec::new();
    for i in 0..3u64 {
        let batch = encoder
            .encode(&groups(vec![
                span(10 * i + 1, 0),
                span(10 * i + 2, 10 * i + 1),
            ]))
            .unwrap();
        acks.extend(traces.send(batch).await.unwrap());
        t.words(&[traces.in_flight() as u64]);
    }
    acks.extend(traces.finish().await.unwrap());
    t.words(&[acks.len() as u64]);
    acks.sort_by_key(|a| a.batch_id);
    for ack in acks {
        t.words(&[ack.batch_id as u64, ack.is_ok() as u64]);
    }
    for _ in 0..3 {
        let got = rx.recv().await.unwrap();
        t.bytes(format!("{:?}", got.signal).as_bytes());
        let b = got.batch;
        t.words(&[
            b.spans.len() as u64,
            b.spans[0].span_id,
            b.spans[1].parent_span_id.unwrap(),
            b.spans[0].kind.unwrap() as u64,
        ]);
        t.bytes(b.spans[0].events[0].name.as_bytes());
        t.words(&[b.resources.len() as u64]);
        t.bytes(b.scopes[0].name.as_deref().unwrap().as_bytes());
    }

    // Metrics.
    let mut h = FastLogHistogram::default();
    for v in [5, 50, 500] {
        h.record_with_exemplar(v, nz(1)).unwrap();
    }
    let mut point = HistogramPoint::new("rpc.duration", "ns", 1, 2, &h);
    point.attributes.insert("rpc.method", "Export").unwrap();
    let batch = MetricsEncoder::new(EncoderConfig::default())
        .encode_histograms(&[point])
        .unwrap();
    let mut metrics = OtapStream::connect(&server.endpoint, OtapSignal::Metrics, config)
        .await
        .unwrap();
    metrics.send(batch).await.unwrap();
    let acks = metrics.finish().await.unwrap();
    t.words(&[acks[0].is_ok() as u64]);
    let got = rx.recv().await.unwrap();
    t.bytes(format!("{:?}", got.signal).as_bytes());
    let hist = &got.batch.histograms[0];
    t.bytes(hist.name.as_bytes());
    t.words(&[
        hist.count.unwrap(),
        hist.sum.unwrap().to_bits(),
        hist.min.unwrap().to_bits(),
        hist.max.unwrap().to_bits(),
    ]);

    // Logs.
    let batch = LogsEncoder::new(EncoderConfig::default())
        .encode_logs(&[log("first"), log("second")])
        .unwrap();
    let mut logs = OtapStream::connect(&server.endpoint, OtapSignal::Logs, config)
        .await
        .unwrap();
    logs.send(batch).await.unwrap();
    t.words(&[logs.finish().await.unwrap()[0].is_ok() as u64]);
    let got = rx.recv().await.unwrap();
    t.bytes(format!("{:?}", got.signal).as_bytes());
    t.words(&[got.batch.logs.len() as u64]);
    t.bytes(format!("{:?}", got.batch.logs[1].body).as_bytes());
    t.words(&[got.batch.logs[0].severity_number.unwrap() as u64]);
    t.verdict("grpc-roundtrip");

    server.stop().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn malformed_batch_is_answered_invalid_argument_without_ending_the_stream() {
    let (server, mut rx) = otap_server(ServerConfig::default()).await;
    let mut stream = OtapStream::connect(
        &server.endpoint,
        OtapSignal::Traces,
        ClientConfig::default(),
    )
    .await
    .unwrap();
    let garbage = BatchArrowRecords {
        batch_id: 7,
        arrow_payloads: vec![ArrowPayload {
            schema_id: "0".into(),
            r#type: ArrowPayloadType::Spans as i32,
            record: vec![0xff; 32],
        }],
        headers: Vec::new(),
    };
    stream.send(garbage).await.unwrap();
    let status = stream.recv_status().await.unwrap();
    let mut t = Trace::default();
    t.words(&[
        status.batch_id as u64,
        status.status_code as u64,
        status.is_retryable() as u64,
    ]);
    t.bytes(status.status_message.as_bytes());
    // The stream stays open and a valid batch is accepted afterwards; the
    // server keeps (undecoded) HPACK headers as upstream's exporter sends.
    let mut enc = TraceEncoder::new(EncoderConfig::default());
    let mut good = enc.encode(&groups(vec![span(1, 0)])).unwrap();
    good.batch_id = 8;
    good.headers = vec![0x40, 0x01, b'k', 0x01, b'v'];
    stream.send(good).await.unwrap();
    let ok = stream.recv_status().await.unwrap();
    let got = rx.recv().await.unwrap().batch;
    t.words(&[ok.is_ok() as u64, got.spans[0].span_id]);
    t.bytes(&got.headers);
    // Headers over the server's limit are a typed rejection.
    let mut big = enc.encode(&groups(vec![span(2, 0)])).unwrap();
    big.batch_id = 9;
    big.headers = vec![0; DEFAULT_MAX_HEADER_BYTES + 1];
    stream.send(big).await.unwrap();
    let st = stream.recv_status().await.unwrap();
    t.words(&[st.status_code as u64]);
    t.bytes(st.status_message.as_bytes());
    t.words(&[stream.finish().await.unwrap().len() as u64]);
    t.verdict("grpc-malformed");
    server.stop().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn full_receiver_queue_answers_resource_exhausted_then_recovers() {
    let (server, mut rx) = otap_server(ServerConfig {
        queue_depth: 1,
        admission_timeout: Duration::from_millis(100),
        ..ServerConfig::default()
    })
    .await;
    let mut stream = OtapStream::connect(
        &server.endpoint,
        OtapSignal::Traces,
        ClientConfig {
            max_in_flight: 1,
            ..ClientConfig::default()
        },
    )
    .await
    .unwrap();
    let mut enc = TraceEncoder::new(EncoderConfig::default());
    // First batch fills the one-slot queue (nobody drains it yet).
    stream
        .send(enc.encode(&groups(vec![span(1, 0)])).unwrap())
        .await
        .unwrap();
    let mut t = Trace::default();
    t.words(&[stream.in_flight() as u64]);
    // The window is full: this send first waits for batch 0's status.
    let acks = stream
        .send(enc.encode(&groups(vec![span(2, 0)])).unwrap())
        .await
        .unwrap();
    t.words(&[
        acks.len() as u64,
        acks[0].is_ok() as u64,
        stream.in_flight() as u64,
    ]);
    let exhausted = stream.recv_status().await.unwrap();
    t.words(&[
        exhausted.batch_id as u64,
        exhausted.status_code as u64,
        exhausted.is_retryable() as u64,
    ]);
    // Drain; the stream's dictionaries stayed in step, so the next batch on
    // the same stream is accepted.
    t.words(&[rx.recv().await.unwrap().batch.spans[0].span_id]);
    stream
        .send(enc.encode(&groups(vec![span(3, 0)])).unwrap())
        .await
        .unwrap();
    let ok = stream.finish().await.unwrap();
    t.words(&[
        ok[0].is_ok() as u64,
        rx.recv().await.unwrap().batch.spans[0].span_id,
    ]);
    t.verdict("grpc-capacity");
    server.stop().await;
}

#[test]
fn blocking_grpc_transport_drives_the_trace_exporter() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let (server, mut rx) = rt.block_on(otap_server(ServerConfig::default()));
    let transport = GrpcTransport::connect(
        &server.endpoint,
        OtapSignal::Traces,
        ClientConfig::default(),
    )
    .unwrap();
    let mut exporter = TraceExporter::new(TraceEncoder::new(EncoderConfig::default()), transport);
    let mut t = Trace::default();
    t.words(&[
        exporter.export_spans(&[span(1, 0), span(2, 1)]).unwrap() as u64,
        exporter.export_spans(&[span(3, 0)]).unwrap() as u64,
        exporter.transport_mut().streams_opened,
    ]);
    let first = rt.block_on(rx.recv()).unwrap().batch;
    let second = rt.block_on(rx.recv()).unwrap().batch;
    t.words(&[
        first.spans.len() as u64,
        second.spans[0].span_id,
        exporter.encoder().resets(),
    ]);

    // A ring drained only after the acknowledgement.
    let pool = SpanPool::<4>::new(9, nz(40), 1).unwrap();
    let mut ring = TelemetryRing::<4>::default();
    for _ in 0..3 {
        pool.start_span(None, SpanSchema::Background, 1, 2)
            .unwrap()
            .finish_ok(&mut ring, 3, PrimaryAttribute::None)
            .unwrap();
    }
    t.words(&[
        exporter.export_ring(&mut ring, 8).unwrap() as u64,
        ring.is_empty() as u64,
        rt.block_on(rx.recv()).unwrap().batch.spans.len() as u64,
    ]);
    t.verdict("grpc-blocking");
    drop(exporter); // closes the stream; graceful shutdown waits for it
    rt.block_on(server.stop());
}

#[test]
fn blocking_transport_reports_unreachable_peer_as_transport_error() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let (server, rx) = rt.block_on(otap_server(ServerConfig::default()));
    let endpoint = server.endpoint.clone();
    let mut transport = GrpcTransport::connect(
        &endpoint,
        OtapSignal::Traces,
        ClientConfig {
            status_timeout: Duration::from_secs(5),
            ..ClientConfig::default()
        },
    )
    .unwrap();
    rt.block_on(server.stop());
    drop(rx);
    let batch = TraceEncoder::new(EncoderConfig::default())
        .encode_spans(&[span(1, 0)])
        .unwrap();
    let mut t = Trace::default();
    t.words(&[transport.exchange(&batch).is_err() as u64]);
    let error = GrpcTransport::connect("not a uri", OtapSignal::Traces, ClientConfig::default())
        .err()
        .unwrap();
    t.bytes(format!("{error:?}").as_bytes());
    t.verdict("grpc-unavailable");
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn otlp_export_round_trips_traces_metrics_and_logs() {
    let (server, mut rx) = otlp_server(ServerConfig::default()).await;
    let mut client = OtlpClient::connect(&server.endpoint).await.unwrap();

    let request = otlp::traces_request(&groups(vec![span(1, 0), span(2, 1)])).unwrap();
    client.export_traces(request.clone()).await.unwrap();
    let OtlpReceived::Traces(got) = rx.recv().await.unwrap() else {
        panic!("traces expected")
    };
    let mut t = Trace::default();
    t.bytes(&got.encode_to_vec());
    t.bytes(&request.encode_to_vec());
    let spans = &got.resource_spans[0].scope_spans[0].spans;
    t.words(&[spans.len() as u64, spans[0].trace_id.len() as u64]);
    t.bytes(&spans[0].span_id);
    t.bytes(&spans[0].parent_span_id);
    t.bytes(&spans[1].parent_span_id);
    t.words(&[spans[0].end_time_unix_nano, spans[0].start_time_unix_nano]);
    t.bytes(spans[0].events[0].name.as_bytes());
    t.bytes(
        got.resource_spans[0].scope_spans[0]
            .scope
            .as_ref()
            .unwrap()
            .name
            .as_bytes(),
    );

    let mut h = FastLogHistogram::default();
    h.record_with_exemplar(42, nz(1)).unwrap();
    let points = [
        HistogramPoint::new("a", "ns", 1, 2, &h),
        HistogramPoint::new("a", "ns", 1, 2, &h),
        HistogramPoint::new("b", "ns", 1, 2, &h),
    ];
    let request = otlp::metrics_request(&[ResourceGroup::single(
        Resource::default(),
        Scope::default(),
        points.to_vec(),
    )]);
    client.export_metrics(request.clone()).await.unwrap();
    let OtlpReceived::Metrics(got) = rx.recv().await.unwrap() else {
        panic!("metrics expected")
    };
    t.bytes(&got.encode_to_vec());
    t.bytes(&request.encode_to_vec());
    t.words(&[got.resource_metrics[0].scope_metrics[0].metrics.len() as u64]);

    let request = otlp::logs_request(&[ResourceGroup::single(
        Resource::default(),
        Scope::default(),
        vec![log("hello")],
    )]);
    client.export_logs(request.clone()).await.unwrap();
    let OtlpReceived::Logs(got) = rx.recv().await.unwrap() else {
        panic!("logs expected")
    };
    t.bytes(&got.encode_to_vec());
    t.bytes(&request.encode_to_vec());
    t.words(&[got.resource_logs[0].scope_logs[0].log_records[0].severity_number as u64]);
    t.verdict("grpc-otlp");
    server.stop().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn otlp_receiver_sheds_load_with_resource_exhausted() {
    let (server, mut rx) = otlp_server(ServerConfig {
        queue_depth: 1,
        admission_timeout: Duration::from_millis(100),
        ..ServerConfig::default()
    })
    .await;
    let mut client = OtlpClient::connect(&server.endpoint).await.unwrap();
    let request = otlp::logs_request(&[ResourceGroup::single(
        Resource::default(),
        Scope::default(),
        vec![log("x")],
    )]);
    client.export_logs(request.clone()).await.unwrap();
    let mut t = Trace::default();
    let failure = client.export_logs(request.clone()).await.unwrap_err();
    match failure {
        GrpcError::Status(s) => t.bytes(format!("{:?}", s.code()).as_bytes()),
        other => t.bytes(format!("{other:?}").as_bytes()),
    }
    rx.recv().await.unwrap();
    client.export_logs(request).await.unwrap();
    t.verdict("grpc-otlp-capacity");
    server.stop().await;
}

#[test]
fn blocking_otlp_client_exports() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let (server, mut rx) = rt.block_on(otlp_server(ServerConfig::default()));
    let mut client = BlockingOtlpClient::connect(&server.endpoint).unwrap();
    let request = otlp::traces_request(&groups(vec![span(5, 0)])).unwrap();
    client.export_traces(request.clone()).unwrap();
    let mut t = Trace::default();
    if let Some(OtlpReceived::Traces(got)) = rt.block_on(rx.recv()) {
        t.bytes(&got.encode_to_vec());
    }
    t.bytes(&request.encode_to_vec());
    t.verdict("grpc-otlp-blocking");
    rt.block_on(server.stop());
}
