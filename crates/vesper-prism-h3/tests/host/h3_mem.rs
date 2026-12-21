//! HTTP/3 over an in-memory stream pair: request/response, the response
//! obligation, and every connection- and stream-error path RFC 9114 names
//! that this crate implements.

pub mod observations;

#[path = "../support/mod.rs"]
mod support;

use support::{Mem, pair};
use vesper_prism_h3::client::{ClientConnection, ClientEvent, ClientRequest};
use vesper_prism_h3::connection::{
    ConnectionError, Event, H3Config, Request, Response, SendError, ServerConnection,
};
use vesper_prism_h3::error::Code;
use vesper_prism_h3::frame::{self, Settings};
use vesper_prism_h3::qpack::{Encoder, EncoderConfig, Field};
use vesper_prism_h3::transport::Transport;

struct Pair {
    client: ClientConnection,
    server: ServerConnection,
    c: Mem,
    s: Mem,
}

impl Pair {
    fn new() -> Self {
        Self::with(H3Config::default(), H3Config::default())
    }
    fn with(ccfg: H3Config, scfg: H3Config) -> Self {
        let (c, s) = pair();
        Self {
            client: ClientConnection::new(ccfg),
            server: ServerConnection::new(scfg),
            c,
            s,
        }
    }
    fn step(&mut self) {
        for _ in 0..4 {
            self.client.poll(&mut self.c);
            self.server.poll(&mut self.s);
        }
    }
    fn request(&mut self) -> Request {
        self.step();
        match self.server.poll_event() {
            Some(Event::Request(r)) => *r,
            Some(e) => panic!("unexpected {e:?}"),
            None => panic!("no request"),
        }
    }
    fn response(&mut self) -> ClientEvent {
        self.step();
        self.client.poll_event().expect("client event")
    }
}

fn get(path: &str) -> ClientRequest {
    ClientRequest::get("prism.test", path)
}

#[test]
fn request_and_response_round_trip() {
    crate::observations::collect("h3_mem/request_and_response_round_trip", || {
        let mut p = Pair::new();
        let id = p.client.send_request(&mut p.c, &get("/hello?x=1")).unwrap();
        let req = p.request();
        crate::observations::pair("req.stream id", &req.stream_id, &id);
        crate::observations::sample("req.head.method", &req.head.method);
        crate::observations::sample("req.head.path", &req.head.path);
        crate::observations::sample(
            "req.head.authority.as deref",
            &req.head.authority.as_deref(),
        );
        let sent = req
            .responder
            .respond(
                &mut p.server,
                &mut p.s,
                Response {
                    status: 200,
                    fields: vec![Field::new("content-type", "text/plain")],
                    body: b"hi there".to_vec(),
                },
            )
            .unwrap();
        crate::observations::sample("sent.reset", &sent.reset);
        let ClientEvent::Response(r) = p.response() else {
            panic!()
        };
        crate::observations::pair("r.stream id", &r.stream_id, &id);
        crate::observations::sample("r.head.status", &r.head.status);
        crate::observations::pair("r.body", &r.body, &b"hi there");
        crate::observations::sample(
            "r.head.fields.contains Field new",
            &r.head.fields.contains(&Field::new("content-length", "8")),
        );
        // Both sides exchanged SETTINGS.
        crate::observations::sample(
            "p.client.peer settings.qpack max table capacity",
            &p.client.peer_settings().unwrap().qpack_max_table_capacity,
        );
        crate::observations::sample(
            "p.server.peer settings.is some",
            &p.server.peer_settings().is_some(),
        );
        // Response complete and flushed: the server forgot the stream.
        p.step();
        crate::observations::sample("p.server.open requests", &p.server.open_requests());
        crate::observations::sample("p.server.stats.responses", &p.server.stats().responses);
        crate::observations::sample(
            "p.c.closed.is none p.s.closed.is none",
            &(p.c.closed().is_none() && p.s.closed().is_none()),
        );
    })
}

#[test]
fn many_requests_share_the_dynamic_table() {
    crate::observations::collect("h3_mem/many_requests_share_the_dynamic_table", || {
        let mut p = Pair::new();
        // Exchange SETTINGS first: before them the client's table capacity is 0.
        p.step();
        for i in 0..20 {
            let mut r = get(&format!("/items/{i}"));
            r.fields.push(Field::new("user-agent", "vesper-test/1.0"));
            r.fields.push(Field::new("x-tenant", "acme"));
            p.client.send_request(&mut p.c, &r).unwrap();
        }
        p.step();
        let mut n = 0;
        while let Some(e) = p.server.poll_event() {
            let Event::Request(r) = e else {
                panic!("{e:?}")
            };
            crate::observations::sample(
                "decoded header",
                &r.head.fields.contains(&Field::new("x-tenant", "acme")),
            );
            let body = r.head.path.clone().into_bytes();
            let _ = r
                .responder
                .respond(
                    &mut p.server,
                    &mut p.s,
                    Response {
                        status: 200,
                        fields: vec![Field::new("x-tenant", "acme")],
                        body,
                    },
                )
                .unwrap();
            n += 1;
        }
        crate::observations::sample("n", &n);
        p.step();
        let mut got = 0;
        while let Some(ClientEvent::Response(r)) = p.client.poll_event() {
            crate::observations::sample("item request", &r.body.starts_with(b"/items/"));
            got += 1;
        }
        crate::observations::sample("got", &got);
        // The server's encoder inserted fields once and referenced them later.
        let es = p.server.encoder().stats();
        crate::observations::sample(
            "es.inserts 0 es.dynamic refs es.inserts",
            &(es.inserts > 0 && es.dynamic_refs > es.inserts),
        );
        crate::observations::ordering(
            "p.server.decoder.insert count",
            &p.server.decoder().insert_count(),
            &0,
        );
        // At most SETTINGS_QPACK_BLOCKED_STREAMS (16) sections could block.
        crate::observations::sample(
            "es.blocking sections 16 es.literals 0",
            &(es.blocking_sections <= 16 && es.literals > 0),
        );
    })
}

#[test]
fn streaming_body_with_trailers_and_post_body() {
    crate::observations::collect("h3_mem/streaming_body_with_trailers_and_post_body", || {
        let mut p = Pair::new();
        let mut req = get("/upload");
        req.method = "POST".into();
        req.body = vec![7; 5000];
        p.client.send_request(&mut p.c, &req).unwrap();
        let r = p.request();
        crate::observations::sample("r.body.len", &r.body.len());
        crate::observations::sample("r.head.content length", &r.head.content_length);
        let mut body = r
            .responder
            .send_headers(&mut p.server, &mut p.s, 200, vec![], None)
            .unwrap();
        body.send_data(&mut p.server, &mut p.s, b"part one, ")
            .unwrap();
        body.send_data(&mut p.server, &mut p.s, b"part two")
            .unwrap();
        let _ = body
            .finish(
                &mut p.server,
                &mut p.s,
                vec![Field::new("x-checksum", "abc")],
            )
            .unwrap();
        let ClientEvent::Response(resp) = p.response() else {
            panic!()
        };
        crate::observations::pair("resp.body", &resp.body, &b"part one, part two");
        crate::observations::pair(
            "resp.trailers",
            &resp.trailers,
            &vec![Field::new("x-checksum", "abc")],
        );
    })
}

#[test]
fn head_and_bodyless_statuses() {
    crate::observations::collect("h3_mem/head_and_bodyless_statuses", || {
        let mut p = Pair::new();
        let mut req = get("/doc");
        req.method = "HEAD".into();
        p.client.send_request(&mut p.c, &req).unwrap();
        let r = p.request();
        let _ = r
            .responder
            .respond(
                &mut p.server,
                &mut p.s,
                Response {
                    status: 200,
                    fields: vec![],
                    body: vec![1; 42],
                },
            )
            .unwrap();
        let ClientEvent::Response(resp) = p.response() else {
            panic!()
        };
        crate::observations::sample("resp.body.is empty", &resp.body.is_empty());
        crate::observations::sample(
            "resp.head.fields.contains Field new",
            &resp
                .head
                .fields
                .contains(&Field::new("content-length", "42")),
        );

        // 204 with a body is refused; the responder comes back.
        p.client.send_request(&mut p.c, &get("/empty")).unwrap();
        let r = p.request();
        let (responder, err) = r
            .responder
            .respond(
                &mut p.server,
                &mut p.s,
                Response {
                    status: 204,
                    fields: vec![],
                    body: vec![1],
                },
            )
            .unwrap_err();
        crate::observations::sample(
            "err SendError InvalidResponse",
            &matches!(err, SendError::InvalidResponse(_)),
        );
        // Informational and invalid statuses are refused too.
        let (responder, err) = responder
            .respond(
                &mut p.server,
                &mut p.s,
                Response {
                    status: 101,
                    fields: vec![],
                    body: vec![],
                },
            )
            .unwrap_err();
        crate::observations::sample(
            "err SendError InvalidResponse 2",
            &matches!(err, SendError::InvalidResponse(_)),
        );
        let _ = responder
            .respond(
                &mut p.server,
                &mut p.s,
                Response {
                    status: 204,
                    fields: vec![],
                    body: vec![],
                },
            )
            .unwrap();
        let ClientEvent::Response(resp) = p.response() else {
            panic!()
        };
        crate::observations::sample("resp.head.status", &resp.head.status);
        crate::observations::sample(
            "resp.head.fields.iter.any",
            &resp.head.fields.iter().any(|f| f.name == b"content-length"),
        );
    })
}

#[test]
fn a_dropped_responder_is_detected_and_reset() {
    crate::observations::collect("h3_mem/a_dropped_responder_is_detected_and_reset", || {
        let mut p = Pair::new();
        let id = p.client.send_request(&mut p.c, &get("/forgot")).unwrap();
        let r = p.request();
        drop(r);
        p.step();
        crate::observations::sample(
            "p.server.stats.leaked responders",
            &p.server.stats().leaked_responders,
        );
        crate::observations::pair(
            "p.response",
            &p.response(),
            &ClientEvent::Failed {
                stream_id: id,
                code: Code::INTERNAL_ERROR,
            },
        );
        // An explicit reset is a discharge, not a leak.
        let id = p.client.send_request(&mut p.c, &get("/no")).unwrap();
        let r = p.request();
        let sent = r
            .responder
            .reset(&mut p.server, &mut p.s, Code::REQUEST_REJECTED)
            .unwrap();
        crate::observations::pair("sent.reset", &sent.reset, &Some(Code::REQUEST_REJECTED));
        crate::observations::pair(
            "p.response 2",
            &p.response(),
            &ClientEvent::Failed {
                stream_id: id,
                code: Code::REQUEST_REJECTED,
            },
        );
        crate::observations::sample(
            "p.server.stats.leaked responders 2",
            &p.server.stats().leaked_responders,
        );
    })
}

#[test]
fn goaway_refuses_later_requests() {
    crate::observations::collect("h3_mem/goaway_refuses_later_requests", || {
        let mut p = Pair::new();
        let first = p.client.send_request(&mut p.c, &get("/a")).unwrap();
        let r = p.request();
        p.server.shutdown(&mut p.s);
        // In-flight requests still complete.
        let _ = r
            .responder
            .respond(
                &mut p.server,
                &mut p.s,
                Response {
                    status: 200,
                    fields: vec![],
                    body: b"ok".to_vec(),
                },
            )
            .unwrap();
        p.step();
        let mut saw_goaway = false;
        let mut saw_response = false;
        while let Some(e) = p.client.poll_event() {
            match e {
                ClientEvent::GoAway(id) => {
                    crate::observations::pair("GOAWAY boundary", &id, &(first + 4));
                    saw_goaway = true;
                }
                ClientEvent::Response(r) => saw_response = r.stream_id == first,
                e => panic!("{e:?}"),
            }
        }
        crate::observations::sample("saw goaway saw response", &(saw_goaway && saw_response));
        crate::observations::sample(
            "p.client.send request.is err",
            &p.client.send_request(&mut p.c, &get("/b")).is_err(),
        );
        // A raw request past the GOAWAY ID is rejected by the server.
        let late = p.c.raw_open(false);
        let mut enc = Encoder::new(EncoderConfig::default());
        let mut wire = Vec::new();
        frame::write_frame(
            &mut wire,
            frame::HEADERS,
            &enc.encode(late, &get("/c").field_list()),
        );
        p.c.write(late, &wire).unwrap();
        p.c.finish(late).unwrap();
        p.step();
        crate::observations::pair(
            "p.c.peer reset late",
            &p.c.peer_reset(late),
            &Some(Code::REQUEST_REJECTED.0),
        );
    })
}

#[test]
fn client_goaway_is_reported_once() {
    crate::observations::collect("h3_mem/client_goaway_is_reported_once", || {
        let (mut srv, mut c, mut s) = raw();
        let ctl = raw_control(&mut c);
        let mut w = Vec::new();
        frame::write_varint_frame(&mut w, frame::GOAWAY, 0);
        c.write(ctl, &w).unwrap();
        for _ in 0..4 {
            srv.poll(&mut s);
        }
        crate::observations::sample(
            "srv.poll event Some",
            &matches!(srv.poll_event(), Some(Event::GoAway(0))),
        );
        crate::observations::sample("srv.poll event.is none", &srv.poll_event().is_none());
        // A larger GOAWAY afterwards is an H3_ID_ERROR.
        let mut w = Vec::new();
        frame::write_varint_frame(&mut w, frame::GOAWAY, 4);
        c.write(ctl, &w).unwrap();
        crate::observations::pair("1", &conn_error(&mut srv, &mut s).1, &Code::ID_ERROR);
    })
}

/// Opens a raw client control stream with SETTINGS.
fn raw_control(c: &mut Mem) -> u64 {
    let id = c.raw_open(true);
    let mut w = Vec::new();
    frame::put_varint(&mut w, frame::STREAM_CONTROL);
    Settings::default().encode(&mut w);
    c.write(id, &w).unwrap();
    id
}

fn raw_request(c: &mut Mem, payload: &[u8], fin: bool) -> u64 {
    let id = c.raw_open(false);
    c.write(id, payload).unwrap();
    if fin {
        c.finish(id).unwrap();
    }
    id
}

fn headers(fields: &[(&str, &str)]) -> Vec<u8> {
    let list: Vec<Field> = fields.iter().map(|(n, v)| Field::new(*n, *v)).collect();
    let mut enc = Encoder::new(EncoderConfig::default());
    let mut w = Vec::new();
    frame::write_frame(&mut w, frame::HEADERS, &enc.encode(0, &list));
    w
}

const GOOD: &[(&str, &str)] = &[
    (":method", "GET"),
    (":scheme", "https"),
    (":authority", "a.test"),
    (":path", "/"),
];

/// A server and a raw client: returns the server, the client transport
/// and the server transport.
fn raw() -> (ServerConnection, Mem, Mem) {
    let (c, s) = pair();
    (ServerConnection::new(H3Config::default()), c, s)
}

fn conn_error(server: &mut ServerConnection, s: &mut Mem) -> (ConnectionError, Code) {
    for _ in 0..4 {
        server.poll(s);
    }
    let e = server.error().expect("connection error");
    crate::observations::pair("conn_error.connection closed", &s.closed(), &Some(e.code()));
    (e, e.code())
}

#[test]
fn control_stream_errors() {
    crate::observations::collect("h3_mem/control_stream_errors", || {
        // First frame is not SETTINGS.
        let (mut srv, mut c, mut s) = raw();
        let id = c.raw_open(true);
        let mut w = Vec::new();
        frame::put_varint(&mut w, frame::STREAM_CONTROL);
        frame::write_varint_frame(&mut w, frame::GOAWAY, 0);
        c.write(id, &w).unwrap();
        crate::observations::pair(
            "1",
            &conn_error(&mut srv, &mut s).1,
            &Code::MISSING_SETTINGS,
        );

        // A second SETTINGS.
        let (mut srv, mut c, mut s) = raw();
        let id = raw_control(&mut c);
        let mut w = Vec::new();
        Settings::default().encode(&mut w);
        c.write(id, &w).unwrap();
        crate::observations::pair(
            "1 2",
            &conn_error(&mut srv, &mut s).1,
            &Code::FRAME_UNEXPECTED,
        );

        // DATA on the control stream.
        let (mut srv, mut c, mut s) = raw();
        let id = raw_control(&mut c);
        let mut w = Vec::new();
        frame::write_frame(&mut w, frame::DATA, b"x");
        c.write(id, &w).unwrap();
        crate::observations::pair(
            "1 3",
            &conn_error(&mut srv, &mut s).1,
            &Code::FRAME_UNEXPECTED,
        );

        // A second control stream.
        let (mut srv, mut c, mut s) = raw();
        raw_control(&mut c);
        raw_control(&mut c);
        crate::observations::pair(
            "1 4",
            &conn_error(&mut srv, &mut s).1,
            &Code::STREAM_CREATION_ERROR,
        );

        // Closing the control stream.
        let (mut srv, mut c, mut s) = raw();
        let id = raw_control(&mut c);
        c.finish(id).unwrap();
        crate::observations::pair(
            "1 5",
            &conn_error(&mut srv, &mut s).1,
            &Code::CLOSED_CRITICAL_STREAM,
        );

        // An HTTP/2 setting.
        let (mut srv, mut c, mut s) = raw();
        let id = c.raw_open(true);
        let mut w = vec![0x00];
        frame::write_frame(&mut w, frame::SETTINGS, &[0x02, 0x00]);
        c.write(id, &w).unwrap();
        crate::observations::pair(
            "1 6",
            &conn_error(&mut srv, &mut s).1,
            &Code::SETTINGS_ERROR,
        );

        // A push stream from a client.
        let (mut srv, mut c, mut s) = raw();
        let id = c.raw_open(true);
        c.write(id, &[frame::STREAM_PUSH as u8, 0]).unwrap();
        crate::observations::pair(
            "1 7",
            &conn_error(&mut srv, &mut s).1,
            &Code::STREAM_CREATION_ERROR,
        );

        // CANCEL_PUSH without any MAX_PUSH_ID.
        let (mut srv, mut c, mut s) = raw();
        let id = raw_control(&mut c);
        let mut w = Vec::new();
        frame::write_varint_frame(&mut w, frame::CANCEL_PUSH, 3);
        c.write(id, &w).unwrap();
        crate::observations::pair("1 8", &conn_error(&mut srv, &mut s).1, &Code::ID_ERROR);

        // A decreasing MAX_PUSH_ID.
        let (mut srv, mut c, mut s) = raw();
        let id = raw_control(&mut c);
        let mut w = Vec::new();
        frame::write_varint_frame(&mut w, frame::MAX_PUSH_ID, 5);
        frame::write_varint_frame(&mut w, frame::MAX_PUSH_ID, 4);
        c.write(id, &w).unwrap();
        crate::observations::pair("1 9", &conn_error(&mut srv, &mut s).1, &Code::ID_ERROR);

        // Garbage on the QPACK encoder stream.
        let (mut srv, mut c, mut s) = raw();
        raw_control(&mut c);
        let id = c.raw_open(true);
        // Insert with static name reference index 120 (no such entry).
        c.write(
            id,
            &[frame::STREAM_QPACK_ENCODER as u8, 0x3f, 0xe1, 0xff, 0x01],
        )
        .unwrap();
        crate::observations::pair(
            "1 10",
            &conn_error(&mut srv, &mut s).1,
            &Code::QPACK_ENCODER_STREAM_ERROR,
        );

        // A Section Acknowledgment for nothing on the decoder stream.
        let (mut srv, mut c, mut s) = raw();
        raw_control(&mut c);
        let id = c.raw_open(true);
        c.write(id, &[frame::STREAM_QPACK_DECODER as u8, 0x80])
            .unwrap();
        crate::observations::pair(
            "1 11",
            &conn_error(&mut srv, &mut s).1,
            &Code::QPACK_DECODER_STREAM_ERROR,
        );
    })
}

#[test]
fn unknown_streams_frames_and_settings_are_tolerated() {
    crate::observations::collect(
        "h3_mem/unknown_streams_frames_and_settings_are_tolerated",
        || {
            let (mut srv, mut c, mut s) = raw();
            let ctl = raw_control(&mut c);
            // Grease frame and unknown frame on the control stream.
            let mut w = Vec::new();
            frame::write_frame(&mut w, 0x21 + 0x1f * 3, b"grease");
            frame::write_frame(&mut w, 0x7777, b"");
            c.write(ctl, &w).unwrap();
            // An unknown (grease) stream type: STOP_SENDING, no connection error.
            let odd = c.raw_open(true);
            let mut w = Vec::new();
            frame::put_varint(&mut w, 0x21 + 0x1f);
            w.extend_from_slice(b"ignored bytes");
            c.write(odd, &w).unwrap();
            // A request with unknown frames around its HEADERS.
            let mut req = Vec::new();
            frame::write_frame(&mut req, 0x40, b"x");
            req.extend(headers(GOOD));
            frame::write_frame(&mut req, 0x41, b"y");
            let id = raw_request(&mut c, &req, true);
            for _ in 0..4 {
                srv.poll(&mut s);
            }
            crate::observations::sample("srv.error.is none", &srv.error().is_none());
            crate::observations::pair(
                "c.stopped odd",
                &c.stopped(odd),
                &Some(Code::STREAM_CREATION_ERROR.0),
            );
            let Some(Event::Request(r)) = srv.poll_event() else {
                panic!()
            };
            crate::observations::pair("r.stream id", &r.stream_id, &id);
            let _ = r.responder.reset(&mut srv, &mut s, Code::NO_ERROR);
            crate::observations::ordering(
                "srv.stats.unknown frames",
                &srv.stats().unknown_frames,
                &4,
            );
            crate::observations::sample("srv.stats.unknown streams", &srv.stats().unknown_streams);
        },
    )
}

#[test]
fn request_stream_errors() {
    crate::observations::collect("h3_mem/request_stream_errors", || {
        // DATA before HEADERS: a connection error.
        let (mut srv, mut c, mut s) = raw();
        let mut w = Vec::new();
        frame::write_frame(&mut w, frame::DATA, b"x");
        raw_request(&mut c, &w, true);
        crate::observations::pair(
            "1",
            &conn_error(&mut srv, &mut s).1,
            &Code::FRAME_UNEXPECTED,
        );

        // A reserved HTTP/2 frame type on a request stream.
        let (mut srv, mut c, mut s) = raw();
        let mut w = headers(GOOD);
        frame::write_frame(&mut w, 0x06, b"12345678");
        raw_request(&mut c, &w, true);
        crate::observations::pair(
            "1 2",
            &conn_error(&mut srv, &mut s).1,
            &Code::FRAME_UNEXPECTED,
        );

        // SETTINGS on a request stream.
        let (mut srv, mut c, mut s) = raw();
        let mut w = Vec::new();
        Settings::default().encode(&mut w);
        raw_request(&mut c, &w, true);
        crate::observations::pair(
            "1 3",
            &conn_error(&mut srv, &mut s).1,
            &Code::FRAME_UNEXPECTED,
        );

        // A frame cut off by FIN.
        let (mut srv, mut c, mut s) = raw();
        let mut w = headers(GOOD);
        w.extend_from_slice(&[frame::DATA as u8, 10, 1, 2]);
        raw_request(&mut c, &w, true);
        crate::observations::pair("1 4", &conn_error(&mut srv, &mut s).1, &Code::FRAME_ERROR);

        // Invalid QPACK in HEADERS: a connection error.
        let (mut srv, mut c, mut s) = raw();
        let mut w = Vec::new();
        frame::write_frame(&mut w, frame::HEADERS, &[0x00, 0x00, 0xff, 0x7f]);
        raw_request(&mut c, &w, true);
        crate::observations::pair(
            "1 5",
            &conn_error(&mut srv, &mut s).1,
            &Code::QPACK_DECOMPRESSION_FAILED,
        );

        // Stream errors: the stream is reset, the connection survives.
        for (fields, body, code) in [
            (
                vec![(":method", "GET"), (":path", "/")],
                None,
                Code::MESSAGE_ERROR,
            ),
            (
                vec![
                    (":method", "GET"),
                    (":scheme", "https"),
                    (":authority", "a"),
                    (":path", "/"),
                    ("Upper", "x"),
                ],
                None,
                Code::MESSAGE_ERROR,
            ),
            (
                vec![
                    (":method", "POST"),
                    (":scheme", "https"),
                    (":authority", "a"),
                    (":path", "/"),
                    ("content-length", "3"),
                ],
                Some(&b"12"[..]),
                Code::MESSAGE_ERROR,
            ),
            (
                vec![
                    (":method", "POST"),
                    (":scheme", "https"),
                    (":authority", "a"),
                    (":path", "/"),
                    ("content-length", "1"),
                ],
                Some(&b"12"[..]),
                Code::MESSAGE_ERROR,
            ),
            (
                vec![(":method", "CONNECT"), (":authority", "a:443")],
                None,
                Code::REQUEST_REJECTED,
            ),
            (
                vec![
                    (":method", "CONNECT"),
                    (":protocol", "webtransport"),
                    (":scheme", "https"),
                    (":authority", "a"),
                    (":path", "/wt"),
                ],
                None,
                Code::MESSAGE_ERROR,
            ),
        ] {
            let (mut srv, mut c, mut s) = raw();
            let mut w = headers(&fields);
            if let Some(b) = body {
                frame::write_frame(&mut w, frame::DATA, b);
            }
            let id = raw_request(&mut c, &w, true);
            for _ in 0..3 {
                srv.poll(&mut s);
            }
            crate::observations::sample("connection remains open", &srv.error().is_none());
            crate::observations::pair("peer reset", &c.peer_reset(id), &Some(code.0));
            crate::observations::sample(
                "failure event",
                &matches!(
                    srv.poll_event(),
                    Some(Event::RequestFailed { stream_id, code: c2 }) if stream_id == id && c2 == code
                ),
            );
        }

        // FIN with no HEADERS at all: H3_REQUEST_INCOMPLETE.
        let (mut srv, mut c, mut s) = raw();
        let id = raw_request(&mut c, &[], true);
        for _ in 0..3 {
            srv.poll(&mut s);
        }
        crate::observations::pair(
            "c.peer reset id",
            &c.peer_reset(id),
            &Some(Code::REQUEST_INCOMPLETE.0),
        );

        // A body larger than the limit: H3_EXCESSIVE_LOAD, before buffering it.
        let (c, s) = pair();
        let (mut c, mut s) = (c, s);
        let mut srv = ServerConnection::new(H3Config {
            max_body_bytes: 100,
            ..H3Config::default()
        });
        let mut w = headers(GOOD);
        frame::write_frame(&mut w, frame::DATA, &[0; 101]);
        let id = raw_request(&mut c, &w, true);
        for _ in 0..3 {
            srv.poll(&mut s);
        }
        crate::observations::pair(
            "c.peer reset id 2",
            &c.peer_reset(id),
            &Some(Code::EXCESSIVE_LOAD.0),
        );
        crate::observations::sample("srv.error.is none", &srv.error().is_none());
    })
}

#[test]
fn concurrency_limit_rejects_excess_requests() {
    crate::observations::collect("h3_mem/concurrency_limit_rejects_excess_requests", || {
        let (c, s) = pair();
        let (mut c, mut s) = (c, s);
        let mut srv = ServerConnection::new(H3Config {
            max_concurrent_requests: 2,
            ..H3Config::default()
        });
        let ids: Vec<u64> = (0..3)
            .map(|_| raw_request(&mut c, &headers(GOOD), false))
            .collect();
        srv.poll(&mut s);
        crate::observations::pair(
            "c.peer reset ids 2",
            &c.peer_reset(ids[2]),
            &Some(Code::REQUEST_REJECTED.0),
        );
        crate::observations::sample("srv.stats.rejected", &srv.stats().rejected);
        crate::observations::sample(
            "c.peer reset ids 0.is none",
            &c.peer_reset(ids[0]).is_none(),
        );
    })
}

#[test]
fn qpack_blocked_request_waits_for_the_encoder_stream() {
    crate::observations::collect(
        "h3_mem/qpack_blocked_request_waits_for_the_encoder_stream",
        || {
            let (mut srv, mut c, mut s) = raw();
            raw_control(&mut c);
            for _ in 0..2 {
                srv.poll(&mut s);
            }
            // Our client-side encoder, using the server's advertised table.
            let mut enc = Encoder::new(EncoderConfig::default());
            enc.apply_peer_settings(4096, 16);
            let list: Vec<Field> = GOOD
                .iter()
                .map(|(n, v)| Field::new(*n, *v))
                .chain([Field::new("x-custom", "value-1")])
                .collect();
            let id = c.raw_open(false);
            let block = enc.encode(id, &list);
            crate::observations::sample("block 0", &block[0]);
            let mut w = Vec::new();
            frame::write_frame(&mut w, frame::HEADERS, &block);
            c.write(id, &w).unwrap();
            c.finish(id).unwrap();
            for _ in 0..3 {
                srv.poll(&mut s);
            }
            crate::observations::sample("srv.poll event.is none", &srv.poll_event().is_none());
            crate::observations::sample(
                "srv.decoder.blocked streams",
                &srv.decoder().blocked_streams(),
            );
            crate::observations::sample(
                "srv.stats.blocked sections",
                &srv.stats().blocked_sections,
            );
            // The encoder stream arrives late: the request is decoded.
            let es = c.raw_open(true);
            let mut w = vec![frame::STREAM_QPACK_ENCODER as u8];
            w.extend(enc.take_encoder_stream());
            c.write(es, &w).unwrap();
            for _ in 0..3 {
                srv.poll(&mut s);
            }
            let Some(Event::Request(r)) = srv.poll_event() else {
                panic!("unblocked request")
            };
            crate::observations::sample(
                "r.head.fields.contains Field new",
                &r.head.fields.contains(&Field::new("x-custom", "value-1")),
            );
            let _ = r.responder.reset(&mut srv, &mut s, Code::NO_ERROR);
            crate::observations::sample("srv.error.is none", &srv.error().is_none());
        },
    )
}

#[test]
fn blocked_stream_limit_is_enforced() {
    crate::observations::collect("h3_mem/blocked_stream_limit_is_enforced", || {
        let (c, s) = pair();
        let (mut c, mut s) = (c, s);
        let mut srv = ServerConnection::new(H3Config {
            settings: Settings {
                qpack_max_table_capacity: 4096,
                qpack_blocked_streams: 1,
                max_field_section_size: Some(16 * 1024),
                ..Settings::default()
            },
            ..H3Config::default()
        });
        raw_control(&mut c);
        srv.poll(&mut s);
        // An encoder that ignores the limit (claims 10 blocked streams).
        let mut enc = Encoder::new(EncoderConfig::default());
        enc.apply_peer_settings(4096, 10);
        for i in 0..2 {
            let id = c.raw_open(false);
            let block = enc.encode(
                id,
                &[
                    Field::new(":method", "GET"),
                    Field::new(format!("x-{i}"), "v"),
                ],
            );
            let mut w = Vec::new();
            frame::write_frame(&mut w, frame::HEADERS, &block);
            c.write(id, &w).unwrap();
        }
        let (_, code) = conn_error(&mut srv, &mut s);
        crate::observations::pair("code", &code, &Code::QPACK_DECOMPRESSION_FAILED);
    })
}

#[test]
fn peer_reset_after_delivery_is_reported() {
    crate::observations::collect("h3_mem/peer_reset_after_delivery_is_reported", || {
        let mut p = Pair::new();
        let id = p.client.send_request(&mut p.c, &get("/slow")).unwrap();
        let r = p.request();
        p.client.cancel(&mut p.c, id);
        p.step();
        // STOP_SENDING is seen when the response is written: the bytes are
        // dropped and the application is told.
        let mut streaming = r
            .responder
            .send_headers(&mut p.server, &mut p.s, 200, vec![], None)
            .unwrap();
        p.step();
        crate::observations::sample(
            "p.server.poll event Some if stream id id code Code",
            &matches!(
                p.server.poll_event(),
                Some(Event::ResponseAbandoned { stream_id, code }) if stream_id == id && code == Code::REQUEST_CANCELLED.0
            ),
        );
        // The responder now refuses to send and can only be reset.
        crate::observations::pair(
            "streaming.send data",
            &streaming.send_data(&mut p.server, &mut p.s, b"x"),
            &Err(SendError::StreamGone),
        );
        let _ = streaming.reset(&mut p.server, &mut p.s, Code::REQUEST_CANCELLED);
        crate::observations::sample(
            "p.server.stats.leaked responders",
            &p.server.stats().leaked_responders,
        );
    })
}

#[test]
fn backpressured_transport_still_delivers() {
    crate::observations::collect("h3_mem/backpressured_transport_still_delivers", || {
        let mut p = Pair::new();
        p.c.write_limit = 7;
        p.s.write_limit = 5;
        let mut req = get("/big");
        req.method = "PUT".into();
        req.body = (0..20_000u32).map(|i| i as u8).collect();
        p.client.send_request(&mut p.c, &req).unwrap();
        let mut got = None;
        for _ in 0..20_000 {
            p.step();
            if let Some(Event::Request(r)) = p.server.poll_event() {
                got = Some(r);
                break;
            }
        }
        let r = got.expect("request");
        crate::observations::bytes("request bytes", &r.body, &req.body);
        let body = r.body.clone();
        let _ = r
            .responder
            .respond(
                &mut p.server,
                &mut p.s,
                Response {
                    status: 200,
                    fields: vec![],
                    body,
                },
            )
            .unwrap();
        for _ in 0..20_000 {
            p.step();
            if let Some(ClientEvent::Response(resp)) = p.client.poll_event() {
                crate::observations::bytes("echoed bytes", &resp.body, &req.body);
                return;
            }
        }
        panic!("no response");
    })
}

#[test]
fn fin_behind_a_blocked_section_waits_for_the_frames_after_it() {
    crate::observations::collect(
        "h3_mem/fin_behind_a_blocked_section_waits_for_the_frames_after_it",
        || {
            // HEADERS that block on the encoder stream, then DATA and FIN in the
            // same read: the frame boundary is checked only once DATA is processed.
            let (mut srv, mut c, mut s) = raw();
            raw_control(&mut c);
            for _ in 0..2 {
                srv.poll(&mut s);
            }
            let mut enc = Encoder::new(EncoderConfig::default());
            enc.apply_peer_settings(4096, 16);
            let list: Vec<Field> = [
                (":method", "POST"),
                (":scheme", "https"),
                (":authority", "a.test"),
                (":path", "/upload"),
                ("content-length", "5"),
                ("x-custom", "value-1"),
            ]
            .iter()
            .map(|(n, v)| Field::new(*n, *v))
            .collect();
            let id = c.raw_open(false);
            let block = enc.encode(id, &list);
            crate::observations::sample("block 0", &block[0]);
            let mut w = Vec::new();
            frame::write_frame(&mut w, frame::HEADERS, &block);
            frame::write_frame(&mut w, frame::DATA, b"hello");
            c.write(id, &w).unwrap();
            c.finish(id).unwrap();
            for _ in 0..3 {
                srv.poll(&mut s);
            }
            crate::observations::sample("srv.error.is none", &srv.error().is_none());
            crate::observations::sample("srv.poll event.is none", &srv.poll_event().is_none());
            let es = c.raw_open(true);
            let mut w = vec![frame::STREAM_QPACK_ENCODER as u8];
            w.extend(enc.take_encoder_stream());
            c.write(es, &w).unwrap();
            for _ in 0..3 {
                srv.poll(&mut s);
            }
            crate::observations::sample("srv.error.is none 2", &srv.error().is_none());
            let Some(Event::Request(r)) = srv.poll_event() else {
                panic!("unblocked request")
            };
            crate::observations::pair("r.body", &r.body, &b"hello");
            let _ = r.responder.reset(&mut srv, &mut s, Code::NO_ERROR).unwrap();
        },
    )
}

#[test]
fn client_fin_behind_a_blocked_response_waits_for_its_data() {
    crate::observations::collect(
        "h3_mem/client_fin_behind_a_blocked_response_waits_for_its_data",
        || {
            let (mut client, mut c, mut s, _) = raw_server();
            let id = client.send_request(&mut c, &get("/")).unwrap();
            for _ in 0..3 {
                client.poll(&mut c);
            }
            // A response that blocks on the dynamic table, with DATA and FIN
            // behind it in the same read.
            let mut enc = Encoder::new(EncoderConfig::default());
            enc.apply_peer_settings(4096, 16);
            let list = [
                Field::new(":status", "200"),
                Field::new("content-length", "2"),
                Field::new("x-custom", "value-1"),
            ];
            let block = enc.encode(id, &list);
            crate::observations::sample("block 0", &block[0]);
            let mut w = Vec::new();
            frame::write_frame(&mut w, frame::HEADERS, &block);
            frame::write_frame(&mut w, frame::DATA, b"ok");
            s.write(id, &w).unwrap();
            s.finish(id).unwrap();
            for _ in 0..3 {
                client.poll(&mut c);
            }
            crate::observations::sample("client.error.is none", &client.error().is_none());
            crate::observations::sample(
                "client.poll event.is none",
                &client.poll_event().is_none(),
            );
            let es = s.raw_open(true);
            let mut w = vec![frame::STREAM_QPACK_ENCODER as u8];
            w.extend(enc.take_encoder_stream());
            s.write(es, &w).unwrap();
            for _ in 0..3 {
                client.poll(&mut c);
            }
            crate::observations::sample("client.error.is none 2", &client.error().is_none());
            let Some(ClientEvent::Response(resp)) = client.poll_event() else {
                panic!("unblocked response")
            };
            crate::observations::pair("resp.body", &resp.body, &b"ok");
        },
    )
}

#[test]
fn reset_refuses_a_foreign_responder() {
    crate::observations::collect("h3_mem/reset_refuses_a_foreign_responder", || {
        let mut a = Pair::new();
        let mut b = Pair::new();
        let ida = a.client.send_request(&mut a.c, &get("/a")).unwrap();
        let idb = b.client.send_request(&mut b.c, &get("/b")).unwrap();
        crate::observations::pair("ida", &ida, &idb);
        let ra = a.request();
        let rb = b.request();
        // Resetting `a`'s responder through `b` touches neither request.
        let Err((responder, SendError::Foreign)) =
            ra.responder.reset(&mut b.server, &mut b.s, Code::NO_ERROR)
        else {
            panic!("foreign reset accepted")
        };
        crate::observations::sample("b.s.peer reset idb.is none", &b.s.peer_reset(idb).is_none());
        crate::observations::sample("b.c.peer reset idb.is none", &b.c.peer_reset(idb).is_none());
        let ok = Response {
            status: 200,
            fields: vec![],
            body: b"b".to_vec(),
        };
        let _ = rb.responder.respond(&mut b.server, &mut b.s, ok).unwrap();
        crate::observations::sample(
            "b.response ClientEvent Response r if r.body b b",
            &matches!(b.response(), ClientEvent::Response(r) if r.body == b"b"),
        );
        // The original responder is still armed and answers its own request.
        let ok = Response {
            status: 200,
            fields: vec![],
            body: b"a".to_vec(),
        };
        let _ = responder.respond(&mut a.server, &mut a.s, ok).unwrap();
        crate::observations::sample(
            "a.response ClientEvent Response r if r.body b a",
            &matches!(a.response(), ClientEvent::Response(r) if r.body == b"a"),
        );
        crate::observations::sample(
            "a.server.stats.leaked responders",
            &a.server.stats().leaked_responders,
        );
        crate::observations::sample(
            "b.server.stats.leaked responders",
            &b.server.stats().leaked_responders,
        );
    })
}

#[test]
fn critical_streams_wait_for_stream_credit() {
    crate::observations::collect("h3_mem/critical_streams_wait_for_stream_credit", || {
        let mut p = Pair::new();
        p.c.uni_credit = Some(1);
        p.s.uni_credit = Some(2);
        p.step();
        crate::observations::sample("p.client.error.is none", &p.client.error().is_none());
        crate::observations::sample("p.server.error.is none", &p.server.error().is_none());
        crate::observations::sample(
            "p.client.send request Err",
            &matches!(
                p.client.send_request(&mut p.c, &get("/")),
                Err(vesper_prism_h3::client::ClientError::NotReady)
            ),
        );
        // The peer raises the limit: initialisation resumes where it stopped.
        p.c.uni_credit = Some(2);
        p.s.uni_credit = Some(1);
        p.step();
        let id = p.client.send_request(&mut p.c, &get("/")).unwrap();
        let r = p.request();
        crate::observations::pair("r.stream id", &r.stream_id, &id);
        let ok = Response {
            status: 200,
            fields: vec![],
            body: b"up".to_vec(),
        };
        let _ = r.responder.respond(&mut p.server, &mut p.s, ok).unwrap();
        crate::observations::sample(
            "p.response ClientEvent Response r if r.body b up",
            &matches!(p.response(), ClientEvent::Response(r) if r.body == b"up"),
        );
        crate::observations::sample("p.c.uni credit", &p.c.uni_credit);
        crate::observations::sample("p.s.uni credit", &p.s.uni_credit);
    })
}

#[test]
fn respond_reserves_the_whole_response_under_backpressure() {
    crate::observations::collect(
        "h3_mem/respond_reserves_the_whole_response_under_backpressure",
        || {
            let mut p = Pair::with(
                H3Config::default(),
                H3Config {
                    max_stream_buffer: 200,
                    ..H3Config::default()
                },
            );
            let id = p.client.send_request(&mut p.c, &get("/")).unwrap();
            let r = p.request();
            p.s.write_limit = 1;
            let big = Response {
                status: 200,
                fields: vec![],
                body: vec![7; 190],
            };
            // Body fits on its own, HEADERS plus body do not: nothing is queued.
            let Err((responder, SendError::BufferFull)) =
                r.responder.respond(&mut p.server, &mut p.s, big)
            else {
                panic!("over budget accepted")
            };
            p.s.write_limit = 0;
            p.step();
            crate::observations::sample(
                "p.client.poll event.is none",
                &p.client.poll_event().is_none(),
            );
            let small = Response {
                status: 200,
                fields: vec![],
                body: vec![7; 40],
            };
            let _ = responder.respond(&mut p.server, &mut p.s, small).unwrap();
            let ClientEvent::Response(resp) = p.response() else {
                panic!("one well-formed response")
            };
            crate::observations::pair("resp.stream id", &resp.stream_id, &id);
            crate::observations::pair("resp.body", &resp.body, &vec![7; 40]);
        },
    )
}

/// A client and a raw server with SETTINGS sent; returns the client, its
/// transport, the server transport and the server's control stream.
fn raw_server() -> (ClientConnection, Mem, Mem, u64) {
    let (c, mut s) = pair();
    let client = ClientConnection::new(H3Config::default());
    let ctl = s.raw_open(true);
    let mut w = Vec::new();
    frame::put_varint(&mut w, frame::STREAM_CONTROL);
    Settings::default().encode(&mut w);
    s.write(ctl, &w).unwrap();
    (client, c, s, ctl)
}

#[test]
fn not_modified_keeps_the_representation_length() {
    crate::observations::collect(
        "h3_mem/not_modified_keeps_the_representation_length",
        || {
            let (mut client, mut c, mut s, _) = raw_server();
            let id = client.send_request(&mut c, &get("/cached")).unwrap();
            client.poll(&mut c);
            s.write(
                id,
                &headers(&[(":status", "304"), ("content-length", "100")]),
            )
            .unwrap();
            s.finish(id).unwrap();
            for _ in 0..3 {
                client.poll(&mut c);
            }
            let Some(ClientEvent::Response(resp)) = client.poll_event() else {
                panic!("304 delivered")
            };
            crate::observations::sample("resp.head.status", &resp.head.status);
            crate::observations::sample("resp.body.is empty", &resp.body.is_empty());
            // A 304 that does carry content is malformed.
            let id = client.send_request(&mut c, &get("/cached")).unwrap();
            client.poll(&mut c);
            let mut w = headers(&[(":status", "304"), ("content-length", "1")]);
            frame::write_frame(&mut w, frame::DATA, b"x");
            s.write(id, &w).unwrap();
            s.finish(id).unwrap();
            for _ in 0..3 {
                client.poll(&mut c);
            }
            crate::observations::pair(
                "client.poll event",
                &client.poll_event(),
                &Some(ClientEvent::Failed {
                    stream_id: id,
                    code: Code::MESSAGE_ERROR,
                }),
            );
        },
    )
}

#[test]
fn each_lower_goaway_rejects_newly_excluded_requests() {
    crate::observations::collect(
        "h3_mem/each_lower_goaway_rejects_newly_excluded_requests",
        || {
            let (mut client, mut c, mut s, ctl) = raw_server();
            let first = client.send_request(&mut c, &get("/1")).unwrap();
            let second = client.send_request(&mut c, &get("/2")).unwrap();
            client.poll(&mut c);
            let mut w = Vec::new();
            frame::write_varint_frame(&mut w, frame::GOAWAY, (1 << 62) - 4);
            s.write(ctl, &w).unwrap();
            client.poll(&mut c);
            crate::observations::pair(
                "client.poll event",
                &client.poll_event(),
                &Some(ClientEvent::GoAway((1 << 62) - 4)),
            );
            crate::observations::sample(
                "client.poll event.is none",
                &client.poll_event().is_none(),
            );
            // The final cutoff excludes the second request only.
            let mut w = Vec::new();
            frame::write_varint_frame(&mut w, frame::GOAWAY, second);
            s.write(ctl, &w).unwrap();
            client.poll(&mut c);
            crate::observations::pair(
                "client.poll event 2",
                &client.poll_event(),
                &Some(ClientEvent::GoAway(second)),
            );
            crate::observations::pair(
                "client.poll event 3",
                &client.poll_event(),
                &Some(ClientEvent::Failed {
                    stream_id: second,
                    code: Code::REQUEST_REJECTED,
                }),
            );
            // The same cutoff again changes nothing.
            let mut w = Vec::new();
            frame::write_varint_frame(&mut w, frame::GOAWAY, second);
            s.write(ctl, &w).unwrap();
            client.poll(&mut c);
            crate::observations::sample(
                "client.poll event.is none 2",
                &client.poll_event().is_none(),
            );
            crate::observations::sample("client.error.is none", &client.error().is_none());
            crate::observations::ordering("first", &first, &second);
        },
    )
}
