//! Extended CONNECT (RFC 9220), HTTP Datagrams and capsules (RFC 9297) and
//! WebTransport over HTTP/3 (draft-ietf-webtrans-http3) between this
//! crate's client and server over the in-memory stream pair, with and
//! without QUIC DATAGRAM frames.

pub mod observations;

#[path = "../support/mod.rs"]
mod support;

use support::{Mem, pair};
use vesper_prism_h3::capsule;
use vesper_prism_h3::client::{ClientConnection, ClientEvent, ClientRequest};
use vesper_prism_h3::connection::{
    ConnectRequest, ConnectionError, Event, H3Config, Response, SendError, ServerConnection,
    Session,
};
use vesper_prism_h3::error::Code;
use vesper_prism_h3::frame::{self, Settings};
use vesper_prism_h3::qpack::{Encoder, EncoderConfig, Field};
use vesper_prism_h3::session::{DatagramPath, SessionError, SessionEvent, SessionKind};
use vesper_prism_h3::transport::Transport;

struct Pair {
    client: ClientConnection,
    server: ServerConnection,
    c: Mem,
    s: Mem,
}

impl Pair {
    fn new(datagrams: bool) -> Self {
        Self::with(
            H3Config::default().with_webtransport(4),
            H3Config::default().with_webtransport(4),
            datagrams,
        )
    }
    fn with(ccfg: H3Config, scfg: H3Config, datagrams: bool) -> Self {
        let (mut c, mut s) = pair();
        if datagrams {
            c.max_datagram = Some(1200);
            s.max_datagram = Some(1200);
        }
        let mut p = Self {
            client: ClientConnection::new(ccfg),
            server: ServerConnection::new(scfg),
            c,
            s,
        };
        p.step();
        p
    }
    fn step(&mut self) {
        for _ in 0..4 {
            self.client.poll(&mut self.c);
            self.server.poll(&mut self.s);
        }
    }
    fn server_events(&mut self) -> Vec<Event> {
        self.step();
        std::iter::from_fn(|| self.server.poll_event()).collect()
    }
    fn client_events(&mut self) -> Vec<ClientEvent> {
        self.step();
        std::iter::from_fn(|| self.client.poll_event()).collect()
    }
    fn connect(&mut self, protocol: &str) -> (u64, ConnectRequest) {
        let id = self
            .client
            .open_session(
                &mut self.c,
                &ClientRequest::connect("prism.test", "/wt", protocol),
            )
            .unwrap();
        let mut ev = self.server_events();
        crate::observations::sample("connect.connect events", &ev.len());
        let Some(Event::Connect(c)) = ev.pop() else {
            panic!("{ev:?}")
        };
        crate::observations::pair("connect.connect stream", &c.stream_id, &id);
        (id, *c)
    }
    /// Opens a WebTransport session and returns (session id, obligation).
    fn session(&mut self) -> (u64, Session) {
        let (id, c) = self.connect("webtransport");
        crate::observations::pair("session.session kind", &c.kind, &SessionKind::WebTransport);
        crate::observations::sample("session.protocol", &c.head.protocol.as_deref());
        let session = c
            .responder
            .accept_session(&mut self.server, &mut self.s, Vec::new())
            .unwrap();
        let ev = self.client_events();
        crate::observations::sample(
            "session.session event",
            &matches!(&ev[..], [ClientEvent::SessionEstablished { session_id, head }]
                if *session_id == id && head.status == 200),
        );
        (id, session)
    }
}

fn read_all(
    f: &mut dyn FnMut(&mut [u8]) -> Result<vesper_prism_h3::transport::ReadOutcome, SessionError>,
) -> (Vec<u8>, bool) {
    let mut out = Vec::new();
    let mut buf = [0u8; 7];
    loop {
        let r = f(&mut buf).unwrap();
        out.extend_from_slice(&buf[..r.len]);
        if r.fin {
            return (out, true);
        }
        if r.len == 0 {
            return (out, false);
        }
    }
}

#[test]
fn settings_offer_extended_connect_datagrams_and_webtransport() {
    crate::observations::collect(
        "webtransport_mem/settings_offer_extended_connect_datagrams_and_webtransport",
        || {
            let p = Pair::new(true);
            let peer = p.client.peer_settings().unwrap();
            crate::observations::sample(
                "peer.enable connect protocol",
                &peer.enable_connect_protocol,
            );
            crate::observations::sample("peer.h3 datagram", &peer.h3_datagram);
            crate::observations::sample(
                "peer.webtransport max sessions",
                &peer.webtransport_max_sessions,
            );
            crate::observations::sample("peer.no rfc7540 priorities", &peer.no_rfc7540_priorities);
            // Without QUIC DATAGRAM frames, SETTINGS_H3_DATAGRAM is not sent.
            let p = Pair::new(false);
            crate::observations::sample(
                "p.client.peer settings.h3 datagram",
                &p.client.peer_settings().unwrap().h3_datagram,
            );
            crate::observations::sample(
                "p.server.sent settings.h3 datagram",
                &p.server.sent_settings().h3_datagram,
            );
            crate::observations::sample(
                "p.server.sent settings.enable connect protocol",
                &p.server.sent_settings().enable_connect_protocol,
            );
        },
    )
}

#[test]
fn boolean_settings_other_than_zero_or_one_are_errors() {
    crate::observations::collect(
        "webtransport_mem/boolean_settings_other_than_zero_or_one_are_errors",
        || {
            for id in [
                frame::SETTINGS_ENABLE_CONNECT_PROTOCOL,
                frame::SETTINGS_H3_DATAGRAM,
                0x09,
                frame::SETTINGS_ENABLE_WEBTRANSPORT,
            ] {
                let mut payload = Vec::new();
                frame::put_varint(&mut payload, id);
                frame::put_varint(&mut payload, 2);
                crate::observations::pair(
                    "parse payload",
                    &Settings::parse(&payload),
                    &Err(frame::FrameError::BadSetting(id)),
                );
            }
            // Drafts 07 and 09+ max-sessions identifiers are both understood.
            for id in [
                frame::SETTINGS_WEBTRANSPORT_MAX_SESSIONS_DRAFT07,
                frame::SETTINGS_WT_MAX_SESSIONS,
            ] {
                let mut payload = Vec::new();
                frame::put_varint(&mut payload, id);
                frame::put_varint(&mut payload, 9);
                crate::observations::sample(
                    "parse payload.webtransport max sessions",
                    &Settings::parse(&payload).unwrap().webtransport_max_sessions,
                );
            }
        },
    )
}

#[test]
fn webtransport_streams_and_quic_datagrams_round_trip() {
    crate::observations::collect(
        "webtransport_mem/webtransport_streams_and_quic_datagrams_round_trip",
        || {
            let mut p = Pair::new(true);
            let (sid, session) = p.session();
            crate::observations::pair("id", &session.id(), &sid);

            // Client bidi stream: echo.
            let bidi = p.client.open_stream(&mut p.c, sid, true).unwrap();
            crate::observations::sample(
                "p.client.write stream",
                &p.client
                    .write_stream(&mut p.c, bidi, b"ping over wt")
                    .unwrap(),
            );
            p.client.finish_stream(&mut p.c, bidi).unwrap();
            // Client uni stream.
            let uni = p.client.open_stream(&mut p.c, sid, false).unwrap();
            p.client.write_stream(&mut p.c, uni, b"one way").unwrap();
            p.client.finish_stream(&mut p.c, uni).unwrap();
            // Datagram.
            crate::observations::pair(
                "p.client.send datagram",
                &p.client.send_datagram(&mut p.c, sid, b"dgram-c").unwrap(),
                &DatagramPath::Quic,
            );

            let ev = p.server_events();
            let mut seen_bidi = false;
            let mut seen_uni = false;
            let mut seen_dgram = false;
            for e in ev {
                match e {
                    Event::Session(SessionEvent::Stream {
                        session,
                        stream_id,
                        bidi: true,
                    }) if session == sid && stream_id == bidi => seen_bidi = true,
                    Event::Session(SessionEvent::Stream {
                        session,
                        stream_id,
                        bidi: false,
                    }) if session == sid && stream_id == uni => seen_uni = true,
                    Event::Session(SessionEvent::Datagram { session, payload })
                        if session == sid && payload == b"dgram-c" =>
                    {
                        seen_dgram = true
                    }
                    e => panic!("unexpected {e:?}"),
                }
            }
            crate::observations::sample(
                "seen bidi seen uni seen dgram",
                &(seen_bidi && seen_uni && seen_dgram),
            );
            crate::observations::pair(
                "p.server.stream session bidi",
                &p.server.stream_session(bidi),
                &Some(sid),
            );
            let (data, fin) = read_all(&mut |b| p.server.read_stream(&mut p.s, bidi, b));
            crate::observations::pair(
                "data fin",
                &(data.as_slice(), fin),
                &(&b"ping over wt"[..], true),
            );
            let (data, fin) = read_all(&mut |b| p.server.read_stream(&mut p.s, uni, b));
            crate::observations::pair(
                "data fin 2",
                &(data.as_slice(), fin),
                &(&b"one way"[..], true),
            );
            p.server.write_stream(&mut p.s, bidi, b"pong").unwrap();
            p.server.finish_stream(&mut p.s, bidi).unwrap();
            // Server-initiated streams and datagrams.
            let sbidi = p.server.open_stream(&mut p.s, &session, true).unwrap();
            p.server
                .write_stream(&mut p.s, sbidi, b"from server")
                .unwrap();
            let suni = p.server.open_stream(&mut p.s, &session, false).unwrap();
            p.server.write_stream(&mut p.s, suni, b"push-ish").unwrap();
            p.server.finish_stream(&mut p.s, suni).unwrap();
            crate::observations::pair(
                "p.server.send datagram",
                &p.server
                    .send_datagram(&mut p.s, &session, b"dgram-s")
                    .unwrap(),
                &DatagramPath::Quic,
            );
            let ev = p.client_events();
            crate::observations::sample(
                "ev.contains",
                &ev.contains(&ClientEvent::Session(SessionEvent::Stream {
                    session: sid,
                    stream_id: sbidi,
                    bidi: true,
                })),
            );
            crate::observations::sample(
                "ev.contains 2",
                &ev.contains(&ClientEvent::Session(SessionEvent::Stream {
                    session: sid,
                    stream_id: suni,
                    bidi: false,
                })),
            );
            crate::observations::sample(
                "ev.contains 3",
                &ev.contains(&ClientEvent::Session(SessionEvent::Datagram {
                    session: sid,
                    payload: b"dgram-s".to_vec(),
                })),
            );
            let (data, fin) = read_all(&mut |b| p.client.read_stream(&mut p.c, bidi, b));
            crate::observations::pair("data fin 3", &(data.as_slice(), fin), &(&b"pong"[..], true));
            let (data, fin) = read_all(&mut |b| p.client.read_stream(&mut p.c, sbidi, b));
            crate::observations::pair(
                "data fin 4",
                &(data.as_slice(), fin),
                &(&b"from server"[..], false),
            );
            let (data, fin) = read_all(&mut |b| p.client.read_stream(&mut p.c, suni, b));
            crate::observations::pair(
                "data fin 5",
                &(data.as_slice(), fin),
                &(&b"push-ish"[..], true),
            );
            p.client.write_stream(&mut p.c, sbidi, b"reply").unwrap();

            // The server closes the session with a code and reason: the client
            // sees it, and the open stream is reset with WT_SESSION_GONE.
            let sent = session
                .close(&mut p.server, &mut p.s, 0x1234, "done here".as_bytes())
                .unwrap();
            crate::observations::pair("sent.stream id", &sent.stream_id, &sid);
            crate::observations::sample("sent.reset", &sent.reset);
            let ev = p.client_events();
            crate::observations::sample(
                "ev.contains 4",
                &ev.contains(&ClientEvent::Session(SessionEvent::Closed {
                    session: sid,
                    code: 0x1234,
                    reason: b"done here".to_vec(),
                    reset: None,
                })),
            );
            crate::observations::pair(
                "p.c.peer reset sbidi",
                &p.c.peer_reset(sbidi),
                &Some(Code::WT_SESSION_GONE.0),
            );
            crate::observations::pair(
                "p.client.write stream 2",
                &p.client.write_stream(&mut p.c, sbidi, b"x"),
                &Err(SessionError::UnknownStream),
            );
            p.step();
            crate::observations::sample("p.server.open requests", &p.server.open_requests());
            crate::observations::sample(
                "p.server.webtransport streams",
                &p.server.webtransport_streams(),
            );
            crate::observations::sample(
                "p.server.error.is none p.client.error.is none",
                &(p.server.error().is_none() && p.client.error().is_none()),
            );
            let st = p.server.session_stats();
            crate::observations::sample(
                "st.sessions st.datagrams received st.datagrams sent",
                &(st.sessions, st.datagrams_received, st.datagrams_sent),
            );
        },
    )
}

#[test]
fn without_quic_datagrams_http_datagrams_use_capsules() {
    crate::observations::collect(
        "webtransport_mem/without_quic_datagrams_http_datagrams_use_capsules",
        || {
            let mut p = Pair::new(false);
            let (sid, session) = p.session();
            crate::observations::pair(
                "p.client.send datagram",
                &p.client
                    .send_datagram(&mut p.c, sid, b"capsule me")
                    .unwrap(),
                &DatagramPath::Capsule,
            );
            let ev = p.server_events();
            crate::observations::sample(
                "ev..Event Session if session sid payload b",
                &matches!(&ev[..],
        [Event::Session(SessionEvent::Datagram { session, payload })]
            if *session == sid && payload == b"capsule me"),
            );
            crate::observations::pair(
                "p.server.send datagram",
                &p.server.send_datagram(&mut p.s, &session, b"back").unwrap(),
                &DatagramPath::Capsule,
            );
            let ev = p.client_events();
            crate::observations::pair(
                "ev",
                &ev,
                &[ClientEvent::Session(SessionEvent::Datagram {
                    session: sid,
                    payload: b"back".to_vec(),
                })],
            );
            // The client closes; the server is told and discharges with close().
            p.client
                .close_session(&mut p.c, sid, 7, b"client bye")
                .unwrap();
            let ev = p.server_events();
            crate::observations::sample(
                "ev..Event Session if session sid reason b",
                &matches!(&ev[..], [Event::Session(SessionEvent::Closed { session, code: 7, reason, reset: None })]
            if *session == sid && reason == b"client bye"),
            );
            let _ = session.close(&mut p.server, &mut p.s, 0, b"").unwrap();
            p.step();
            crate::observations::sample("p.server.open requests", &p.server.open_requests());
            crate::observations::sample("p.client.in flight", &p.client.in_flight());
        },
    )
}

#[test]
fn a_tunnel_protocol_carries_http_datagrams_only() {
    crate::observations::collect(
        "webtransport_mem/a_tunnel_protocol_carries_http_datagrams_only",
        || {
            let mut p = Pair::new(true);
            let (sid, c) = p.connect("connect-udp");
            crate::observations::pair("c.kind", &c.kind, &SessionKind::Tunnel);
            let session = c
                .responder
                .accept_session(
                    &mut p.server,
                    &mut p.s,
                    vec![Field::new("capsule-protocol", "?1")],
                )
                .unwrap();
            let ev = p.client_events();
            crate::observations::sample(
                "ev..ClientEvent SessionEstablished head..if",
                &matches!(&ev[..], [ClientEvent::SessionEstablished { head, .. }]
        if head.fields.iter().any(|f| f.name == b"capsule-protocol")),
            );
            // Context ID 0 then a UDP payload: opaque to HTTP Datagrams.
            p.client.send_datagram(&mut p.c, sid, b"\x00udp").unwrap();
            let ev = p.server_events();
            crate::observations::sample(
                "ev..Event Session if payload b x00udp",
                &matches!(&ev[..],
        [Event::Session(SessionEvent::Datagram { payload, .. })] if payload == b"\x00udp"),
            );
            // No WebTransport streams in a tunnel.
            crate::observations::pair(
                "p.server.open stream",
                &p.server.open_stream(&mut p.s, &session, true),
                &Err(SessionError::NotWebTransport),
            );
            let _ = session.close(&mut p.server, &mut p.s, 0, b"").unwrap();
            let ev = p.client_events();
            crate::observations::sample(
                "ev..ClientEvent Session",
                &matches!(
                    &ev[..],
                    [ClientEvent::Session(SessionEvent::Closed {
                        code: 0,
                        reset: None,
                        ..
                    })]
                ),
            );
        },
    )
}

#[test]
fn streams_before_acceptance_are_held_then_released() {
    crate::observations::collect(
        "webtransport_mem/streams_before_acceptance_are_held_then_released",
        || {
            let mut p = Pair::new(true);
            let (sid, c) = p.connect("webtransport");
            // The client knows nothing yet, so it cannot open streams through the
            // API; a raw peer does it the way a browser racing the response would.
            let early = p.c.raw_open(true);
            let mut w = Vec::new();
            frame::put_varint(&mut w, frame::STREAM_WEBTRANSPORT);
            frame::put_varint(&mut w, sid);
            w.extend_from_slice(b"early bytes");
            p.c.write(early, &w).unwrap();
            p.c.raw_datagram(&[(sid / 4) as u8, b'e']);
            crate::observations::sample("p.server events.is empty", &p.server_events().is_empty());
            let session = c
                .responder
                .accept_session(&mut p.server, &mut p.s, Vec::new())
                .unwrap();
            let ev = p.server_events();
            crate::observations::sample(
                "ev.iter.any e matches e Event Session if stream",
                &ev.iter().any(|e| {
                    matches!(e,
        Event::Session(SessionEvent::Stream { stream_id, bidi: false, .. }) if *stream_id == early)
                }),
            );
            crate::observations::sample(
                "ev.iter.any e matches e Event Session if payload b e",
                &ev.iter().any(|e| {
                    matches!(e,
        Event::Session(SessionEvent::Datagram { payload, .. }) if payload == b"e")
                }),
            );
            let (data, _) = read_all(&mut |b| p.server.read_stream(&mut p.s, early, b));
            crate::observations::pair("data", &data, &b"early bytes");
            let _ = session.close(&mut p.server, &mut p.s, 0, b"").unwrap();
        },
    )
}

#[test]
fn held_stream_bound_and_gone_sessions_are_refused() {
    crate::observations::collect(
        "webtransport_mem/held_stream_bound_and_gone_sessions_are_refused",
        || {
            let mut p = Pair::new(true);
            // Streams naming a session that does not exist yet (stream 400): held
            // up to the bound, then WT_BUFFERED_STREAM_REJECTED.
            let mut ids = Vec::new();
            for _ in 0..17 {
                let id = p.c.raw_open(false);
                let mut w = Vec::new();
                frame::put_varint(&mut w, frame::WEBTRANSPORT_STREAM);
                frame::put_varint(&mut w, 400);
                p.c.write(id, &w).unwrap();
                ids.push(id);
            }
            p.step();
            crate::observations::pair(
                "p.c.stopped ids 16",
                &p.c.stopped(ids[16]),
                &Some(Code::WT_BUFFERED_STREAM_REJECTED.0),
            );
            crate::observations::sample("p.c.stopped ids 0", &p.c.stopped(ids[0]));
            crate::observations::sample(
                "p.server.session stats.streams rejected",
                &p.server.session_stats().streams_rejected,
            );
            // A normal request means its stream is not a session: a stream that
            // names it is refused with WT_SESSION_GONE.
            let req = p
                .client
                .send_request(&mut p.c, &ClientRequest::get("prism.test", "/"))
                .unwrap();
            let ev = p.server_events();
            let Some(Event::Request(r)) = ev.into_iter().next() else {
                panic!()
            };
            let _ = r
                .responder
                .respond(
                    &mut p.server,
                    &mut p.s,
                    Response {
                        status: 204,
                        fields: Vec::new(),
                        body: Vec::new(),
                    },
                )
                .unwrap();
            let late = p.c.raw_open(false);
            let mut w = Vec::new();
            frame::put_varint(&mut w, frame::WEBTRANSPORT_STREAM);
            frame::put_varint(&mut w, req);
            p.c.write(late, &w).unwrap();
            p.step();
            crate::observations::pair(
                "p.c.stopped late",
                &p.c.stopped(late),
                &Some(Code::WT_SESSION_GONE.0),
            );
            // A session ID that is not a client bidi stream ID: H3_ID_ERROR.
            let bad = p.c.raw_open(false);
            let mut w = Vec::new();
            frame::put_varint(&mut w, frame::WEBTRANSPORT_STREAM);
            frame::put_varint(&mut w, 2);
            p.c.write(bad, &w).unwrap();
            p.step();
            crate::observations::pair(
                "p.server.error",
                &p.server.error(),
                &Some(ConnectionError::BadStreamId(2)),
            );
            crate::observations::pair("p.c.peer closed", &p.c.peer_closed(), &Some(Code::ID_ERROR));
        },
    )
}

#[test]
fn a_dropped_session_is_detected_and_ends_the_session() {
    crate::observations::collect(
        "webtransport_mem/a_dropped_session_is_detected_and_ends_the_session",
        || {
            let mut p = Pair::new(true);
            let (sid, session) = p.session();
            let s = p.client.open_stream(&mut p.c, sid, true).unwrap();
            p.client.write_stream(&mut p.c, s, b"x").unwrap();
            p.step();
            drop(session);
            let ev = p.client_events();
            crate::observations::sample(
                "p.server.stats.leaked responders",
                &p.server.stats().leaked_responders,
            );
            crate::observations::pair(
                "p.c.peer reset sid",
                &p.c.peer_reset(sid),
                &Some(Code::INTERNAL_ERROR.0),
            );
            crate::observations::sample(
                "ev.contains",
                &ev.contains(&ClientEvent::Session(SessionEvent::Closed {
                    session: sid,
                    code: 0,
                    reason: Vec::new(),
                    reset: Some(Code::INTERNAL_ERROR.0),
                })),
            );
            // The session's stream was reset too.
            crate::observations::pair(
                "p.c.peer reset s",
                &p.c.peer_reset(s),
                &Some(Code::WT_SESSION_GONE.0),
            );
        },
    )
}

#[test]
fn refusals_and_limits() {
    crate::observations::collect("webtransport_mem/refusals_and_limits", || {
        let mut p = Pair::new(true);
        // Refusing a session with a status: an ordinary response.
        let (sid, c) = p.connect("webtransport");
        let _ = c
            .responder
            .respond(
                &mut p.server,
                &mut p.s,
                Response {
                    status: 403,
                    fields: Vec::new(),
                    body: b"no".to_vec(),
                },
            )
            .unwrap();
        let ev = p.client_events();
        crate::observations::sample(
            "ev..ClientEvent Response r if r.stream id sid r.",
            &matches!(&ev[..], [ClientEvent::Response(r)] if r.stream_id == sid && r.head.status == 403 && r.body == b"no"),
        );
        crate::observations::pair(
            "p.client.open stream",
            &p.client.open_stream(&mut p.c, sid, true),
            &Err(SessionError::NotEstablished),
        );
        p.step();
        crate::observations::sample("p.server.open requests", &p.server.open_requests());

        // accept_session on an ordinary request is refused.
        let mut p = Pair::new(true);
        p.client
            .send_request(&mut p.c, &ClientRequest::get("prism.test", "/"))
            .unwrap();
        let Some(Event::Request(r)) = p.server_events().into_iter().next() else {
            panic!()
        };
        let (responder, e) = r
            .responder
            .accept_session(&mut p.server, &mut p.s, Vec::new())
            .unwrap_err();
        crate::observations::pair("e", &e, &SendError::NotExtendedConnect);
        let _ = responder.reset(&mut p.server, &mut p.s, Code::NO_ERROR);

        // Max sessions (1): a second WebTransport CONNECT is rejected.
        let mut p = Pair::with(
            H3Config::default().with_webtransport(1),
            H3Config::default().with_webtransport(1),
            true,
        );
        let (_, s1) = p.session();
        let second = p
            .client
            .open_session(
                &mut p.c,
                &ClientRequest::connect("prism.test", "/2", "webtransport"),
            )
            .unwrap();
        let ev = p.server_events();
        crate::observations::sample(
            "ev..Event RequestFailed stream id code if",
            &matches!(&ev[..], [Event::RequestFailed { stream_id, code }]
        if *stream_id == second && *code == Code::REQUEST_REJECTED),
        );
        let _ = s1.close(&mut p.server, &mut p.s, 0, b"").unwrap();

        // A bad close reason comes back with the obligation.
        let mut p = Pair::new(true);
        let (_, s) = p.session();
        let (s, e) = s.close(&mut p.server, &mut p.s, 0, &[0xff; 3]).unwrap_err();
        crate::observations::pair("e 2", &e, &SendError::BadCloseReason);
        let (s, e) = s
            .close(&mut p.server, &mut p.s, 0, &[b'a'; 1025])
            .unwrap_err();
        crate::observations::pair("e 3", &e, &SendError::BadCloseReason);
        let _ = s.close(&mut p.server, &mut p.s, 0, b"ok").unwrap();

        // The client refuses to open sessions the server did not offer.
        let mut p = Pair::with(
            H3Config::default().with_webtransport(1),
            H3Config::default(),
            true,
        );
        crate::observations::pair(
            "p.client.open session",
            &p.client.open_session(
                &mut p.c,
                &ClientRequest::connect("prism.test", "/", "webtransport"),
            ),
            &Err(vesper_prism_h3::client::ClientError::Unsupported),
        );
        // ... and before the server's SETTINGS arrive.
        let (mut c, _s) = pair();
        let mut client = ClientConnection::new(H3Config::default().with_webtransport(1));
        crate::observations::pair(
            "client.open session",
            &client.open_session(
                &mut c,
                &ClientRequest::connect("prism.test", "/", "webtransport"),
            ),
            &Err(vesper_prism_h3::client::ClientError::NotReady),
        );
    })
}

#[test]
fn webtransport_application_error_codes_cross_the_wire() {
    crate::observations::collect(
        "webtransport_mem/webtransport_application_error_codes_cross_the_wire",
        || {
            let mut p = Pair::new(true);
            let (sid, session) = p.session();
            let s = p.client.open_stream(&mut p.c, sid, true).unwrap();
            p.client.write_stream(&mut p.c, s, b"abc").unwrap();
            p.step();
            p.client.reset_stream(&mut p.c, s, 7).unwrap();
            p.server_events();
            // Bytes the server already held are still delivered; then the reset.
            let r = p.server.read_stream(&mut p.s, s, &mut [0; 8]).unwrap();
            crate::observations::sample("r.len", &r.len);
            crate::observations::pair(
                "p.server.read stream",
                &p.server.read_stream(&mut p.s, s, &mut [0; 8]),
                &Err(SessionError::StreamReset(Code::webtransport(7).0)),
            );
            crate::observations::sample(
                "Code.webtransport code",
                &Code(Code::webtransport(7).0).webtransport_code(),
            );
            // STOP_SENDING from the server: the client's next write fails.
            let s2 = p.client.open_stream(&mut p.c, sid, true).unwrap();
            p.client.write_stream(&mut p.c, s2, b"abc").unwrap();
            p.server_events();
            p.server.stop_stream(&mut p.s, s2, 9).unwrap();
            crate::observations::pair(
                "p.client.write stream",
                &p.client.write_stream(&mut p.c, s2, b"more"),
                &Err(SessionError::StreamReset(Code::webtransport(9).0)),
            );
            let _ = session.close(&mut p.server, &mut p.s, 0, b"").unwrap();
        },
    )
}

/// A raw client: its control stream and a request with arbitrary fields.
fn raw_connect(p: &mut Pair, fields: &[(&str, &str)]) -> u64 {
    let mut enc = Encoder::new(EncoderConfig::default());
    let list: Vec<Field> = fields.iter().map(|(n, v)| Field::new(*n, *v)).collect();
    let block = enc.encode(0, &list);
    let mut w = Vec::new();
    frame::write_frame(&mut w, frame::HEADERS, &block);
    let id = p.c.raw_open(false);
    p.c.write(id, &w).unwrap();
    id
}

#[test]
fn malformed_datagrams_and_capsules() {
    crate::observations::collect("webtransport_mem/malformed_datagrams_and_capsules", || {
        // A quarter stream ID past the stream ID space: H3_DATAGRAM_ERROR.
        let mut p = Pair::new(true);
        let mut d = Vec::new();
        frame::put_varint(&mut d, 1 << 60);
        p.c.raw_datagram(&d);
        p.step();
        crate::observations::pair(
            "p.server.error",
            &p.server.error(),
            &Some(ConnectionError::Datagram),
        );
        crate::observations::pair(
            "p.c.peer closed",
            &p.c.peer_closed(),
            &Some(Code::DATAGRAM_ERROR),
        );

        // A datagram when we never offered HTTP Datagrams.
        let mut p = Pair::with(H3Config::default(), H3Config::default(), true);
        p.c.raw_datagram(&[0, 1, 2]);
        p.step();
        crate::observations::pair(
            "p.server.error 2",
            &p.server.error(),
            &Some(ConnectionError::Datagram),
        );

        // A datagram for no session is dropped and counted.
        let mut p = Pair::new(true);
        p.c.raw_datagram(&[9, 1]);
        p.step();
        crate::observations::sample("p.server.error.is none", &p.server.error().is_none());
        crate::observations::sample(
            "p.server.session stats.datagrams dropped",
            &p.server.session_stats().datagrams_dropped,
        );

        // An oversized DATAGRAM capsule on an established session: the stream
        // is reset with H3_DATAGRAM_ERROR and the session ends.
        let mut p = Pair::new(true);
        let (sid, session) = p.session();
        let mut c = Vec::new();
        frame::put_varint(&mut c, capsule::DATAGRAM);
        frame::put_varint(&mut c, 1 << 20);
        let mut w = Vec::new();
        frame::write_frame(&mut w, frame::DATA, &c);
        p.c.write(sid, &w).unwrap();
        let ev = p.server_events();
        crate::observations::sample(
            "ev.iter.any e matches e Event RequestFailed code.",
            &ev.iter().any(
                |e| matches!(e, Event::RequestFailed { code, .. } if *code == Code::DATAGRAM_ERROR),
            ),
        );
        crate::observations::sample("ev.iter.any e matches e Event Session if c Code DA", &ev.iter().any(|e| matches!(e, Event::Session(SessionEvent::Closed { reset: Some(c), .. }) if *c == Code::DATAGRAM_ERROR.0)));
        crate::observations::pair(
            "p.c.peer reset sid",
            &p.c.peer_reset(sid),
            &Some(Code::DATAGRAM_ERROR.0),
        );
        // The obligation is still discharged by close().
        let sent = session.close(&mut p.server, &mut p.s, 0, b"").unwrap();
        crate::observations::sample("sent.reset.is some", &sent.reset.is_some());

        // :protocol without our SETTINGS_ENABLE_CONNECT_PROTOCOL: malformed.
        let mut p = Pair::with(H3Config::default(), H3Config::default(), false);
        let id = raw_connect(
            &mut p,
            &[
                (":method", "CONNECT"),
                (":protocol", "webtransport"),
                (":scheme", "https"),
                (":authority", "a"),
                (":path", "/"),
            ],
        );
        p.step();
        crate::observations::pair(
            "p.c.peer reset id",
            &p.c.peer_reset(id),
            &Some(Code::MESSAGE_ERROR.0),
        );
        // :protocol on GET is malformed even when enabled.
        let mut p = Pair::new(false);
        let id = raw_connect(
            &mut p,
            &[
                (":method", "GET"),
                (":protocol", "webtransport"),
                (":scheme", "https"),
                (":authority", "a"),
                (":path", "/"),
            ],
        );
        p.step();
        crate::observations::pair(
            "p.c.peer reset id 2",
            &p.c.peer_reset(id),
            &Some(Code::MESSAGE_ERROR.0),
        );
    })
}

#[test]
fn drain_and_unknown_capsules() {
    crate::observations::collect("webtransport_mem/drain_and_unknown_capsules", || {
        let mut p = Pair::new(true);
        let (sid, session) = p.session();
        let mut c = Vec::new();
        capsule::write_capsule(&mut c, 0x4242, b"skip me");
        capsule::write_capsule(&mut c, capsule::DRAIN_WEBTRANSPORT_SESSION, b"");
        // Split one capsule stream over two DATA frames.
        let (a, b) = c.split_at(5);
        let mut w = Vec::new();
        frame::write_frame(&mut w, frame::DATA, a);
        frame::write_frame(&mut w, frame::DATA, b);
        p.c.write(sid, &w).unwrap();
        let ev = p.server_events();
        crate::observations::sample(
            "ev..Event Session if session sid",
            &matches!(&ev[..],
        [Event::Session(SessionEvent::Draining { session })] if *session == sid),
        );
        // A FIN on the CONNECT stream ends the session (code 0).
        p.c.finish(sid).unwrap();
        let ev = p.server_events();
        crate::observations::sample(
            "ev..Event Session",
            &matches!(
                &ev[..],
                [Event::Session(SessionEvent::Closed {
                    code: 0,
                    reset: None,
                    ..
                })]
            ),
        );
        let _ = session.close(&mut p.server, &mut p.s, 0, b"").unwrap();
        p.step();
        crate::observations::sample("p.server.open requests", &p.server.open_requests());
    })
}

/// Writes everything to a raw stream of the in-memory transport.
fn write_all(m: &mut Mem, id: u64, mut data: &[u8]) {
    while !data.is_empty() {
        let n = m.write(id, data).unwrap();
        crate::observations::ordering("write_all.bytes written", &n, &0);
        if n == 0 {
            return;
        }
        data = &data[n..];
    }
}

#[test]
fn large_and_finished_unidirectional_streams_arrive_whole() {
    crate::observations::collect(
        "webtransport_mem/large_and_finished_unidirectional_streams_arrive_whole",
        || {
            let mut p = Pair::new(true);
            let (sid, session) = p.session();
            // A payload larger than the connection's read buffer, and a tiny
            // stream whose FIN arrives in the same read as its header.
            let big: Vec<u8> = (0..40_000u32).map(|i| i as u8).collect();
            let mut ids = Vec::new();
            for payload in [&big[..], b"hi"] {
                let id = p.c.raw_open(true);
                let mut w = Vec::new();
                frame::put_varint(&mut w, frame::STREAM_WEBTRANSPORT);
                frame::put_varint(&mut w, sid);
                w.extend_from_slice(payload);
                write_all(&mut p.c, id, &w);
                p.c.finish(id).unwrap();
                ids.push(id);
            }
            let ev = p.server_events();
            for id in &ids {
                crate::observations::sample(
                    "stream event",
                    &ev.iter().any(|e| {
                        matches!(e,
            Event::Session(SessionEvent::Stream { stream_id, bidi: false, .. }) if stream_id == id)
                    }),
                );
            }
            for (id, want) in ids.iter().zip([&big[..], b"hi"]) {
                let (data, fin) = read_all(&mut |b| p.server.read_stream(&mut p.s, *id, b));
                crate::observations::pair("stream length", &data.len(), &want.len());
                crate::observations::bytes("stream data", &data, want);
                crate::observations::sample("FIN", &fin);
            }
            let _ = session.close(&mut p.server, &mut p.s, 0, b"").unwrap();
        },
    )
}

#[test]
fn an_early_stream_racing_its_connect_in_one_poll_is_held() {
    crate::observations::collect(
        "webtransport_mem/an_early_stream_racing_its_connect_in_one_poll_is_held",
        || {
            let mut p = Pair::new(true);
            let sid = p
                .client
                .open_session(
                    &mut p.c,
                    &ClientRequest::connect("prism.test", "/wt", "webtransport"),
                )
                .unwrap();
            // Before the server polls: a stream naming the CONNECT stream.
            let early = p.c.raw_open(true);
            let mut w = Vec::new();
            frame::put_varint(&mut w, frame::STREAM_WEBTRANSPORT);
            frame::put_varint(&mut w, sid);
            w.extend_from_slice(b"race");
            p.c.write(early, &w).unwrap();
            let ev = p.server_events();
            let Some(Event::Connect(c)) = ev.into_iter().next() else {
                panic!()
            };
            crate::observations::sample("p.c.stopped early", &p.c.stopped(early));
            let session = c
                .responder
                .accept_session(&mut p.server, &mut p.s, Vec::new())
                .unwrap();
            let ev = p.server_events();
            crate::observations::sample(
                "ev.iter.any e matches e Event Session if stream",
                &ev.iter().any(|e| {
                    matches!(e,
        Event::Session(SessionEvent::Stream { stream_id, .. }) if *stream_id == early)
                }),
            );
            let (data, _) = read_all(&mut |b| p.server.read_stream(&mut p.s, early, b));
            crate::observations::pair("data", &data, &b"race");
            let _ = session.close(&mut p.server, &mut p.s, 0, b"").unwrap();
        },
    )
}

#[test]
fn a_burst_of_server_streams_does_not_close_the_connection() {
    crate::observations::collect(
        "webtransport_mem/a_burst_of_server_streams_does_not_close_the_connection",
        || {
            let mut p = Pair::new(true);
            let (sid, session) = p.session();
            let mut ids = Vec::new();
            for _ in 0..20 {
                let id = p.server.open_stream(&mut p.s, &session, true).unwrap();
                p.server.write_stream(&mut p.s, id, b"x").unwrap();
                ids.push(id);
            }
            let ev = p.client_events();
            crate::observations::sample("p.client.error", &p.client.error());
            let opened = ev
                .iter()
                .filter(|e| {
                    matches!(e,
            ClientEvent::Session(SessionEvent::Stream { session, .. }) if *session == sid)
                })
                .count();
            crate::observations::pair("opened", &opened, &ids.len());
            let _ = session.close(&mut p.server, &mut p.s, 0, b"").unwrap();
        },
    )
}

#[test]
fn a_truncated_capsule_at_the_servers_fin_is_an_error() {
    crate::observations::collect(
        "webtransport_mem/a_truncated_capsule_at_the_servers_fin_is_an_error",
        || {
            let mut p = Pair::new(false);
            let (sid, session) = p.session();
            // DATAGRAM capsule declaring 4 bytes with 2, in a whole DATA frame,
            // then FIN: written raw, as a misbehaving server would.
            let mut c = Vec::new();
            frame::put_varint(&mut c, 0x00);
            frame::put_varint(&mut c, 4);
            c.extend_from_slice(b"ab");
            let mut f = Vec::new();
            frame::write_frame(&mut f, frame::DATA, &c);
            p.s.write(sid, &f).unwrap();
            p.s.finish(sid).unwrap();
            let ev = p.client_events();
            crate::observations::sample(
                "ev.iter.any e matches e ClientEvent Session if",
                &ev.iter().any(|e| {
                    matches!(e,
            ClientEvent::Session(SessionEvent::Closed { session, reset: Some(code), .. })
                if *session == sid && *code == Code::MESSAGE_ERROR.0)
                }),
            );
            // The server-side obligation is moot: the stream was ended raw.
            std::mem::forget(session);
        },
    )
}

#[test]
fn a_bad_close_reason_leaves_the_client_session_closable() {
    crate::observations::collect(
        "webtransport_mem/a_bad_close_reason_leaves_the_client_session_closable",
        || {
            let mut p = Pair::new(true);
            let (sid, session) = p.session();
            crate::observations::pair(
                "p.client.close session",
                &p.client.close_session(&mut p.c, sid, 1, &[0xff]),
                &Err(SessionError::BadReason),
            );
            p.client.close_session(&mut p.c, sid, 1, b"bye").unwrap();
            let ev = p.server_events();
            crate::observations::sample(
                "ev.iter.any e matches e Event Session if session",
                &ev.iter().any(|e| {
                    matches!(e,
            Event::Session(SessionEvent::Closed { session, code: 1, reason, .. })
                if *session == sid && reason == b"bye")
                }),
            );
            let _ = session.close(&mut p.server, &mut p.s, 0, b"").unwrap();
        },
    )
}

#[test]
fn stream_headers_wire_encoding() {
    crate::observations::collect("webtransport_mem/stream_headers_wire_encoding", || {
        let mut p = Pair::new(true);
        let (sid0, sess0) = p.session();
        crate::observations::sample("sid0", &sid0);
        let (sid4, sess4) = p.session();
        crate::observations::sample("sid4", &sid4);

        let bidi = p.client.open_stream(&mut p.c, sid0, true).unwrap();
        let mut buf = [0u8; 16];
        let r = p.s.read(bidi, &mut buf).unwrap();
        crate::observations::sample("buf..r.len", &&buf[..r.len]);

        let uni = p.client.open_stream(&mut p.c, sid4, false).unwrap();
        let r = p.s.read(uni, &mut buf).unwrap();
        crate::observations::sample("buf..r.len 2", &&buf[..r.len]);

        let _ = sess0.close(&mut p.server, &mut p.s, 0, b"").unwrap();
        let _ = sess4.close(&mut p.server, &mut p.s, 0, b"").unwrap();
    })
}
