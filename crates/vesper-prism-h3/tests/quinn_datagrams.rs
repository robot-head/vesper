//! HTTP/3, WebTransport and HTTP Datagrams over quinn-proto 0.11.13, an
//! independent QUIC implementation that has QUIC DATAGRAM frames
//! (RFC 9221), joined by an in-memory link. Both quinn-proto endpoints run
//! this crate's HTTP/3 client and server through a [`Transport`] adapter,
//! so SETTINGS_H3_DATAGRAM is negotiated and datagrams travel as real QUIC
//! DATAGRAM frames prefixed by the quarter stream ID (RFC 9297 §2.1).

use std::net::SocketAddr;
use std::sync::Arc;
use std::time::{Duration, Instant};

use bytes::{Bytes, BytesMut};
use quinn_proto::crypto::rustls::{QuicClientConfig, QuicServerConfig};
use quinn_proto::{
    ClientConfig, Connection, ConnectionHandle, DatagramEvent, Dir, Endpoint, ReadError,
    ReadableError, ServerConfig, StreamId, TransportConfig, VarInt, WriteError,
};
use vesper_prism_h3::client::{ClientConnection, ClientEvent, ClientRequest};
use vesper_prism_h3::connection::{Event, H3Config, Response, ServerConnection};
use vesper_prism_h3::error::Code;
use vesper_prism_h3::session::{DatagramPath, SessionEvent};
use vesper_prism_h3::transport::{ReadOutcome, Transport, TransportError};
use vesper_warp::handshake::tls::FixedTime;
use vesper_warp::handshake::tls::rustls;
use vesper_warp::handshake::tls::rustls::RootCertStore;
use vesper_warp::handshake::tls::rustls::pki_types::{
    CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer, UnixTime,
};

const TEST_CA: &[u8] = include_bytes!("fixtures/test-ca.der");
const SERVER_CERT: &[u8] = include_bytes!("fixtures/server.der");
const SERVER_KEY: &[u8] = include_bytes!("fixtures/server.key.der");
const NOW_SECS: u64 = 1_893_456_000;

fn provider() -> Arc<rustls::crypto::CryptoProvider> {
    Arc::new(rustls::crypto::aws_lc_rs::default_provider())
}

fn transport_config() -> Arc<TransportConfig> {
    let mut t = TransportConfig::default();
    t.mtu_discovery_config(None);
    Arc::new(t)
}

fn server_config() -> Arc<ServerConfig> {
    server_config_with(provider(), SERVER_CERT, SERVER_KEY, false)
}

fn server_config_with(
    crypto: Arc<rustls::crypto::CryptoProvider>,
    cert: &[u8],
    key: &[u8],
    zero_rtt: bool,
) -> Arc<ServerConfig> {
    let mut tls = rustls::ServerConfig::builder_with_provider(crypto)
        .with_protocol_versions(&[&rustls::version::TLS13])
        .unwrap()
        .with_no_client_auth()
        .with_single_cert(
            vec![CertificateDer::from(cert.to_vec())],
            PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(key.to_vec())),
        )
        .unwrap();
    tls.alpn_protocols = vec![b"h3".to_vec()];
    if zero_rtt {
        tls.max_early_data_size = u32::MAX;
    }
    let mut cfg = ServerConfig::with_crypto(Arc::new(QuicServerConfig::try_from(tls).unwrap()));
    cfg.transport_config(transport_config());
    Arc::new(cfg)
}

fn client_config() -> ClientConfig {
    let mut roots = RootCertStore::empty();
    roots.add(CertificateDer::from(TEST_CA.to_vec())).unwrap();
    let time = Arc::new(FixedTime(UnixTime::since_unix_epoch(Duration::from_secs(
        NOW_SECS,
    ))));
    let mut tls = rustls::ClientConfig::builder_with_details(provider(), time)
        .with_protocol_versions(&[&rustls::version::TLS13])
        .unwrap()
        .with_root_certificates(roots)
        .with_no_client_auth();
    tls.alpn_protocols = vec![b"h3".to_vec()];
    let mut cfg = ClientConfig::new(Arc::new(QuicClientConfig::try_from(Arc::new(tls)).unwrap()));
    cfg.transport_config(transport_config());
    cfg
}

/// A fixed stateless-reset key (no cryptographic strength needed here).
struct ResetKey;
impl quinn_proto::crypto::HmacKey for ResetKey {
    fn sign(&self, data: &[u8], out: &mut [u8]) {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        for (i, o) in out.iter_mut().enumerate() {
            for b in data {
                h = (h ^ u64::from(*b)).wrapping_mul(0x100_0000_01b3);
            }
            h ^= i as u64;
            *o = (h >> 24) as u8;
        }
    }
    fn signature_len(&self) -> usize {
        32
    }
    fn verify(&self, data: &[u8], sig: &[u8]) -> Result<(), quinn_proto::crypto::CryptoError> {
        let mut want = [0u8; 32];
        self.sign(data, &mut want);
        if sig == want {
            Ok(())
        } else {
            Err(quinn_proto::crypto::CryptoError)
        }
    }
}

fn endpoint(server: Option<Arc<ServerConfig>>) -> Endpoint {
    let config = quinn_proto::EndpointConfig::new(Arc::new(ResetKey));
    Endpoint::new(Arc::new(config), server, false, Some([9; 32]))
}

struct Peer {
    ep: Endpoint,
    conn: Option<(ConnectionHandle, Connection)>,
    out: Vec<Vec<u8>>,
    buf: Vec<u8>,
}

impl Peer {
    fn recv(&mut self, at: Instant, from: SocketAddr, d: &[u8]) {
        self.buf.clear();
        match self
            .ep
            .handle(at, from, None, None, BytesMut::from(d), &mut self.buf)
        {
            Some(DatagramEvent::NewConnection(incoming)) => {
                let c = self.ep.accept(incoming, at, &mut self.buf, None).unwrap();
                self.conn = Some(c);
            }
            Some(DatagramEvent::ConnectionEvent(ch, ev)) => {
                if let Some((h, c)) = self.conn.as_mut()
                    && *h == ch
                {
                    c.handle_event(ev);
                }
            }
            Some(DatagramEvent::Response(t)) => self.out.push(self.buf[..t.size].to_vec()),
            None => {}
        }
    }

    fn drive(&mut self, at: Instant) {
        let Some((ch, c)) = self.conn.as_mut() else {
            return;
        };
        if c.poll_timeout().is_some_and(|t| t <= at) {
            c.handle_timeout(at);
        }
        while let Some(ev) = c.poll_endpoint_events() {
            if let Some(back) = self.ep.handle_event(*ch, ev) {
                c.handle_event(back);
            }
        }
        while c.poll().is_some() {}
        loop {
            self.buf.clear();
            let Some(t) = c.poll_transmit(at, 1, &mut self.buf) else {
                break;
            };
            self.out.push(self.buf[..t.size].to_vec());
        }
    }
}

/// [`Transport`] over one quinn-proto connection.
struct QuinnTransport<'a> {
    conn: &'a mut Connection,
    now: Instant,
}

fn sid(id: u64) -> StreamId {
    StreamId::from(VarInt::from_u64(id).expect("stream id"))
}

impl Transport for QuinnTransport<'_> {
    fn open_uni(&mut self) -> Result<u64, TransportError> {
        self.conn
            .streams()
            .open(Dir::Uni)
            .map(u64::from)
            .ok_or(TransportError::NotReady)
    }
    fn open_bidi(&mut self) -> Result<u64, TransportError> {
        self.conn
            .streams()
            .open(Dir::Bi)
            .map(u64::from)
            .ok_or(TransportError::NotReady)
    }
    fn write(&mut self, id: u64, data: &[u8]) -> Result<usize, TransportError> {
        match self.conn.send_stream(sid(id)).write(data) {
            Ok(n) => Ok(n),
            Err(WriteError::Blocked) => Ok(0),
            Err(WriteError::Stopped(code)) => Err(TransportError::Reset(code.into_inner())),
            Err(WriteError::ClosedStream) => Err(TransportError::UnknownStream),
        }
    }
    fn finish(&mut self, id: u64) -> Result<(), TransportError> {
        let _ = self.conn.send_stream(sid(id)).finish();
        Ok(())
    }
    fn read(&mut self, id: u64, out: &mut [u8]) -> Result<ReadOutcome, TransportError> {
        if out.is_empty() {
            return Ok(ReadOutcome { len: 0, fin: false });
        }
        let mut stream = self.conn.recv_stream(sid(id));
        let mut chunks = match stream.read(true) {
            Ok(c) => c,
            Err(ReadableError::ClosedStream) => return Err(TransportError::UnknownStream),
            Err(_) => return Err(TransportError::UnknownStream),
        };
        let mut len = 0;
        let mut fin = false;
        let mut reset = None;
        while len < out.len() {
            match chunks.next(out.len() - len) {
                Ok(Some(chunk)) => {
                    out[len..len + chunk.bytes.len()].copy_from_slice(&chunk.bytes);
                    len += chunk.bytes.len();
                }
                Ok(None) => {
                    fin = true;
                    break;
                }
                Err(ReadError::Blocked) => break,
                Err(ReadError::Reset(code)) => {
                    reset = Some(code.into_inner());
                    break;
                }
            }
        }
        let _ = chunks.finalize();
        match reset {
            Some(code) if len == 0 => Err(TransportError::Reset(code)),
            _ => Ok(ReadOutcome { len, fin }),
        }
    }
    fn reset(&mut self, id: u64, code: Code) {
        let _ = self
            .conn
            .send_stream(sid(id))
            .reset(VarInt::from_u64(code.0).unwrap());
    }
    fn stop_sending(&mut self, id: u64, code: Code) {
        let _ = self
            .conn
            .recv_stream(sid(id))
            .stop(VarInt::from_u64(code.0).unwrap());
    }
    fn accept(&mut self) -> Option<u64> {
        let mut s = self.conn.streams();
        s.accept(Dir::Uni)
            .or_else(|| s.accept(Dir::Bi))
            .map(u64::from)
    }
    fn close(&mut self, code: Code) {
        self.conn
            .close(self.now, VarInt::from_u64(code.0).unwrap(), Bytes::new());
    }
    fn max_datagram_size(&mut self) -> Option<usize> {
        self.conn.datagrams().max_size()
    }
    fn send_datagram(&mut self, data: &[u8]) -> Result<(), TransportError> {
        match self.conn.datagrams().max_size() {
            None => return Err(TransportError::Unsupported),
            Some(m) if data.len() > m => return Err(TransportError::TooLarge),
            Some(_) => {}
        }
        self.conn
            .datagrams()
            .send(Bytes::copy_from_slice(data), true)
            .map_err(|_| TransportError::Unsupported)
    }
    fn recv_datagram(&mut self) -> Option<Vec<u8>> {
        self.conn.datagrams().recv().map(|b| b.to_vec())
    }
}

struct Net {
    client: Peer,
    server: Peer,
    h3c: ClientConnection,
    h3s: ServerConnection,
    base: Instant,
    now: Duration,
}

const C_ADDR: &str = "198.51.100.7:50000";
const S_ADDR: &str = "192.0.2.1:443";

macro_rules! ct {
    ($n:expr) => {
        &mut QuinnTransport {
            conn: &mut $n.client.conn.as_mut().unwrap().1,
            now: $n.base + $n.now,
        }
    };
}
macro_rules! st {
    ($n:expr) => {
        &mut QuinnTransport {
            conn: &mut $n.server.conn.as_mut().unwrap().1,
            now: $n.base + $n.now,
        }
    };
}

impl Net {
    fn new(cfg: H3Config) -> Self {
        let base = Instant::now();
        let mut client = Peer {
            ep: endpoint(None),
            conn: None,
            out: Vec::new(),
            buf: Vec::new(),
        };
        let c = client
            .ep
            .connect(base, client_config(), S_ADDR.parse().unwrap(), "warp.test")
            .unwrap();
        client.conn = Some(c);
        let mut n = Self {
            client,
            server: Peer {
                ep: endpoint(Some(server_config())),
                conn: None,
                out: Vec::new(),
                buf: Vec::new(),
            },
            h3c: ClientConnection::new(cfg),
            h3s: ServerConnection::new(cfg),
            base,
            now: Duration::ZERO,
        };
        for _ in 0..500 {
            n.step();
            if n.h3c.peer_settings().is_some() && n.h3s.peer_settings().is_some() {
                return n;
            }
        }
        panic!("no HTTP/3 over quinn-proto");
    }

    fn step(&mut self) {
        let at = self.base + self.now;
        let handshaking = |p: &Peer| p.conn.as_ref().is_none_or(|(_, c)| c.is_handshaking());
        if !handshaking(&self.server) {
            self.h3s.poll(st!(self));
        }
        if !handshaking(&self.client) {
            self.h3c.poll(ct!(self));
        }
        self.client.drive(at);
        for d in std::mem::take(&mut self.client.out) {
            self.server.recv(at, C_ADDR.parse().unwrap(), &d);
        }
        self.server.drive(at);
        for d in std::mem::take(&mut self.server.out) {
            self.client.recv(at, S_ADDR.parse().unwrap(), &d);
        }
        self.now += Duration::from_millis(1);
    }

    fn server_events(&mut self, steps: usize) -> Vec<Event> {
        let mut out = Vec::new();
        for _ in 0..steps {
            self.step();
            out.extend(std::iter::from_fn(|| self.h3s.poll_event()));
        }
        out
    }

    fn client_events(&mut self, steps: usize) -> Vec<ClientEvent> {
        let mut out = Vec::new();
        for _ in 0..steps {
            self.step();
            out.extend(std::iter::from_fn(|| self.h3c.poll_event()));
        }
        out
    }
}

#[test]
fn http3_requests_over_quinn_proto() {
    let mut n = Net::new(H3Config::default());
    let id = n
        .h3c
        .send_request(ct!(n), &ClientRequest::get("warp.test", "/q"))
        .unwrap();
    let ev = n.server_events(20);
    let Some(Event::Request(r)) = ev.into_iter().next() else {
        panic!()
    };
    assert_eq!(r.head.path, "/q");
    let _ = r
        .responder
        .respond(
            &mut n.h3s,
            st!(n),
            Response {
                status: 200,
                fields: Vec::new(),
                body: vec![7; 50_000],
            },
        )
        .unwrap();
    let ev = n.client_events(200);
    assert!(
        matches!(&ev[..], [ClientEvent::Response(r)] if r.stream_id == id && r.body == vec![7; 50_000])
    );
}

#[test]
fn webtransport_datagrams_travel_in_quic_datagram_frames() {
    let mut n = Net::new(H3Config::default().with_webtransport(2));
    assert!(n.h3s.sent_settings().h3_datagram);
    assert!(n.h3c.peer_settings().unwrap().h3_datagram);
    let sid = n
        .h3c
        .open_session(
            ct!(n),
            &ClientRequest::connect("warp.test", "/wt", "webtransport"),
        )
        .unwrap();
    let Some(Event::Connect(c)) = n.server_events(20).into_iter().next() else {
        panic!()
    };
    let session = c
        .responder
        .accept_session(&mut n.h3s, st!(n), Vec::new())
        .unwrap();
    let ev = n.client_events(20);
    assert!(matches!(&ev[..], [ClientEvent::SessionEstablished { .. }]));
    let before = n.client.conn.as_ref().unwrap().1.stats().frame_tx.datagram;
    for i in 0..20u8 {
        assert_eq!(
            n.h3c.send_datagram(ct!(n), sid, &[i; 100]).unwrap(),
            DatagramPath::Quic
        );
    }
    let ev = n.server_events(30);
    let got: Vec<Vec<u8>> = ev
        .into_iter()
        .filter_map(|e| match e {
            Event::Session(SessionEvent::Datagram { session, payload }) if session == sid => {
                Some(payload)
            }
            _ => None,
        })
        .collect();
    // No loss on this link: all twenty arrive, in QUIC DATAGRAM frames.
    assert_eq!(got.len(), 20);
    let sent = n.client.conn.as_ref().unwrap().1.stats().frame_tx.datagram - before;
    assert_eq!(sent, 20);
    // Too large for one datagram frame: refused, not truncated.
    assert_eq!(
        n.h3c.send_datagram(ct!(n), sid, &[0; 1500]),
        Err(vesper_prism_h3::session::SessionError::TooLarge)
    );
    // Streams work on the same connection.
    let s = n.h3c.open_stream(ct!(n), sid, true).unwrap();
    n.h3c.write_stream(ct!(n), s, b"stream bytes").unwrap();
    n.h3c.finish_stream(ct!(n), s).unwrap();
    let ev = n.server_events(20);
    assert!(ev.iter().any(|e| matches!(e,
        Event::Session(SessionEvent::Stream { stream_id, .. }) if *stream_id == s)));
    let mut buf = [0u8; 64];
    let mut got = Vec::new();
    for _ in 0..10 {
        let r = n.h3s.read_stream(st!(n), s, &mut buf).unwrap();
        got.extend_from_slice(&buf[..r.len]);
        if r.fin {
            break;
        }
        n.step();
    }
    assert_eq!(got, b"stream bytes");
    n.h3s
        .send_datagram(st!(n), &session, b"server dgram")
        .unwrap();
    let ev = n.client_events(20);
    assert!(ev.contains(&ClientEvent::Session(SessionEvent::Datagram {
        session: sid,
        payload: b"server dgram".to_vec()
    })));
    let _ = session.close(&mut n.h3s, st!(n), 3, b"bye").unwrap();
    let ev = n.client_events(20);
    assert!(ev.contains(&ClientEvent::Session(SessionEvent::Closed {
        session: sid,
        code: 3,
        reason: b"bye".to_vec(),
        reset: None
    })));
    assert!(n.h3s.error().is_none() && n.h3c.error().is_none());
}

#[cfg(feature = "vesper-endpoint")]
#[path = "support/wire.rs"]
mod wire;

#[cfg(feature = "vesper-endpoint")]
mod interop {
    use super::*;
    use vesper_prism_h3::endpoint::{
        Cipher, ClientHandshake, ConnectionPhase, ScheduledTransport, SessionTicket, binding as tls,
    };
    use wire::{ALPN, CLIENT, HISTORY, MS, MTU, NAME, ORIGINAL, PKT_QUEUE, RTT_NS, Wire};

    const ISSUED_MS: u64 = 1_000;
    const RESUME_MS: u64 = ISSUED_MS + 1;
    const POLLS: u64 = 2_000;
    const MIN_LOSS_SIZE: usize = MTU / 2;
    const REQUEST_BYTES: usize = 8_192;
    const RESPONSE_BYTES: usize = 50_000;
    const HOST: &str = "warp.test";
    const PATH: &str = "/quinn";

    struct Link {
        wire: Wire,
        peer: Peer,
        server: bool,
        address: SocketAddr,
        base: Instant,
        now: u64,
        packet: [u8; MTU],
    }

    impl Link {
        fn new(server: bool, config: Option<Arc<ServerConfig>>) -> Self {
            let base = Instant::now();
            let mut peer = Peer {
                ep: endpoint(config),
                conn: None,
                out: vec![],
                buf: vec![],
            };
            let address = if server { S_ADDR } else { C_ADDR }.parse().unwrap();
            if server {
                let mut config = client_config();
                config.initial_dst_cid_provider(Arc::new(|| {
                    quinn_proto::ConnectionId::new(ORIGINAL)
                }));
                peer.conn = Some(peer.ep.connect(base, config, address, HOST).unwrap());
            }
            Self {
                wire: Wire::new(),
                peer,
                server,
                address,
                base,
                now: 0,
                packet: [0; MTU],
            }
        }

        fn tick(&mut self) -> Instant {
            self.now += MS;
            self.base + Duration::from_nanos(self.now)
        }

        fn transmit(&mut self, n: usize, at: Instant) {
            self.wire.transfer(&mut self.packet[..n], !self.server);
            self.peer.recv(at, self.address, &self.packet[..n]);
        }

        fn reject_certificate(&mut self, path: &mut tls::Channel, state: &tls::QuicTls) {
            const BAD_CERTIFICATE: u8 = 42;
            assert_eq!(path.as_ref().progress(), tls::Progress::ChannelFailed);
            assert_eq!(path.as_ref().failure().phase, ConnectionPhase::Closing);
            let len = tls::channel_send(path, state, self.now, &mut self.packet).unwrap();
            assert!(len > 0);
            self.transmit(len as usize, self.base + Duration::from_nanos(self.now));
            let conn = &mut self.peer.conn.as_mut().unwrap().1;
            assert!(conn.is_closed());
            while let Some(event) = conn.poll() {
                if let quinn_proto::Event::ConnectionLost {
                    reason: quinn_proto::ConnectionError::ConnectionClosed(close),
                } = event
                {
                    assert_eq!(
                        close.error_code,
                        quinn_proto::TransportErrorCode::crypto(BAD_CERTIFICATE)
                    );
                    return;
                }
            }
            panic!("missing peer close");
        }

        fn establish(
            &mut self,
            ticket: Option<&mut SessionTicket>,
            expect_retry: bool,
            trust: Option<(&tls::TrustStore, u64)>,
            data: Option<&[u8]>,
        ) -> Result<ScheduledTransport, tls::ChannelVerifyWithStoreError> {
            let mut pending = ClientHandshake::default();
            let source = if self.server { wire::SERVER } else { CLIENT };
            let local = wire::params(source, self.server);
            let cipher = Cipher::Aes128Gcm;
            let mut tls = if self.server {
                tls::channel_listen(cipher)
            } else if let Some(ticket) = ticket {
                if data.is_some() {
                    ticket
                        .resume_early_client(NAME, ALPN, &local, RESUME_MS)
                        .unwrap()
                } else {
                    ticket.resume_client(NAME, ALPN, &local, RESUME_MS).unwrap()
                }
            } else {
                tls::quic_tls_client_with_cipher(cipher, NAME, ALPN, &local, &mut vec![]).unwrap()
            };
            let mut path =
                tls::channel_new(&tls, ORIGINAL, source, MTU as u64, RTT_NS, HISTORY).unwrap();
            if expect_retry {
                tls::channel_bbr(&mut path, wire::MAX_PACING_LEAD_NS, self.now).unwrap();
            }
            if self.server && expect_retry {
                tls::channel_group(&mut path, tls::KeyGroup::Secp384r1).unwrap();
            }
            let mut early = data.map(|bytes| {
                let mut early =
                    tls::early_start(&mut path, &tls, &local, wire::config().slots).unwrap();
                let id = tls::early_open(&mut early, false).unwrap();
                assert_eq!(
                    tls::early_write(&mut early, id, bytes).unwrap(),
                    bytes.len() as u64
                );
                tls::early_finish(&mut early, id).unwrap();
                early
            });
            let mut short = vec![];
            let mut lost_retry_flight = false;
            for _ in 0..POLLS {
                let at = self.tick();
                if tls::channel_deadline(&path) <= self.now {
                    tls::channel_timeout(&mut path, self.now).unwrap();
                }
                for _ in 0..PKT_QUEUE {
                    let n = tls::channel_send(&mut path, &tls, self.now, &mut self.packet).unwrap();
                    if n == 0 {
                        break;
                    }
                    if expect_retry && !lost_retry_flight && path.as_ref().retry_offset() != 0 {
                        lost_retry_flight = true;
                        continue;
                    }
                    self.transmit(n as usize, at);
                }
                if let Some(early) = &mut early {
                    let n = tls::early_send(early, &path, &mut tls, self.now, &mut self.packet)
                        .unwrap();
                    if n > 0 {
                        self.transmit(n as usize, at);
                    }
                }
                self.peer.drive(at);
                for mut d in std::mem::take(&mut self.peer.out) {
                    self.wire.transfer(&mut d, self.server);
                    let end = if self.server {
                        tls::channel_receive(&mut path, &mut tls, &mut d, self.now).unwrap()
                    } else {
                        pending
                            .receive(&mut path, &mut tls, &mut d, self.now)
                            .unwrap()
                    } as usize;
                    // Quinn can coalesce 1-RTT with the final Handshake bytes.
                    if end < d.len() {
                        short.push(d.split_off(end));
                    }
                }
                match path.as_ref().progress() {
                    tls::Progress::AcceptClient => {
                        let mut chain = tls::server_chain_new();
                        assert!(tls::server_chain_add(&mut chain, SERVER_CERT).unwrap());
                        tls::channel_accept(
                            &mut path,
                            &mut tls,
                            ALPN,
                            &local,
                            &chain,
                            tls::ServerSignature::EcdsaP256,
                            SERVER_KEY,
                        )
                        .unwrap();
                    }
                    tls::Progress::VerifyServer => {
                        if let Some((store, now)) = trust {
                            if let Err(e) =
                                tls::channel_verify_with_store(&mut path, &mut tls, store, now)
                            {
                                self.reject_certificate(&mut path, &tls);
                                assert!(
                                    ScheduledTransport::from_channel(
                                        tls,
                                        path,
                                        &local,
                                        &wire::config(),
                                        self.now
                                    )
                                    .is_err()
                                );
                                return Err(e);
                            }
                        } else {
                            tls::channel_verify(&mut path, &mut tls, TEST_CA, NOW_SECS).unwrap();
                        }
                        break;
                    }
                    tls::Progress::ChannelDone => break,
                    tls::Progress::PollHandshake => {}
                    tls::Progress::AttachApplication
                    | tls::Progress::RetryRequested
                    | tls::Progress::RetryReady
                    | tls::Progress::ChannelFailed => unreachable!(),
                }
            }
            assert_eq!(path.as_ref().retry_offset() > 0, expect_retry);
            assert_eq!(lost_retry_flight, expect_retry);
            let mut transport = if let Some(early) = early {
                ScheduledTransport::from_early(tls, path, early, &local, &wire::config(), self.now)
                    .unwrap()
            } else {
                ScheduledTransport::from_channel(tls, path, &local, &wire::config(), self.now)
                    .unwrap()
            };
            for mut d in short {
                transport.receive(&mut d, self.now).unwrap();
            }
            Ok(transport)
        }
    }

    fn request(
        client: &mut ClientConnection,
        t: &mut impl Transport,
        sent: &mut Option<u64>,
    ) -> bool {
        client.poll(t);
        if sent.is_none() && client.peer_settings().is_some() {
            let req = ClientRequest {
                method: "POST".into(),
                body: vec![3; REQUEST_BYTES],
                ..ClientRequest::get(HOST, PATH)
            };
            *sent = Some(client.send_request(t, &req).unwrap());
        }
        if let Some(ClientEvent::Response(r)) = client.poll_event() {
            assert_eq!(Some(r.stream_id), *sent);
            assert_eq!(r.head.status, 200);
            assert_eq!(r.body, vec![7; RESPONSE_BYTES]);
            return true;
        }
        false
    }

    fn respond(server: &mut ServerConnection, t: &mut impl Transport) {
        server.poll(t);
        if let Some(Event::Request(r)) = server.poll_event() {
            assert_eq!(r.head.path, PATH);
            assert_eq!(r.body, vec![3; REQUEST_BYTES]);
            let _ = r
                .responder
                .respond(
                    server,
                    t,
                    Response {
                        status: 200,
                        fields: vec![],
                        body: vec![7; RESPONSE_BYTES],
                    },
                )
                .unwrap();
        }
    }

    fn exchange(
        server: bool,
        config: Option<Arc<ServerConfig>>,
        ticket: Option<&mut SessionTicket>,
        retry: bool,
    ) -> ScheduledTransport {
        let mut link = Link::new(server, config);
        let resumed = ticket.is_some();
        let mut transport = link.establish(ticket, retry, None, None).unwrap();
        assert_eq!(transport.resumed(), resumed);
        let mut client = ClientConnection::new(H3Config::default());
        let mut service = ServerConnection::new(H3Config::default());
        let mut sent = None;
        let mut lost = false;
        let mut dropped_flight = false;
        let mut updated = false;
        for i in 0..POLLS {
            let at = link.tick();
            if transport.deadline() <= link.now {
                transport.timeout(link.now).unwrap();
            }
            let conn = &mut link.peer.conn.as_mut().unwrap().1;
            assert!(!conn.is_closed(), "Quinn closed early");
            let established = !conn.is_handshaking();
            if !updated && established && transport.key_update_permitted() {
                if server {
                    conn.force_key_update();
                    conn.ping();
                } else {
                    transport.initiate_key_update().unwrap();
                    assert!(!transport.key_update_permitted());
                    assert!(transport.initiate_key_update().is_err());
                }
                updated = true;
            }
            let mut quinn = QuinnTransport { conn, now: at };
            let done = if server {
                if transport.ready() {
                    respond(&mut service, &mut transport);
                }
                established && request(&mut client, &mut quinn, &mut sent)
            } else {
                if established {
                    respond(&mut service, &mut quinn);
                }
                transport.ready() && request(&mut client, &mut transport, &mut sent)
            };
            if done {
                assert!(dropped_flight && lost && updated);
                assert_eq!(transport.send_generation(), 1);
                assert_eq!(transport.recv_generation(), 1);
                assert_eq!(transport.bbr(link.now).is_some(), retry);
                if retry {
                    assert!(transport.bbr(link.now).unwrap().delivered > 0);
                }
                return transport;
            }
            for _ in 0..PKT_QUEUE {
                let n = transport.send(link.now, &mut link.packet).unwrap();
                if n == 0 {
                    break;
                }
                // Lose the first Finished or HANDSHAKE_DONE flight.
                if i == 0 {
                    dropped_flight = true;
                } else {
                    link.transmit(n, at);
                }
            }
            link.peer.drive(at);
            for mut d in std::mem::take(&mut link.peer.out) {
                if sent.is_some() && !lost && d.len() >= MIN_LOSS_SIZE {
                    lost = true;
                    continue;
                }
                link.wire.transfer(&mut d, server);
                transport.receive(&mut d, link.now).unwrap();
            }
        }
        panic!(
            "client {:?}, server {:?}, sent {sent:?}",
            client.error(),
            service.error()
        );
    }

    #[test]
    fn client_stream_can_ride_behind_finished_or_wait_for_a_larger_datagram() {
        use vesper_warp::{
            PacketType,
            header::{HeaderParser, ParsedPacket},
        };

        const SMALL: &[u8] = b"authenticated";
        let mut crypto = rustls::crypto::aws_lc_rs::default_provider();
        crypto.kx_groups = vec![rustls::crypto::aws_lc_rs::kx_group::SECP256R1];
        let retry = server_config_with(Arc::new(crypto), SERVER_CERT, SERVER_KEY, false);
        for (bbr, config) in [(false, server_config()), (true, retry)] {
            for data in [SMALL, &[0x3c; MTU]] {
                let mut link = Link::new(false, Some(config.clone()));
                let mut client = link.establish(None, bbr, None, None).unwrap();
                let mut at = link.tick();
                assert!(!client.ready());
                assert_eq!(client.open_bidi(), Err(TransportError::NotReady));
                assert!(client.enable_unconfirmed_writes().unwrap());
                let id = client.open_bidi().unwrap();
                let written = client.write(id, data).unwrap();
                assert!(written > 0);
                client.finish(id).unwrap();
                let next = client.open_bidi().unwrap();
                assert_eq!(client.write(next, SMALL).unwrap(), SMALL.len());
                client.finish(next).unwrap();
                assert_eq!(client.read(id, &mut []), Err(TransportError::NotReady));

                let parser = HeaderParser::new(CLIENT.len()).unwrap();
                let mut coalesced = false;
                let mut paced = false;
                for _ in 0..PKT_QUEUE {
                    let n = client.send(link.now, &mut link.packet).unwrap();
                    if n == 0 {
                        if bbr && !paced {
                            let deadline = client.deadline();
                            assert!(deadline > link.now && deadline - link.now < RTT_NS);
                            link.now = deadline;
                            at = link.base + Duration::from_nanos(link.now);
                            client.timeout(link.now).unwrap();
                            paced = true;
                            continue;
                        }
                        break;
                    }
                    let d = &link.packet[..n];
                    let ParsedPacket::Protected(long) = parser.parse(d).unwrap() else {
                        unreachable!()
                    };
                    if long.packet_end < n {
                        assert_eq!(long.packet_type, PacketType::Handshake);
                        let ParsedPacket::Protected(short) =
                            parser.parse(&d[long.packet_end..]).unwrap()
                        else {
                            unreachable!()
                        };
                        assert_eq!(short.packet_type, PacketType::OneRtt);
                        assert_eq!(long.packet_end + short.packet_end, n);
                        coalesced = true;
                    }
                    link.transmit(n, at);
                }
                assert_eq!(coalesced, data == SMALL);
                assert!(!client.ready());
                let conn = &mut link.peer.conn.as_mut().unwrap().1;
                assert!(!conn.is_handshaking());
                let mut peer = QuinnTransport { conn, now: at };
                assert_eq!(peer.accept(), Some(id));
                let mut buf = [0; MTU];
                let read = peer.read(id, &mut buf).unwrap();
                assert_eq!(&buf[..read.len], &data[..written]);
                assert!(read.fin);
                assert_eq!(peer.accept(), Some(next));
                let second = peer.read(next, &mut buf).unwrap();
                assert_eq!(&buf[..second.len], SMALL);
                assert!(second.fin);
                link.peer.drive(at);
                for mut d in std::mem::take(&mut link.peer.out) {
                    link.wire.transfer(&mut d, false);
                    client.receive(&mut d, link.now).unwrap();
                }
                assert!(client.ready());
                assert!(!client.enable_unconfirmed_writes().unwrap());
                assert_eq!(client.bbr(link.now).is_some(), bbr);
            }
        }
    }

    #[test]
    fn close_before_confirmation_covers_handshake_and_application_keys() {
        use quinn_proto::{ConnectionError, TransportErrorCode};
        use vesper_warp::{
            PacketType,
            header::{HeaderParser, ParsedPacket},
        };

        const FLOW_CONTROL: u64 = 3;
        const STREAM_FRAME: u64 = 8;
        for finished in [false, true] {
            for application in [false, true] {
                let mut link = Link::new(false, Some(server_config()));
                let mut client = link.establish(None, false, None, None).unwrap();
                let at = link.tick();
                if finished {
                    for _ in 0..PKT_QUEUE {
                        let n = client.send(link.now, &mut link.packet).unwrap();
                        if n == 0 {
                            break;
                        }
                        link.transmit(n, at);
                    }
                    assert!(!link.peer.conn.as_ref().unwrap().1.is_handshaking());
                }
                assert!(!client.ready());
                if application {
                    client.close(Code::REQUEST_CANCELLED);
                } else {
                    client.transport_close(FLOW_CONTROL, STREAM_FRAME).unwrap();
                }
                assert!(client.send(link.now, &mut link.packet[..MTU - 1]).is_err());
                let len = if finished {
                    client.send_to(link.now, &mut link.packet).unwrap().len as usize
                } else {
                    client.send(link.now, &mut link.packet).unwrap()
                };
                assert!(len > 0);
                let parser = HeaderParser::new(CLIENT.len()).unwrap();
                let ParsedPacket::Protected(long) = parser.parse(&link.packet[..len]).unwrap()
                else {
                    unreachable!()
                };
                assert_eq!(long.packet_type, PacketType::Handshake);
                let ParsedPacket::Protected(short) =
                    parser.parse(&link.packet[long.packet_end..len]).unwrap()
                else {
                    unreachable!()
                };
                assert_eq!(short.packet_type, PacketType::OneRtt);
                assert_eq!(short.packet_end + long.packet_end, len);
                link.transmit(len, at);
                assert_eq!(client.send(link.now, &mut link.packet).unwrap(), 0);
                let peer = &mut link.peer.conn.as_mut().unwrap().1;
                let reason = std::iter::from_fn(|| peer.poll())
                    .find_map(|e| {
                        if let quinn_proto::Event::ConnectionLost { reason } = e {
                            Some(reason)
                        } else {
                            None
                        }
                    })
                    .expect("peer did not receive close");
                match reason {
                    ConnectionError::ApplicationClosed(close) if finished && application => {
                        assert_eq!(close.error_code.into_inner(), Code::REQUEST_CANCELLED.0)
                    }
                    ConnectionError::ConnectionClosed(close) => assert_eq!(
                        close.error_code,
                        if application {
                            TransportErrorCode::APPLICATION_ERROR
                        } else {
                            TransportErrorCode::FLOW_CONTROL_ERROR
                        }
                    ),
                    _ => panic!("unexpected close {reason:?}"),
                }
            }
        }
    }

    #[test]
    fn vesper_client_reaches_quinn_server_over_udp() {
        exchange(false, Some(server_config()), None, false);
    }

    #[test]
    fn vesper_client_follows_quinn_preferred_address_but_accepts_original_replies() {
        const ORIGINAL_PATH: u64 = 0;
        const PREFERRED_PATH: u64 = 1;
        let alternate = Wire::new();
        let SocketAddr::V4(socket) = alternate.a.peer_addr().unwrap() else {
            unreachable!()
        };
        let mut config = (*server_config()).clone();
        config.preferred_address_v4(Some(socket));
        let mut link = Link::new(false, Some(Arc::new(config)));
        let mut transport = link.establish(None, false, None, None).unwrap();
        assert_eq!(transport.preferred_address(true), Some(socket.into()));
        let mut client = ClientConnection::new(H3Config::default());
        let mut service = ServerConnection::new(H3Config::default());
        let mut sent = None;
        let mut probing = false;
        for _ in 0..POLLS {
            let at = link.tick();
            if transport.deadline() <= link.now {
                transport.timeout(link.now).unwrap();
            }
            let conn = &mut link.peer.conn.as_mut().unwrap().1;
            assert!(!conn.is_closed());
            if transport.ready() && !probing {
                transport
                    .bind_preferred_path(PREFERRED_PATH, true, link.now)
                    .unwrap();
                probing = true;
            }
            let moved = transport.current_path() == PREFERRED_PATH;
            if moved {
                assert_eq!(transport.destination_sequence(), 1);
                respond(&mut service, &mut QuinnTransport { conn, now: at });
                if request(&mut client, &mut transport, &mut sent) {
                    return;
                }
            }
            let mut probe = false;
            for _ in 0..PKT_QUEUE {
                let tx = transport.send_to(link.now, &mut link.packet).unwrap();
                if tx.len == 0 {
                    break;
                }
                if tx.path == PREFERRED_PATH {
                    let d = &mut link.packet[..tx.len as usize];
                    alternate.transfer(d, true);
                    link.peer.recv(at, link.address, d);
                    probe |= !moved;
                } else {
                    assert!(!moved);
                    link.transmit(tx.len as usize, at);
                }
            }
            link.peer.drive(at);
            for mut d in std::mem::take(&mut link.peer.out) {
                // Quinn-proto does not switch the source of ordinary replies.
                let path = if probe {
                    alternate.transfer(&mut d, false);
                    PREFERRED_PATH
                } else {
                    link.wire.transfer(&mut d, false);
                    ORIGINAL_PATH
                };
                transport
                    .receive_from(&mut d, path, true, link.now)
                    .unwrap();
            }
        }
        panic!(
            "preferred-address exchange timed out on path {}",
            transport.current_path()
        );
    }

    fn start_client(protocol: &[u8]) -> (tls::QuicTls, tls::Channel, [u8; MTU]) {
        let client = tls::quic_tls_client_with_cipher(
            Cipher::Aes128Gcm,
            NAME,
            protocol,
            &wire::params(CLIENT, false),
            &mut vec![],
        )
        .unwrap();
        let mut left =
            tls::channel_new(&client, ORIGINAL, CLIENT, MTU as u64, RTT_NS, HISTORY).unwrap();
        let mut initial = [0; MTU];
        assert_eq!(
            tls::channel_send(&mut left, &client, MS, &mut initial).unwrap(),
            MTU as u64
        );
        (client, left, initial)
    }

    const UNKNOWN_VERSION: u32 = 0x0a0a_0a0a;

    fn no_common_version(cid: &[u8]) -> Vec<u8> {
        let mut buf = vec![0; MTU];
        let n = vesper_warp::header::write_version_negotiation(
            &mut buf,
            0,
            cid,
            ORIGINAL,
            &[UNKNOWN_VERSION],
        )
        .unwrap();
        buf.truncate(n);
        buf
    }

    #[test]
    fn version_negotiation_both_ways() {
        use tls::vesper__warp_2tls__channel__ChannelError::ChannelVersion;
        use vesper_warp::header::{HeaderParser, ParsedPacket};
        const QUIC_V1: u32 = 1;
        const VERSION_FIELD: std::ops::Range<usize> = 1..5;
        const WIDE_CID_LEN: u8 = 32;
        let wire = Wire::new();
        let (mut keys, mut path, mut initial) = start_client(ALPN);
        let mut buf = [0; MTU];
        assert_eq!(tls::admit_version(&initial, &mut buf).unwrap(), 0);
        initial[VERSION_FIELD].copy_from_slice(&UNKNOWN_VERSION.to_be_bytes());
        wire.transfer(&mut initial, true);
        assert_eq!(
            tls::admit_version(&initial[..MTU / 2], &mut buf).unwrap(),
            0
        );
        assert!(tls::admit_version(&initial, &mut []).is_err());
        let n = tls::admit_version(&initial, &mut buf).unwrap() as usize;
        wire.transfer(&mut buf[..n], false);
        let parser = HeaderParser::new(CLIENT.len()).unwrap();
        let ParsedPacket::VersionNegotiation(vn) = parser.parse(&buf[..n]).unwrap() else {
            panic!("expected version negotiation");
        };
        assert_eq!(vn.dcid, CLIENT);
        assert_eq!(vn.scid, ORIGINAL);
        assert!(vn.versions().any(|v| v == QUIC_V1));
        assert_eq!(tls::admit_version(&buf[..n], &mut initial).unwrap(), 0);
        tls::channel_receive(&mut path, &mut keys, &mut buf[..n], MS).unwrap();
        tls::channel_receive(
            &mut path,
            &mut keys,
            &mut no_common_version(wire::SERVER),
            MS,
        )
        .unwrap();
        assert_eq!(path.as_ref().progress(), tls::Progress::PollHandshake);
        assert!(matches!(
            tls::channel_receive(&mut path, &mut keys, &mut no_common_version(CLIENT), MS),
            Err(tls::ChannelReceiveError::vesper__warp_2tls__channel__ChannelError(ChannelVersion))
        ));
        assert_eq!(path.as_ref().failure().phase, ConnectionPhase::Terminated);
        assert_eq!(
            tls::channel_event(&mut path).get().unwrap().get(),
            tls::ConnectionEvent::ConnectionClosed
        );
        assert!(tls::channel_event(&mut path).get().is_none());
        assert_eq!(tls::channel_deadline(&path), u64::MAX);
        assert_eq!(
            tls::channel_send(&mut path, &keys, MS, &mut buf).unwrap(),
            0
        );
        tls::channel_dispose(&mut path);

        // Unknown versions allow longer CIDs than v1.
        let mut wide = initial[..VERSION_FIELD.end].to_vec();
        let dcid = [1; WIDE_CID_LEN as usize];
        let scid = [2; WIDE_CID_LEN as usize];
        for cid in [dcid, scid] {
            wide.push(WIDE_CID_LEN);
            wide.extend(cid);
        }
        wide.resize(MTU, 0);
        let n = tls::admit_version(&wide, &mut buf).unwrap() as usize;
        let ParsedPacket::VersionNegotiation(vn) = parser.parse(&buf[..n]).unwrap() else {
            panic!("expected wide connection IDs");
        };
        assert_eq!(vn.dcid, scid);
        assert_eq!(vn.scid, dcid);
    }

    #[test]
    fn handshake_packets_before_their_keys_are_buffered() {
        use vesper_warp::header::{HeaderParser, ParsedPacket};
        const MAX_DEFERRED: usize = 8;
        let wire = Wire::new();
        let (mut client, mut left, mut initial) = start_client(ALPN);
        let mut server = tls::channel_listen(Cipher::Aes128Gcm);
        let mut right =
            tls::channel_new(&server, ORIGINAL, wire::SERVER, MTU as u64, RTT_NS, HISTORY).unwrap();
        wire.transfer(&mut initial, true);
        tls::channel_receive(&mut right, &mut server, &mut initial, MS).unwrap();
        let mut chain = tls::server_chain_new();
        assert!(tls::server_chain_add(&mut chain, SERVER_CERT).unwrap());
        tls::channel_accept(
            &mut right,
            &mut server,
            ALPN,
            &wire::params(wire::SERVER, true),
            &chain,
            tls::ServerSignature::EcdsaP256,
            SERVER_KEY,
        )
        .unwrap();
        let mut delayed = vec![];
        let mut packets = vec![];
        let parser = HeaderParser::new(CLIENT.len()).unwrap();
        loop {
            let mut pkt = vec![0; MTU];
            let n = tls::channel_send(&mut right, &server, MS, &mut pkt).unwrap() as usize;
            if n == 0 {
                break;
            }
            pkt.truncate(n);
            wire.transfer(&mut pkt, false);
            let ParsedPacket::Protected(h) = parser.parse(&pkt).unwrap() else {
                panic!("expected protected packet");
            };
            match h.packet_type {
                vesper_warp::PacketType::Initial => delayed.push(pkt),
                vesper_warp::PacketType::Handshake => packets.push(pkt),
                _ => unreachable!(),
            }
        }
        let mut damaged = packets[0].clone();
        *damaged.last_mut().unwrap() ^= 1;
        for _ in 0..=MAX_DEFERRED {
            tls::channel_receive(&mut left, &mut client, &mut damaged.clone(), MS).unwrap();
        }
        assert_eq!(left.as_ref().deferred().len(), 1);
        for packet in &mut packets {
            tls::channel_receive(&mut left, &mut client, packet, MS).unwrap();
        }
        for mask in 1..=MAX_DEFERRED {
            let mut other = damaged.clone();
            *other.last_mut().unwrap() ^= mask as u8;
            tls::channel_receive(&mut left, &mut client, &mut other, MS).unwrap();
        }
        assert_eq!(left.as_ref().deferred().len(), MAX_DEFERRED);
        assert!(left.as_ref().pending().len() <= MAX_DEFERRED * MTU);
        assert_eq!(left.as_ref().progress(), tls::Progress::PollHandshake);
        for packet in &mut delayed {
            tls::channel_receive(&mut left, &mut client, packet, MS).unwrap();
        }
        assert!(left.as_ref().deferred().is_empty());
        assert!(left.as_ref().pending().is_empty());
        assert_eq!(left.as_ref().progress(), tls::Progress::VerifyServer);
        tls::channel_receive(&mut left, &mut client, &mut no_common_version(CLIENT), MS).unwrap();
        tls::channel_verify(&mut left, &mut client, TEST_CA, NOW_SECS).unwrap();
        let mut packet = [0; MTU];
        loop {
            let n = tls::channel_send(&mut left, &client, MS, &mut packet).unwrap() as usize;
            if n == 0 {
                break;
            }
            wire.transfer(&mut packet[..n], true);
            tls::channel_receive(&mut right, &mut server, &mut packet[..n], MS).unwrap();
        }
        assert_eq!(right.as_ref().progress(), tls::Progress::ChannelDone);
        for (path, keys) in [(&mut left, &mut client), (&mut right, &mut server)] {
            tls::channel_dispose(path);
            tls::quic_tls_close(keys);
        }
    }

    #[test]
    fn alpn_failure_repeats_the_initial_close_once_per_pto_and_drains() {
        const ALERT_NO_APPLICATION_PROTOCOL: u64 = 120;
        const CRYPTO_ERROR: u64 = 0x100;
        const FRAME_CRYPTO: u64 = 0x06;
        const QUIET_PERIODS: u64 = 3;
        let wire = Wire::new();
        let cipher = Cipher::Aes128Gcm;
        let (mut client, mut left, mut initial) = start_client(b"other");
        let mut server = tls::channel_listen(cipher);
        let mut right =
            tls::channel_new(&server, ORIGINAL, wire::SERVER, MTU as u64, RTT_NS, HISTORY).unwrap();
        let now = MS;
        let mut packet = [0; MTU];
        wire.transfer(&mut initial, true);
        tls::channel_receive(&mut right, &mut server, &mut initial.clone(), now).unwrap();
        let mut chain = tls::server_chain_new();
        assert!(tls::server_chain_add(&mut chain, SERVER_CERT).unwrap());
        let mut prefs = tls::preferences_new();
        assert!(tls::preferences_cipher(&mut prefs, cipher).unwrap());
        assert!(tls::preferences_protocol(&mut prefs, ALPN).unwrap());
        assert!(
            tls::channel_negotiate(
                &mut right,
                &mut server,
                &prefs,
                &wire::params(wire::SERVER, true),
                &chain,
                tls::ServerSignature::EcdsaP256,
                SERVER_KEY
            )
            .is_err()
        );
        assert_eq!(right.as_ref().progress(), tls::Progress::ChannelFailed);
        assert_eq!(
            tls::channel_event(&mut right).get().unwrap().get(),
            tls::ConnectionEvent::Accepted
        );
        assert!(tls::channel_event(&mut right).get().is_none());
        let code = CRYPTO_ERROR + ALERT_NO_APPLICATION_PROTOCOL;
        assert_eq!(right.as_ref().failure().code, code);
        assert!(!tls::channel_close(&mut right, 0, now));
        let first = tls::channel_send(&mut right, &server, now, &mut packet).unwrap() as usize;
        assert!(first > 0);
        let lost = packet[..first].to_vec();
        let close = right.as_ref().failure();
        assert_eq!(close.phase, ConnectionPhase::Closing);
        let pto = close.repeat_ns - now;
        assert!(pto > 0);
        assert_eq!(tls::channel_deadline(&right), now + QUIET_PERIODS * pto);
        let credit = right.as_ref().credit();
        let repeat = close.repeat_ns;
        tls::channel_receive(&mut right, &mut server, &mut initial.clone(), repeat - 1).unwrap();
        assert_eq!(
            tls::channel_send(&mut right, &server, repeat - 1, &mut packet).unwrap(),
            0
        );
        // Packet numbers alone never authorize a response.
        let mut damaged = initial;
        *damaged.last_mut().unwrap() ^= 1;
        assert!(tls::channel_receive(&mut right, &mut server, &mut damaged, repeat).is_err());
        assert_eq!(
            tls::channel_send(&mut right, &server, repeat, &mut packet).unwrap(),
            0
        );
        tls::channel_receive(&mut right, &mut server, &mut initial.clone(), repeat).unwrap();
        assert_eq!(right.as_ref().credit(), credit);
        let n = tls::channel_send(&mut right, &server, repeat, &mut packet).unwrap() as usize;
        assert_eq!(n, first);
        assert_ne!(packet[..n], lost);
        wire.transfer(&mut packet[..n], false);
        tls::channel_receive(&mut left, &mut client, &mut packet[..n], repeat).unwrap();
        assert_eq!(left.as_ref().progress(), tls::Progress::ChannelFailed);
        let drain = left.as_ref().failure();
        assert_eq!(drain.phase, ConnectionPhase::PeerDraining);
        assert_eq!(drain.code, code);
        assert_eq!(drain.frame_type, FRAME_CRYPTO);
        assert_eq!(
            tls::channel_send(&mut left, &client, repeat, &mut packet).unwrap(),
            0
        );
        for (path, keys) in [(&mut left, &mut client), (&mut right, &mut server)] {
            let end = tls::channel_deadline(path);
            tls::channel_timeout(path, end).unwrap();
            assert_eq!(path.as_ref().failure().phase, ConnectionPhase::Terminated);
            assert_eq!(
                tls::channel_event(path).get().unwrap().get(),
                tls::ConnectionEvent::ConnectionClosed
            );
            assert!(tls::channel_event(path).get().is_none());
            assert_eq!(tls::channel_deadline(path), u64::MAX);
            assert_eq!(tls::channel_send(path, keys, end, &mut packet).unwrap(), 0);
            tls::channel_dispose(path);
            tls::quic_tls_close(keys);
        }
    }

    #[test]
    fn scheduled_client_checks_crls_before_attaching() {
        use rustls::client::{WebPkiServerVerifier, danger::ServerCertVerifier};
        use rustls::pki_types::CertificateRevocationListDer;
        use tls::ChannelVerifyWithStoreError::vesper__warp_2tls__HandshakeError as Handshake;
        use tls::vesper__warp_2tls__HandshakeError::UntrustedCertificate;

        const ROOT: &[u8] = include_bytes!("../../vesper-warp-tls/tests/fixtures/rsa-ca.der");
        const LEAF: &[u8] = include_bytes!("../../vesper-warp-tls/tests/fixtures/rsa.der");
        const TEST_KEY: &[u8] =
            include_bytes!("../../vesper-crypto-sys/tests/fixtures/rsa2048.pk8");
        const CLEAN: &[u8] = include_bytes!("../../vesper-warp-tls/tests/fixtures/clean-crl.der");
        const REVOKED: &[u8] =
            include_bytes!("../../vesper-warp-tls/tests/fixtures/revoked-crl.der");
        const EXPIRED: u64 = 1_956_528_001;
        let cfg = server_config_with(provider(), LEAF, TEST_KEY, false);
        let verify = |store: &tls::TrustStore, now| {
            let mut link = Link::new(false, Some(cfg.clone()));
            match link.establish(None, false, Some((store, now)), None) {
                Ok(_) => true,
                Err(Handshake(UntrustedCertificate)) => false,
                Err(e) => panic!("unexpected authentication error {e:?}"),
            }
        };

        let mut roots = RootCertStore::empty();
        roots.add(CertificateDer::from(TEST_CA)).unwrap();
        roots.add(CertificateDer::from(ROOT)).unwrap();
        let roots = Arc::new(roots);
        let mut store = tls::trust_store_new(true);
        assert!(!verify(&store, NOW_SECS));
        assert!(tls::trust_store_anchor(&mut store, TEST_CA));
        assert!(tls::trust_store_anchor(&mut store, ROOT));
        assert!(!verify(&store, NOW_SECS));

        for (crl, now, expected) in [
            (CLEAN, NOW_SECS, true),
            (CLEAN, EXPIRED, false),
            (REVOKED, NOW_SECS, false),
        ] {
            let oracle = WebPkiServerVerifier::builder_with_provider(roots.clone(), provider())
                .with_crls([CertificateRevocationListDer::from(crl)])
                .enforce_revocation_expiration()
                .build()
                .unwrap();
            let result = oracle.verify_server_cert(
                &CertificateDer::from(LEAF),
                &[],
                &HOST.try_into().unwrap(),
                &[],
                UnixTime::since_unix_epoch(Duration::from_secs(now)),
            );
            assert_eq!(result.is_ok(), expected, "{result:?}");
            let mut store = tls::trust_store_new(true);
            assert!(tls::trust_store_crl(&mut store, crl));
            assert!(tls::trust_store_anchor(&mut store, TEST_CA));
            assert!(!verify(&store, now));
            assert!(tls::trust_store_anchor(&mut store, ROOT));
            assert_eq!(verify(&store, now), expected);
        }
    }

    #[test]
    fn zero_rtt_reaches_quinn_before_client_finished() {
        const STREAM: u64 = 0;
        const PAYLOAD: &[u8] = b"safe to replay";
        let config = server_config_with(provider(), SERVER_CERT, SERVER_KEY, true);
        let mut first = exchange(false, Some(config.clone()), None, false);
        let mut ticket = first.take_ticket(ISSUED_MS).unwrap();
        let mut link = Link::new(false, Some(config));
        let mut client = link
            .establish(Some(&mut ticket), false, None, Some(PAYLOAD))
            .unwrap();
        assert!(client.resumed() && client.early_accepted());
        let conn = &mut link.peer.conn.as_mut().unwrap().1;
        assert!(conn.is_handshaking());
        let mut peer = QuinnTransport {
            conn,
            now: link.base + Duration::from_nanos(link.now),
        };
        assert_eq!(peer.accept(), Some(STREAM));
        let mut buf = [0; MTU];
        let got = peer.read(STREAM, &mut buf).unwrap();
        assert!(got.fin);
        assert_eq!(&buf[..got.len], PAYLOAD);
        for _ in 0..POLLS {
            let at = link.tick();
            if client.deadline() <= link.now {
                client.timeout(link.now).unwrap();
            }
            for _ in 0..PKT_QUEUE {
                let n = client.send(link.now, &mut link.packet).unwrap();
                if n == 0 {
                    break;
                }
                link.transmit(n, at);
            }
            link.peer.drive(at);
            for mut d in std::mem::take(&mut link.peer.out) {
                link.wire.transfer(&mut d, false);
                client.receive(&mut d, link.now).unwrap();
            }
            if client.ready() {
                break;
            }
        }
        assert!(client.ready());
        assert!(!link.peer.conn.as_ref().unwrap().1.is_handshaking());
    }

    #[test]
    fn tls_retry_with_quinn_full_and_resumed() {
        use rustls::crypto::aws_lc_rs::kx_group::{SECP256R1, SECP384R1, X25519MLKEM768};
        for group in [SECP256R1, SECP384R1, X25519MLKEM768] {
            let mut crypto = rustls::crypto::aws_lc_rs::default_provider();
            crypto.kx_groups = vec![group];
            let config = server_config_with(Arc::new(crypto), SERVER_CERT, SERVER_KEY, true);
            let mut first = exchange(false, Some(config.clone()), None, true);
            assert!(first.ticket_ready());
            let mut ticket = first.take_ticket(ISSUED_MS).unwrap();
            let mut resumed = exchange(false, Some(config.clone()), Some(&mut ticket), true);
            let mut another = resumed.take_ticket(ISSUED_MS).unwrap();
            let mut link = Link::new(false, Some(config));
            let retried = link
                .establish(Some(&mut another), true, None, Some(b"defer"))
                .unwrap();
            assert!(retried.resumed());
            assert!(!retried.early_accepted());
        }
    }

    #[test]
    fn vesper_server_requests_a_different_quinn_key_share() {
        exchange(true, None, None, true);
    }

    #[test]
    fn quinn_client_reaches_vesper_server_over_udp() {
        exchange(true, None, None, false);
    }
}
