//! Exercise the public Transport through real loopback datagrams. Vesper
//! schedules the protected flights. This fixture drops three first sends.
use std::{net::UdpSocket, time::Duration};
use vesper_prism_h3::{
    endpoint::{Cipher, EndpointConfig, ScheduledTransport, binding as tls},
    transport::{Transport, TransportError},
};

const SERVER_CERT: &[u8] = include_bytes!("../fixtures/server.der");
const SERVER_KEY: &[u8] = include_bytes!("../fixtures/server.key.der");
const TEST_CA: &[u8] = include_bytes!("../fixtures/test-ca.der");
const NOW_SECS: u64 = 1_893_456_000;
const NAME: &[u8] = b"warp.test";
const ALPN: &[u8] = b"h3";
const ORIGINAL: &[u8] = b"original";
const CLIENT: &[u8] = b"client01";
const SERVER: &[u8] = b"server01";
const MTU: usize = 1200;
const MS: u64 = 1_000_000;
const STREAM_LIMIT: u64 = 16;
const HISTORY: u64 = 64;
const PKT_QUEUE: usize = HISTORY as usize;
const WINDOW: u64 = 1024;

fn params(scid: &[u8], server: bool) -> Vec<u8> {
    use tls::repr::vesper__warp_2tls__params__ParamSpan as Span;
    let mut p = tls::params_default();
    p.initial_source_connection_id = Span {
        present: vesper_port_abi::Word::new(true),
        start: 0,
        len: scid.len() as u64,
    };
    let mut source = scid.to_vec();
    if server {
        p.original_destination_connection_id = Span {
            present: vesper_port_abi::Word::new(true),
            start: scid.len() as u64,
            len: ORIGINAL.len() as u64,
        };
        source.extend(ORIGINAL);
    }
    p.initial_max_streams_bidi = STREAM_LIMIT;
    p.initial_max_streams_uni = STREAM_LIMIT;
    p.initial_max_stream_data_bidi_local = WINDOW;
    p.initial_max_stream_data_bidi_remote = WINDOW;
    p.initial_max_stream_data_uni = WINDOW;
    p.initial_max_data = WINDOW * STREAM_LIMIT;
    p.max_datagram_frame_size = MTU as u64;
    tls::params_encode(&p, &source, server).unwrap()
}

const LOOPBACK: &str = "127.0.0.1:0";
const TIMEOUT: Duration = Duration::from_secs(2);
const RTT_NS: u64 = 10 * MS;

struct Wire {
    a: UdpSocket,
    b: UdpSocket,
}

impl Wire {
    fn new() -> Self {
        let a = UdpSocket::bind(LOOPBACK).unwrap();
        let b = UdpSocket::bind(LOOPBACK).unwrap();
        for (socket, peer) in [(&a, &b), (&b, &a)] {
            socket.connect(peer.local_addr().unwrap()).unwrap();
            socket.set_read_timeout(Some(TIMEOUT)).unwrap();
        }
        Self { a, b }
    }

    fn transfer(&self, buf: &mut [u8], to_server: bool) {
        let (tx, rx) = if to_server {
            (&self.a, &self.b)
        } else {
            (&self.b, &self.a)
        };
        assert_eq!(tx.send(buf).unwrap(), buf.len());
        buf.fill(0);
        assert_eq!(rx.recv(buf).unwrap(), buf.len());
    }
}

fn drop_flight(from: &mut tls::Channel, keys: &tls::QuicTls, now: u64) -> u64 {
    let mut packet = [0; MTU];
    let mut dropped = 0;
    for _ in 0..PKT_QUEUE {
        if tls::channel_send(from, keys, now, &mut packet).unwrap() == 0 {
            break;
        }
        dropped += 1;
    }
    assert!(dropped > 0);
    let retry = tls::channel_deadline(from);
    assert!(retry > now && retry != u64::MAX);
    assert!(tls::channel_timeout(from, retry).unwrap().packets.get() > 0);
    retry
}

fn flight(
    wire: &Wire,
    from: &mut tls::Channel,
    keys: &tls::QuicTls,
    to: &mut tls::Channel,
    receive: &mut tls::QuicTls,
    now: u64,
) {
    let mut packet = [0; MTU];
    for _ in 0..PKT_QUEUE {
        let len = tls::channel_send(from, keys, now, &mut packet).unwrap() as usize;
        if len == 0 {
            return;
        }
        wire.transfer(&mut packet[..len], receive.as_ref().server());
        assert_eq!(
            tls::channel_receive(to, receive, &mut packet[..len], now).unwrap(),
            len as u64
        );
        if to.as_ref().progress() == tls::Progress::ChannelDone {
            return;
        }
    }
    panic!("handshake failed to drain");
}

pub struct Pair {
    wire: Wire,
    pub client: ScheduledTransport,
    pub server: ScheduledTransport,
    now: u64,
}

impl Pair {
    pub fn new(cipher: Cipher) -> Self {
        let local = params(CLIENT, false);
        let remote = params(SERVER, true);
        let mut hello = vec![];
        let mut client =
            tls::quic_tls_client_with_cipher(cipher, NAME, ALPN, &local, &mut hello).unwrap();
        let mut chain = tls::server_chain_new();
        assert!(tls::server_chain_add(&mut chain, SERVER_CERT).unwrap());
        let wire = Wire::new();
        let mut server = tls::channel_listen(cipher);
        let mut left =
            tls::channel_new(&client, ORIGINAL, CLIENT, MTU as u64, RTT_NS, HISTORY).unwrap();
        let mut right =
            tls::channel_new(&server, ORIGINAL, SERVER, MTU as u64, RTT_NS, HISTORY).unwrap();

        let retry = drop_flight(&mut left, &client, MS);
        flight(&wire, &mut left, &client, &mut right, &mut server, retry);
        assert_eq!(right.as_ref().progress(), tls::Progress::AcceptClient);
        tls::channel_accept(
            &mut right,
            &mut server,
            ALPN,
            &remote,
            &chain,
            tls::ServerSignature::EcdsaP256,
            SERVER_KEY,
        )
        .unwrap();
        let initial = retry + MS;
        flight(&wire, &mut right, &server, &mut left, &mut client, initial);
        assert_eq!(left.as_ref().progress(), tls::Progress::VerifyServer);
        tls::channel_verify(&mut left, &mut client, TEST_CA, NOW_SECS).unwrap();
        assert_eq!(left.as_ref().progress(), tls::Progress::AttachApplication);
        assert_eq!(left.as_ref().peer().to_vec(), SERVER);
        assert_eq!(right.as_ref().peer().to_vec(), CLIENT);
        let config = EndpointConfig {
            slots: STREAM_LIMIT * 4,
            history: HISTORY,
            mtu: MTU as u64,
            initial_rtt_ns: RTT_NS,
            retire_window_ns: 100 * MS,
            key_id: 1,
        };
        let mut client =
            ScheduledTransport::from_channel(client, left, &local, &config, initial).unwrap();
        assert_eq!(client.open_bidi(), Err(TransportError::NotReady));
        // Lose every packet containing the first client Finished. The
        // application already owns the channel and its active loss timer.
        let mut packet = [0; MTU];
        let mut dropped = 0;
        for _ in 0..PKT_QUEUE {
            if client.send(initial + MS, &mut packet).unwrap() == 0 {
                break;
            }
            dropped += 1;
        }
        assert!(dropped > 0);
        let now = client.deadline();
        assert!(now > initial && now != u64::MAX);
        assert!(client.timeout(now).unwrap().packets.get() > 0);
        for _ in 0..PKT_QUEUE {
            let len = client.send(now, &mut packet).unwrap();
            if len == 0 {
                break;
            }
            wire.transfer(&mut packet[..len], true);
            tls::channel_receive(&mut right, &mut server, &mut packet[..len], now).unwrap();
            if right.as_ref().progress() == tls::Progress::ChannelDone {
                break;
            }
        }
        assert_eq!(right.as_ref().progress(), tls::Progress::ChannelDone);
        let mut server =
            ScheduledTransport::from_channel(server, right, &remote, &config, now).unwrap();
        assert!(server.ready());
        // The first HANDSHAKE_DONE never arrives. Probe it on the same
        // connection and retain the recovered packet numbers.
        assert!(server.send(now + MS, &mut [0; MTU]).unwrap() > 0);
        let now = server.deadline();
        assert!(server.timeout(now).unwrap().packets.get() > 0);
        transfer(&wire, &mut server, &mut client, now, false);
        assert!(client.ready());
        Self {
            wire,
            client,
            server,
            now,
        }
    }

    pub fn step(&mut self) {
        self.now += MS;
        for ep in [&mut self.client, &mut self.server] {
            if ep.deadline() <= self.now {
                ep.timeout(self.now).unwrap();
            }
        }
        transfer(
            &self.wire,
            &mut self.client,
            &mut self.server,
            self.now,
            true,
        );
        transfer(
            &self.wire,
            &mut self.server,
            &mut self.client,
            self.now,
            false,
        );
    }
}

fn transfer(
    wire: &Wire,
    from: &mut ScheduledTransport,
    to: &mut ScheduledTransport,
    now: u64,
    to_server: bool,
) {
    let mut buf = [0; MTU];
    for _ in 0..PKT_QUEUE {
        let n = from.send(now, &mut buf).unwrap();
        if n == 0 {
            return;
        }
        wire.transfer(&mut buf[..n], to_server);
        to.receive(&mut buf[..n], now).unwrap();
    }
    panic!("endpoint failed to drain");
}
