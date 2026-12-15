//! Exchange CRYPTO messages through the generated Vesper bindings, then
//! drive the public Transport API with protected 1-RTT packets.
use vesper_prism_h3::{
    endpoint::{Cipher, EndpointConfig, VesperTransport, binding as tls},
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

pub struct Pair {
    pub client: VesperTransport,
    pub server: VesperTransport,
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
        let mut initial = vec![];
        let mut flight = vec![];
        let mut server = tls::quic_tls_server_with_chain(
            cipher,
            &hello,
            ALPN,
            &remote,
            CLIENT,
            &chain,
            tls::ServerSignature::EcdsaP256,
            SERVER_KEY,
            &mut initial,
            &mut flight,
        )
        .unwrap();
        tls::quic_tls_server_hello(&mut client, &initial).unwrap();
        let finished = tls::quic_tls_verified_server_flight(
            &mut client,
            &flight,
            TEST_CA,
            NOW_SECS,
            SERVER,
            ORIGINAL,
            false,
            &[],
        )
        .unwrap();
        tls::quic_tls_client_finished(&mut server, &finished).unwrap();
        let config = EndpointConfig {
            slots: STREAM_LIMIT * 4,
            history: HISTORY,
            mtu: MTU as u64,
            initial_rtt_ns: 10 * MS,
            retire_window_ns: 100 * MS,
            key_id: 1,
        };
        let mut client =
            VesperTransport::attach(client, &local, CLIENT, SERVER, &config, 0).unwrap();
        let mut server =
            VesperTransport::attach(server, &remote, SERVER, CLIENT, &config, 0).unwrap();
        assert_eq!(client.open_bidi(), Err(TransportError::NotReady));
        assert!(server.ready());
        // The first HANDSHAKE_DONE never arrives. Probe it on the same
        // connection and retain the recovered packet numbers.
        assert!(server.send(MS, &mut [0; MTU]).unwrap() > 0);
        let now = server.deadline();
        assert!(server.timeout(now).unwrap().packets.get() > 0);
        transfer(&mut server, &mut client, now);
        assert!(client.ready());
        Self {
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
        transfer(&mut self.client, &mut self.server, self.now);
        transfer(&mut self.server, &mut self.client, self.now);
    }
}

fn transfer(from: &mut VesperTransport, to: &mut VesperTransport, now: u64) {
    let mut buf = [0; MTU];
    for _ in 0..PKT_QUEUE {
        let n = from.send(now, &mut buf).unwrap();
        if n == 0 {
            return;
        }
        to.receive(&mut buf[..n], now).unwrap();
    }
    panic!("endpoint failed to drain");
}
