//! Direct Cargo/Bazel consumer with neither the rustls oracle nor Quinn.
const BINARY: &str = "VESPER_TLS_TEST";
const SUITE: &str = "tls-host";
#[path = "../../../../tests/integration/host/trace.rs"]
pub mod trace;
use trace::Trace;

use vesper_warp_tls::endpoint::{self as tls, Channel, Cipher, Progress, QuicTls, ServerSignature};

const SERVER: &[u8] = b"server01";
const CLIENT: &[u8] = b"client01";
const ORIGINAL: &[u8] = b"original";
const HOST: &[u8] = b"warp.test";
const ALPN: &[u8] = b"vesper-warp/1";
const LEAF: &[u8] = include_bytes!("../fixtures/server.der");
const KEY: &[u8] = include_bytes!("../fixtures/server.key.der");
const ROOT: &[u8] = include_bytes!("../fixtures/test-ca.der");
const NOW_SECS: u64 = 1_893_456_000;
const MTU: usize = 1_200;
const RTT_NS: u64 = 333_000_000;
const HISTORY: u64 = 64;
const STEP_NS: u64 = 1_000_000;
const RETIRE_NS: u64 = 1_000_000_000;
const KEY_ID: u64 = 1;
const PN_BYTES: u64 = 4;
const HANDSHAKE_DONE: u8 = 0x1e;

fn parameters(server: bool) -> Vec<u8> {
    use tls::repr::vesper__warp_2tls__params__ParamSpan as Span;
    let mut params = tls::params_default();
    let mut source = if server { SERVER } else { CLIENT }.to_vec();
    params.initial_source_connection_id = Span {
        present: vesper_port_abi::Word::new(true),
        start: 0,
        len: source.len() as u64,
    };
    if server {
        params.original_destination_connection_id = Span {
            present: vesper_port_abi::Word::new(true),
            start: source.len() as u64,
            len: ORIGINAL.len() as u64,
        };
        source.extend_from_slice(ORIGINAL);
    }
    tls::params_encode(&params, &source, server).unwrap()
}

const DATAGRAM: u64 = 1;
const END_OF_FLIGHT: u64 = 0;

fn flight(
    from: &mut Channel,
    tx: &QuicTls,
    to: &mut Channel,
    rx: &mut QuicTls,
    now: &mut u64,
    goal: Progress,
    t: &mut Trace,
) {
    let mut packet = [0; MTU];
    for _ in 0..HISTORY {
        let len = tls::channel_send(from, tx, *now, &mut packet).unwrap();
        t.words(&[DATAGRAM, len]);
        *now += STEP_NS;
        t.words(&[tls::channel_receive(to, rx, &mut packet[..len as usize], *now).unwrap()]);
        if to.as_ref().progress() == goal {
            t.words(&[END_OF_FLIGHT]);
            return;
        }
    }
    panic!("did not reach {goal:?}");
}

const CLIENT_CA: &[u8] = include_bytes!("../../../vesper-chorus/tests/fixtures/pki/chorus-ca.der");
const CLIENT_CERT: &[u8] = include_bytes!("../../../vesper-chorus/tests/fixtures/pki/node0.der");
const CLIENT_KEY: &[u8] = include_bytes!("../../../vesper-chorus/tests/fixtures/pki/node0.key.der");
const CLIENT_NAME: &[u8] = b"node0.chorus.test";

fn store(t: &mut Trace, root: &[u8]) -> tls::TrustStore {
    let mut trust = tls::TrustStore::new(false);
    t.words(&[u64::from(trust.anchor(root))]);
    trust
}

fn exchange(t: &mut Trace, cipher: Cipher, mutual: bool) {
    let mut client =
        QuicTls::client_with_cipher(cipher, HOST, ALPN, &parameters(false), &mut Vec::new())
            .unwrap();
    let mut server = tls::channel_listen(cipher);
    let mut left =
        tls::channel_new(&client, ORIGINAL, CLIENT, MTU as u64, RTT_NS, HISTORY).unwrap();
    let mut right =
        tls::channel_new(&server, ORIGINAL, SERVER, MTU as u64, RTT_NS, HISTORY).unwrap();
    let mut wire = [0; MTU];
    // Lose the first Initial and advance to its probe timeout.
    t.words(&[tls::channel_send(&mut left, &client, 0, &mut wire).unwrap()]);
    let mut now = tls::channel_deadline(&left);
    t.words(&[now]);
    t.words(&[u64::from(
        tls::channel_timeout(&mut left, now).unwrap().packets.get(),
    )]);
    flight(
        &mut left,
        &client,
        &mut right,
        &mut server,
        &mut now,
        Progress::AcceptClient,
        t,
    );
    let mut chain = tls::ServerChain::new();
    t.words(&[u64::from(chain.add(LEAF).unwrap())]);
    if mutual {
        tls::channel_accept_mutual(
            &mut right,
            &mut server,
            ALPN,
            &parameters(true),
            &chain,
            ServerSignature::EcdsaP256,
            KEY,
        )
        .unwrap();
    } else {
        tls::channel_accept(
            &mut right,
            &mut server,
            ALPN,
            &parameters(true),
            &chain,
            ServerSignature::EcdsaP256,
            KEY,
        )
        .unwrap();
    }
    flight(
        &mut right,
        &server,
        &mut left,
        &mut client,
        &mut now,
        Progress::VerifyServer,
        t,
    );
    if mutual {
        let mut proof = tls::ServerChain::new();
        t.words(&[u64::from(proof.add(CLIENT_CERT).unwrap())]);
        tls::channel_verify_mutual(
            &mut left,
            &mut client,
            &store(t, ROOT),
            NOW_SECS,
            &proof,
            ServerSignature::EcdsaP256,
            CLIENT_KEY,
        )
        .unwrap();
    } else {
        tls::channel_verify(&mut left, &mut client, ROOT, NOW_SECS).unwrap();
    }
    flight(
        &mut left,
        &client,
        &mut right,
        &mut server,
        &mut now,
        if mutual {
            Progress::VerifyClient
        } else {
            Progress::ChannelDone
        },
        t,
    );
    if mutual {
        tls::channel_verify_client(
            &mut right,
            &mut server,
            &store(t, CLIENT_CA),
            CLIENT_NAME,
            NOW_SECS,
            now,
        )
        .unwrap();
        {
            t.bytes(&server.peer_certificate(0));
            t.bytes(CLIENT_CERT);
        };
    }
    {
        t.bytes(&client.peer_certificate(0));
        t.bytes(LEAF);
    };

    let mut local = client.one_rtt(KEY_ID, RETIRE_NS).unwrap();
    let mut remote = server.one_rtt(KEY_ID, RETIRE_NS).unwrap();
    let info = tls::short_packet(CLIENT, &[HANDSHAKE_DONE], 0, PN_BYTES, false, &mut wire).unwrap();
    let n = tls::seal_data(&mut remote, 0, &mut wire, info.pn_offset, info.payload_len).unwrap();
    now += STEP_NS;
    let opened =
        tls::open_data(&mut local, 0, &mut wire[..n as usize], info.pn_offset, now).unwrap();
    t.words(&[u64::from(wire[opened.header_len as usize])]);
    client.confirm().unwrap();
    tls::channel_confirm(&mut left, &client, now).unwrap();
    t.bytes(format!("{:?}", left.as_ref().progress()).as_bytes());
    tls::close_data_keys(&mut local);
    tls::close_data_keys(&mut remote);
    tls::channel_dispose(&mut left);
    tls::channel_dispose(&mut right);
    client.close();
    server.close();
}

#[test]
fn standalone_handshake_recovers_loss_and_confirms_each_cipher() {
    let mut t = Trace::default();
    let baseline = tls::live_allocations();
    for cipher in [
        Cipher::Aes128Gcm,
        Cipher::Aes256Gcm,
        Cipher::ChaCha20Poly1305,
    ] {
        for mutual in [false, true] {
            exchange(&mut t, cipher, mutual);
            t.words(&[tls::live_allocations() as u64, baseline as u64]);
        }
    }
    t.verdict("standalone_handshake_recovers_loss_and_confirms_each_cipher");
}
