//! The host owns the sockets and fixture files. Vesper sends and receives
//! every handshake, HTTP/3 and WebTransport packet on the loopback pair.
extern crate vesper_crypto_sys;

use std::{net::UdpSocket, os::fd::AsRawFd, time::Duration};

use h3_live::{LiveError, vesper__warp_2tls__HandshakeError as HandshakeError};

const ENDPOINT: &str = "127.0.0.1:0";
const TIMEOUT: Duration = Duration::from_secs(2);
const ROOT: &[u8] = include_bytes!(concat!(
    env!("VESPER_TEST_ROOT"),
    "/crates/vesper-warp-tls/tests/fixtures/test-ca.der"
));
const CERT: &[u8] = include_bytes!(concat!(
    env!("VESPER_TEST_ROOT"),
    "/crates/vesper-warp-tls/tests/fixtures/server.der"
));
const KEY: &[u8] = include_bytes!(concat!(
    env!("VESPER_TEST_ROOT"),
    "/crates/vesper-warp-tls/tests/fixtures/server.key.der"
));

fn exchange(root: &[u8], body: &[u8], datagram: &[u8]) -> Result<bool, LiveError> {
    let a = UdpSocket::bind(ENDPOINT).unwrap();
    let b = UdpSocket::bind(ENDPOINT).unwrap();
    for (local, peer) in [(&a, &b), (&b, &a)] {
        local.connect(peer.local_addr().unwrap()).unwrap();
        local.set_read_timeout(Some(TIMEOUT)).unwrap();
    }
    h3_live::live(
        a.as_raw_fd(),
        b.as_raw_fd(),
        CERT,
        KEY,
        root,
        body,
        datagram,
    )
}

#[test]
fn protected_http_echo_and_webtransport_datagrams_after_verified_handshake() {
    for (body_len, datagram_len) in [(1, 1), (256, 63), (257, 64), (2048, 1024)] {
        let body: Vec<_> = (0..=u8::MAX).cycle().take(body_len).collect();
        let datagram: Vec<_> = (0..=u8::MAX).rev().cycle().take(datagram_len).collect();
        assert!(
            exchange(ROOT, &body, &datagram).unwrap(),
            "{body_len} {datagram_len}"
        );
    }
}

#[test]
fn handshake_rejects_a_leaf_in_place_of_the_issuing_ca() {
    assert!(matches!(
        exchange(CERT, b"never sent", b"never sent"),
        Err(LiveError::vesper__warp_2tls__HandshakeError(
            HandshakeError::UntrustedCertificate
        ))
    ));
}
