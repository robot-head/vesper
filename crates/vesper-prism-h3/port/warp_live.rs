//! The Vesper library owns the UDP sockets. Vesper sends and receives
//! every handshake, HTTP/3 and WebTransport packet on the loopback pair.
extern crate vesper_crypto_sys;

use std::net::{Ipv4Addr, Ipv6Addr};

use h3_live::{LiveError, vesper__warp_2tls__HandshakeError as HandshakeError};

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

fn exchange(ip: &[u8], root: &[u8], body: &[u8], datagram: &[u8]) -> Result<bool, LiveError> {
    let a = h3_live::bind_loopback(ip).unwrap();
    let b = h3_live::bind_loopback(ip).unwrap();
    let outcome = h3_live::live(&a, &b, CERT, KEY, root, body, datagram);
    h3_live::close_loopback(b);
    h3_live::close_loopback(a);
    outcome
}

#[test]
fn protected_http_echo_and_webtransport_datagrams_after_verified_handshake() {
    for (body_len, datagram_len) in [(1, 1), (256, 63), (257, 64), (2048, 1024)] {
        let body: Vec<_> = (0..=u8::MAX).cycle().take(body_len).collect();
        let datagram: Vec<_> = (0..=u8::MAX).rev().cycle().take(datagram_len).collect();
        for ip in [
            Ipv4Addr::LOCALHOST.octets().as_slice(),
            Ipv6Addr::LOCALHOST.octets().as_slice(),
        ] {
            assert!(
                exchange(ip, ROOT, &body, &datagram).unwrap(),
                "{ip:?} {body_len} {datagram_len}"
            );
        }
    }
}

#[test]
fn handshake_rejects_a_leaf_in_place_of_the_issuing_ca() {
    assert!(matches!(
        exchange(
            &Ipv4Addr::LOCALHOST.octets(),
            CERT,
            b"never sent",
            b"never sent"
        ),
        Err(LiveError::vesper__warp_2tls__HandshakeError(
            HandshakeError::UntrustedCertificate
        ))
    ));
}
