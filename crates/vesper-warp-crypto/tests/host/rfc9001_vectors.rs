//! RFC 9001 Appendix A, reproduced byte-for-byte.

#[path = "../common/mod.rs"]
mod common;

const BINARY: &str = "VESPER_WARP_TEST";
const SUITE: &str = "warp-host";
#[path = "../../../../tests/integration/host/trace.rs"]
pub mod trace;
use trace::Trace;

use common::vectors::*;
use common::{decode_pn, hex};
use vesper_warp_crypto::{
    Cipher, InitialSecrets, OneRttKeys, Opener, Sealer, Side, TrafficSecret, retry_integrity_tag,
    verify_retry_integrity,
};

fn record_hex(bytes: impl AsRef<[u8]>, trace: &mut Trace) {
    use std::fmt::Write as _;
    let mut value = String::new();
    for byte in bytes.as_ref() {
        write!(value, "{byte:02x}").unwrap();
    }
    trace.bytes(value.as_bytes());
}

const DCID: &str = "8394c8f03e515708";

#[test]
fn a1_initial_keys() {
    let mut t = Trace::default();
    let dcid = hex(DCID);
    record_hex(InitialSecrets::initial_secret_v1(&dcid).unwrap(), &mut t);
    let s = InitialSecrets::new_v1(&dcid).unwrap();
    record_hex(s.client.as_bytes(), &mut t);
    let c = s.client.key_material();
    record_hex(c.key(), &mut t);
    record_hex(c.iv(), &mut t);
    record_hex(c.hp(), &mut t);

    record_hex(s.server.as_bytes(), &mut t);
    let sv = s.server.key_material();
    record_hex(sv.key(), &mut t);
    record_hex(sv.iv(), &mut t);
    record_hex(sv.hp(), &mut t);
    t.verdict("a1_initial_keys");
}

#[test]
fn initial_rejects_oversized_cid() {
    let mut t = Trace::default();
    t.bytes(format!("{:?}", InitialSecrets::new_v1(&[0u8; 21]).err()).as_bytes());
    t.verdict("initial_rejects_oversized_cid");
}

fn client_initial_plain() -> (Vec<u8>, usize) {
    let header = hex("c300000001088394c8f03e5157080000449e00000002");
    let mut payload = hex(CLIENT_CRYPTO_FRAME);
    payload.resize(1162, 0); // PADDING frames
    let mut buf = header.clone();
    buf.extend_from_slice(&payload);
    buf.resize(buf.len() + 16, 0);
    (buf, payload.len())
}

#[test]
fn a2_client_initial() {
    let mut t = Trace::default();
    let secrets = InitialSecrets::new_v1(&hex(DCID)).unwrap();
    let (seal_keys, _) = secrets.keys_for(Side::Client);
    let mut sealer = Sealer::new(seal_keys);
    // Packet numbers 0 and 1 were "sent" earlier; burn them.
    for pn in 0..2 {
        let t = sealer.ticket(pn).unwrap();
        sealer.abandon(t).unwrap();
    }
    let ticket = sealer.ticket(2).unwrap();
    let (mut buf, payload_len) = client_initial_plain();
    let len = sealer.seal(ticket, &mut buf, 18, payload_len).unwrap();
    t.words(&[len as u64]);
    t.bytes(&buf);
    t.bytes(&hex(CLIENT_PROTECTED));

    // The server opens it through the lane-1 boundary.
    let (_, open_keys) = secrets.keys_for(Side::Server);
    let mut opener = Opener::new(open_keys);
    let hdr = opener.remove_header_protection(&mut buf, 18).unwrap();
    t.bytes(format!("{:?}", (hdr.pn_len, hdr.truncated_pn, hdr.first_byte)).as_bytes());
    let pn = decode_pn(None, hdr.truncated_pn, hdr.pn_len);
    let opened = opener.open(&mut buf, &hdr, pn).unwrap();
    t.bytes(
        format!(
            "{:?}",
            (opened.packet_number, opened.header_len, opened.payload_len)
        )
        .as_bytes(),
    );
    let (plain, _) = client_initial_plain();
    t.bytes(&buf[..22 + 1162]);
    t.bytes(&plain[..22 + 1162]);
    t.verdict("a2_client_initial");
}

#[test]
fn a3_server_initial() {
    let mut t = Trace::default();
    let secrets = InitialSecrets::new_v1(&hex(DCID)).unwrap();
    let (seal_keys, _) = secrets.keys_for(Side::Server);
    let mut sealer = Sealer::new(seal_keys);
    let header = hex("c1000000010008f067a5502a4262b50040750001");
    let payload = hex(SERVER_PAYLOAD);
    let mut buf = header.clone();
    buf.extend_from_slice(&payload);
    buf.resize(buf.len() + 16, 0);
    let ticket = sealer.ticket(1).unwrap();
    let len = sealer.seal(ticket, &mut buf, 18, payload.len()).unwrap();
    t.bytes(&buf[..len]);
    t.bytes(&hex(SERVER_PROTECTED)[..]);

    let (_, open_keys) = secrets.keys_for(Side::Client);
    let mut opener = Opener::new(open_keys);
    let opened = opener
        .open_packet(&mut buf, 18, |h| {
            Some(decode_pn(None, h.truncated_pn, h.pn_len))
        })
        .unwrap();
    t.words(&[opened.packet_number]);
    t.bytes(&buf[opened.header_len..opened.header_len + opened.payload_len]);
    t.bytes(&payload[..]);
    t.verdict("a3_server_initial");
}

#[test]
fn a4_retry_integrity_tag() {
    let mut t = Trace::default();
    let retry = hex(RETRY_PACKET);
    let (body, tag) = retry.split_at(retry.len() - 16);
    t.bytes(&retry_integrity_tag(&hex(DCID), body).unwrap()[..]);
    t.bytes(tag);
    t.bytes(format!("{:?}", verify_retry_integrity(&hex(DCID), &retry)).as_bytes());
    let mut bad = retry.clone();
    *bad.last_mut().unwrap() ^= 1;
    t.bytes(format!("{:?}", verify_retry_integrity(&hex(DCID), &bad)).as_bytes());
    t.bytes(format!("{:?}", verify_retry_integrity(&hex("0011"), &retry)).as_bytes());
    t.words(&[u64::from(
        verify_retry_integrity(&hex(DCID), &retry[..15]).is_err(),
    )]);
    t.verdict("a4_retry_integrity_tag");
}

const CHACHA_SECRET: &str = "9ac312a7f877468ebe69422748ad00a15443f18203a07d6060f688f30f21632b";
const CHACHA_PN: u64 = 654_360_564;

#[test]
fn a5_chacha20_poly1305_short_header() {
    let mut t = Trace::default();
    let secret = TrafficSecret::new(Cipher::ChaCha20Poly1305, &hex(CHACHA_SECRET)).unwrap();
    let m = secret.key_material();
    record_hex(m.key(), &mut t);
    record_hex(m.iv(), &mut t);
    record_hex(m.hp(), &mut t);
    record_hex(secret.next_phase().as_bytes(), &mut t);
    let keys = m.keys();
    record_hex(keys.packet.nonce(CHACHA_PN), &mut t);
    let sample: [u8; 16] = hex("5e5cd55c41f69080575d7999c25a5bfb").try_into().unwrap();
    record_hex(keys.header.mask(&sample), &mut t);

    // Through 1-RTT keys (phase 0) as the server's send side.
    let peer = TrafficSecret::new(Cipher::ChaCha20Poly1305, &[7u8; 32]).unwrap();
    let mut keys = OneRttKeys::new(secret, peer, 1_000).unwrap();
    let mut buf = hex("4200bff4");
    buf.push(0x01);
    buf.resize(buf.len() + 16, 0);
    let ticket = keys.ticket(CHACHA_PN).unwrap();
    let len = keys.seal(ticket, &mut buf, 1, 1).unwrap();
    t.words(&[len as u64]);
    record_hex(&buf, &mut t);

    // The client opens it with the same secret as its receive key.
    let local = TrafficSecret::new(Cipher::ChaCha20Poly1305, &[7u8; 32]).unwrap();
    let remote = TrafficSecret::new(Cipher::ChaCha20Poly1305, &hex(CHACHA_SECRET)).unwrap();
    let mut client = OneRttKeys::new(local, remote, 1_000).unwrap();
    let opened = client
        .open_packet(&mut buf, 1, 0, |h| {
            Some(decode_pn(Some(CHACHA_PN - 1), h.truncated_pn, h.pn_len))
        })
        .unwrap();
    t.words(&[opened.packet_number]);
    record_hex(&buf[opened.header_len..][..opened.payload_len], &mut t);
    record_hex(&buf[..4], &mut t);
    t.verdict("a5_chacha20_poly1305_short_header");
}

#[test]
fn chacha_header_protection_handles_max_counter() {
    let mut t = Trace::default();
    let keys = TrafficSecret::new(Cipher::ChaCha20Poly1305, &hex(CHACHA_SECRET))
        .unwrap()
        .keys();
    let mut sample = [0u8; 16];
    sample[..4].copy_from_slice(&[0xff; 4]);
    // Regression: an attacker-chosen sample with counter 2^32 - 1 used to
    // panic inside the buffered ChaCha20 wrapper. The mask must match an
    // independent RFC 8439 §2.3 block function (validated on the A.5 sample
    // first), since the wrapper itself cannot produce that block.
    let hp = TrafficSecret::new(Cipher::ChaCha20Poly1305, &hex(CHACHA_SECRET))
        .unwrap()
        .key_material();
    let hp: [u8; 32] = hp.hp().try_into().unwrap();
    let a5: [u8; 16] = hex("5e5cd55c41f69080575d7999c25a5bfb").try_into().unwrap();
    record_hex(reference_mask(&hp, &a5), &mut t);
    t.bytes(&keys.header.mask(&sample));
    t.bytes(&reference_mask(&hp, &sample));

    // And a packet carrying that sample is rejected cleanly, not by panic.
    let mut opener = vesper_warp_crypto::Opener::new(keys);
    let mut pkt = vec![0x40u8; 40];
    pkt[5..9].copy_from_slice(&[0xff; 4]);
    let before = pkt.clone();
    t.words(&[u64::from(
        opener
            .open_packet(&mut pkt, 1, |h| Some(h.truncated_pn))
            .is_err(),
    )]);
    t.bytes(&pkt);
    t.bytes(&before);
    t.verdict("chacha_header_protection_handles_max_counter");
}

/// Test-only RFC 8439 §2.3 ChaCha20 block function, first 5 bytes, with the
/// RFC 9001 §5.4.4 counter/nonce split of the sample.
fn reference_mask(key: &[u8; 32], sample: &[u8; 16]) -> [u8; 5] {
    let word = |b: &[u8]| u32::from_le_bytes(b.try_into().unwrap());
    let mut st = [0u32; 16];
    st[..4].copy_from_slice(&[0x6170_7865, 0x3320_646e, 0x7962_2d32, 0x6b20_6574]);
    for i in 0..8 {
        st[4 + i] = word(&key[4 * i..4 * i + 4]);
    }
    for i in 0..4 {
        st[12 + i] = word(&sample[4 * i..4 * i + 4]);
    }
    let mut x = st;
    fn qr(x: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
        x[a] = x[a].wrapping_add(x[b]);
        x[d] = (x[d] ^ x[a]).rotate_left(16);
        x[c] = x[c].wrapping_add(x[d]);
        x[b] = (x[b] ^ x[c]).rotate_left(12);
        x[a] = x[a].wrapping_add(x[b]);
        x[d] = (x[d] ^ x[a]).rotate_left(8);
        x[c] = x[c].wrapping_add(x[d]);
        x[b] = (x[b] ^ x[c]).rotate_left(7);
    }
    for _ in 0..10 {
        qr(&mut x, 0, 4, 8, 12);
        qr(&mut x, 1, 5, 9, 13);
        qr(&mut x, 2, 6, 10, 14);
        qr(&mut x, 3, 7, 11, 15);
        qr(&mut x, 0, 5, 10, 15);
        qr(&mut x, 1, 6, 11, 12);
        qr(&mut x, 2, 7, 8, 13);
        qr(&mut x, 3, 4, 9, 14);
    }
    let w0 = x[0].wrapping_add(st[0]).to_le_bytes();
    let w1 = x[1].wrapping_add(st[1]).to_le_bytes();
    [w0[0], w0[1], w0[2], w0[3], w1[0]]
}
