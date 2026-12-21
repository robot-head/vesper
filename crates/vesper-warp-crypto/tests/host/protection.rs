//! Tamper rejection, nonce-ticket discipline and key updates.

#[path = "../common/mod.rs"]
mod common;

const BINARY: &str = "VESPER_WARP_TEST";
const SUITE: &str = "warp-host";
#[path = "../../../../tests/integration/host/trace.rs"]
pub mod trace;
use trace::Trace;

use common::decode_pn;
use vesper_warp_crypto::{
    Cipher, CryptoError, InitialSecrets, OneRttKeys, Opener, Sealer, Side, TrafficSecret,
    leaked_nonce_tickets,
};

const CIPHERS: [Cipher; 3] = [
    Cipher::Aes128Gcm,
    Cipher::Aes256Gcm,
    Cipher::ChaCha20Poly1305,
];
const DCID: [u8; 8] = [0xab; 8];
const PN_OFFSET: usize = 1 + DCID.len();
const PAYLOAD: usize = 40;
const WINDOW: u64 = 1_000;

fn secret(cipher: Cipher, fill: u8) -> TrafficSecret {
    TrafficSecret::new(cipher, &vec![fill; cipher.secret_len()]).unwrap()
}

/// (client, server) 1-RTT keys sharing two application secrets.
fn pair(cipher: Cipher) -> (OneRttKeys, OneRttKeys) {
    let client = OneRttKeys::new(secret(cipher, 1), secret(cipher, 2), WINDOW).unwrap();
    let server = OneRttKeys::new(secret(cipher, 2), secret(cipher, 1), WINDOW).unwrap();
    (client, server)
}

/// Unprotected short-header packet with a 2-byte packet number.
fn short_packet(phase: bool, pn: u64, fill: u8) -> Vec<u8> {
    let mut b = vec![0x40 | (u8::from(phase) << 2) | 0x01];
    b.extend_from_slice(&DCID);
    b.extend_from_slice(&(pn as u16).to_be_bytes());
    b.extend(std::iter::repeat_n(fill, PAYLOAD));
    b.resize(b.len() + 16, 0);
    b
}

fn send(keys: &mut OneRttKeys, pn: u64) -> Vec<u8> {
    let mut b = short_packet(keys.send_key_phase(), pn, pn as u8);
    let t = keys.ticket(pn).unwrap();
    keys.seal(t, &mut b, PN_OFFSET, PAYLOAD).unwrap();
    b
}

fn recv(
    keys: &mut OneRttKeys,
    pkt: &mut [u8],
    largest: Option<u64>,
    now: u64,
) -> Result<vesper_warp_crypto::OneRttOpened, CryptoError> {
    keys.open_packet(pkt, PN_OFFSET, now, |h| {
        Some(decode_pn(largest, h.truncated_pn, h.pn_len))
    })
}

#[test]
fn round_trip_every_cipher() {
    let mut observation = Trace::default();
    for cipher in CIPHERS {
        let (mut c, mut s) = pair(cipher);
        for pn in 0..5 {
            let mut pkt = send(&mut c, pn);
            let o = recv(&mut s, &mut pkt, pn.checked_sub(1), 0).unwrap();
            observation.words(&[o.packet_number]);
            observation.bytes(&pkt[o.header_len..][..o.payload_len]);
        }
        observation.words(&[c.audit().sealed]);
        observation.words(&[c.audit().outstanding]);
    }
    observation.verdict("round_trip_every_cipher");
}

#[test]
fn tampering_fails_without_changing_buffer_or_keys() {
    let mut observation = Trace::default();
    for cipher in CIPHERS {
        let (mut c, mut s) = pair(cipher);
        let good = send(&mut c, 7);
        let header_len = PN_OFFSET + 2;
        // first byte, a DCID byte, both pn bytes, payload, tag
        let positions = [
            0,
            3,
            PN_OFFSET,
            PN_OFFSET + 1,
            header_len + 5,
            good.len() - 1,
        ];
        for pos in positions {
            for flip in [0x01u8, 0x80] {
                let mut pkt = good.clone();
                pkt[pos] ^= flip;
                let before = pkt.clone();
                let err = recv(&mut s, &mut pkt, Some(6), 0).unwrap_err();
                observation.bytes(format!("{:?}", err).as_bytes());
                {
                    observation.bytes(&pkt);
                    observation.bytes(&before);
                };
            }
        }
        // No key state moved: the untampered packet still opens in phase 0.
        observation.words(&[s.recv_generation()]);
        observation.words(&[s.authentication_failures()]);
        let mut pkt = good.clone();
        let o = recv(&mut s, &mut pkt, Some(6), 0).unwrap();
        observation.bytes(format!("{:?}", (o.packet_number, o.generation, o.promoted)).as_bytes());
    }
    observation.verdict("tampering_fails_without_changing_buffer_or_keys");
}

#[test]
fn wrong_reconstructed_packet_number_fails() {
    let mut observation = Trace::default();
    let (mut c, mut s) = pair(Cipher::Aes128Gcm);
    let good = send(&mut c, 3);
    let mut pkt = good.clone();
    // A reconstruction that does not encode the truncated value.
    let e = s
        .open_packet(&mut pkt, PN_OFFSET, 0, |_| Some(4))
        .unwrap_err();
    observation.bytes(format!("{:?}", e).as_bytes());
    // One that encodes it but in a different epoch: nonce differs.
    let e = s
        .open_packet(&mut pkt, PN_OFFSET, 0, |_| Some(3 + 65_536))
        .unwrap_err();
    observation.bytes(format!("{:?}", e).as_bytes());
    let e = s.open_packet(&mut pkt, PN_OFFSET, 0, |_| None).unwrap_err();
    observation.bytes(format!("{:?}", e).as_bytes());
    let e = s
        .open_packet(&mut pkt, PN_OFFSET, 0, |_| Some(u64::MAX))
        .unwrap_err();
    observation.bytes(format!("{:?}", e).as_bytes());
    {
        observation.bytes(&pkt);
        observation.bytes(&good);
    };
    observation.verdict("wrong_reconstructed_packet_number_fails");
}

#[test]
fn nonce_reuse_and_regression_rejected() {
    let mut observation = Trace::default();
    let (mut c, _) = pair(Cipher::ChaCha20Poly1305);
    let t = c.ticket(10).unwrap();
    observation.bytes(format!("{:?}", c.ticket(10).err()).as_bytes());
    observation.bytes(format!("{:?}", c.ticket(4).err()).as_bytes());
    observation.bytes(format!("{:?}", c.ticket(1 << 62).err()).as_bytes());
    c.abandon(t).unwrap();
    // Abandoning burns the number.
    observation.bytes(format!("{:?}", c.ticket(10).err()).as_bytes());
    let last = c.ticket((1 << 62) - 1).unwrap();
    c.abandon(last).unwrap();
    observation.bytes(format!("{:?}", c.next_ticket().err()).as_bytes());
    observation.words(&[c.audit().abandoned]);
    observation.verdict("nonce_reuse_and_regression_rejected");
}

#[test]
fn failed_seal_returns_ticket_and_leaves_buffer() {
    let mut observation = Trace::default();
    let (mut c, _) = pair(Cipher::Aes128Gcm);
    let t = c.ticket(5).unwrap();
    // Truncated pn in the header encodes 6, not 5.
    let mut b = short_packet(false, 6, 0);
    let before = b.clone();
    let err = c.seal(t, &mut b, PN_OFFSET, PAYLOAD).unwrap_err();
    observation.bytes(format!("{:?}", err.error).as_bytes());
    {
        observation.bytes(&b);
        observation.bytes(&before);
    };
    let t = err.ticket;
    // Wrong key-phase bit.
    let mut b = short_packet(true, 5, 0);
    let err = c.seal(t, &mut b, PN_OFFSET, PAYLOAD).unwrap_err();
    observation.bytes(format!("{:?}", err.error).as_bytes());
    let t = err.ticket;
    // Long header given to 1-RTT keys.
    let mut b = short_packet(false, 5, 0);
    b[0] |= 0x80;
    let err = c.seal(t, &mut b, PN_OFFSET, PAYLOAD).unwrap_err();
    observation.bytes(format!("{:?}", err.error).as_bytes());
    let t = err.ticket;
    // No room for the tag.
    let mut b = short_packet(false, 5, 0);
    b.truncate(b.len() - 1);
    let err = c.seal(t, &mut b, PN_OFFSET, PAYLOAD).unwrap_err();
    observation.bytes(format!("{:?}", err.error).as_bytes());
    let t = err.ticket;
    // Payload too short to sample: pn_len 2 + payload 1 + tag 16 < 4 + 16.
    let mut b = short_packet(false, 5, 0);
    let err = c.seal(t, &mut b, PN_OFFSET, 1).unwrap_err();
    observation.bytes(format!("{:?}", err.error).as_bytes());
    let t = err.ticket;
    let err = c.seal(t, &mut b, 0, PAYLOAD).unwrap_err();
    observation.bytes(format!("{:?}", err.error).as_bytes());
    // The ticket still works.
    let mut b = short_packet(false, 5, 0);
    observation.words(&[u64::from(
        c.seal(err.ticket, &mut b, PN_OFFSET, PAYLOAD).is_ok(),
    )]);
    observation.words(&[c.audit().sealed]);
    observation.verdict("failed_seal_returns_ticket_and_leaves_buffer");
}

#[test]
fn foreign_and_stale_tickets() {
    let mut observation = Trace::default();
    let (mut c, mut s) = pair(Cipher::Aes128Gcm);
    let t = s.ticket(0).unwrap();
    let mut b = short_packet(false, 0, 0);
    let err = c.seal(t, &mut b, PN_OFFSET, PAYLOAD).unwrap_err();
    observation.bytes(format!("{:?}", err.error).as_bytes());
    let t = c.abandon(err.ticket).unwrap_err(); // not c's ticket
    s.abandon(t).unwrap();
    observation.verdict("foreign_and_stale_tickets");
}

#[test]
fn dropped_ticket_is_counted() {
    let mut observation = Trace::default();
    let (mut c, _) = pair(Cipher::Aes128Gcm);
    let before = leaked_nonce_tickets();
    drop(c.ticket(0).unwrap());
    observation.words(&[before, leaked_nonce_tickets()]);
    observation.words(&[c.audit().outstanding]);
    // The leaked packet number is never re-issued.
    observation.bytes(format!("{:?}", c.ticket(0).err()).as_bytes());
    observation.verdict("dropped_ticket_is_counted");
}

#[test]
fn confidentiality_limit_forces_key_update() {
    let mut observation = Trace::default();
    let (c, mut s) = pair(Cipher::Aes128Gcm);
    let mut c = c.with_confidentiality_limit(3);
    for pn in 0..3 {
        let mut pkt = send(&mut c, pn);
        recv(&mut s, &mut pkt, pn.checked_sub(1), 0).unwrap();
    }
    observation.bytes(format!("{:?}", c.ticket(3).err()).as_bytes());
    c.on_packet_acked(2);
    c.initiate_key_update().unwrap();
    let mut pkt = send(&mut c, 3);
    observation.words(&[u64::from(
        recv(&mut s, &mut pkt, Some(2), 0).unwrap().promoted,
    )]);
    observation.words(&[Cipher::Aes128Gcm.confidentiality_limit()]);
    observation.verdict("confidentiality_limit_forces_key_update");
}

#[test]
fn integrity_limit_stops_opening() {
    let mut observation = Trace::default();
    let (mut c, s) = pair(Cipher::ChaCha20Poly1305);
    let mut s = s.with_integrity_limit(2);
    let good = send(&mut c, 0);
    for _ in 0..2 {
        let mut bad = good.clone();
        *bad.last_mut().unwrap() ^= 1;
        observation.bytes(format!("{:?}", recv(&mut s, &mut bad, None, 0).unwrap_err()).as_bytes());
    }
    let mut pkt = good.clone();
    observation.bytes(format!("{:?}", recv(&mut s, &mut pkt, None, 0).unwrap_err()).as_bytes());
    {
        observation.bytes(&pkt);
        observation.bytes(&good);
    };
    observation.verdict("integrity_limit_stops_opening");
}

#[test]
fn key_update_round_trip_and_retirement() {
    let mut observation = Trace::default();
    for cipher in CIPHERS {
        let (mut c, mut s) = pair(cipher);
        let p0 = send(&mut c, 0);
        let p1 = send(&mut c, 1);
        let mut x = p0.clone();
        recv(&mut s, &mut x, None, 0).unwrap();

        // Not permitted until a current-phase packet is acknowledged.
        observation.bytes(format!("{:?}", c.initiate_key_update()).as_bytes());
        c.on_packet_acked(0);
        let stale = c.ticket(2).unwrap();
        c.initiate_key_update().unwrap();
        observation.words(&[u64::from(c.send_key_phase())]);
        observation.words(&[c.send_generation()]);
        // A ticket issued under the old key is stale; it comes back.
        let mut b = short_packet(true, 2, 0);
        let err = c.seal(stale, &mut b, PN_OFFSET, PAYLOAD).unwrap_err();
        observation.bytes(format!("{:?}", err.error).as_bytes());
        c.abandon(err.ticket).unwrap();
        // Cannot update again until the peer responds and acks.
        observation.bytes(format!("{:?}", c.initiate_key_update()).as_bytes());

        // New-phase packet promotes the server and makes it respond.
        let mut p3 = send(&mut c, 3);
        let o = recv(&mut s, &mut p3, Some(0), 100).unwrap();
        observation.bytes(format!("{:?}", (o.packet_number, o.generation, o.promoted)).as_bytes());
        observation.bytes(format!("{:?}", (s.recv_generation(), s.send_generation())).as_bytes());
        observation.words(&[u64::from(s.send_key_phase())]);

        // A reordered old-phase packet still opens with the previous key.
        let mut x = p1.clone();
        let o = recv(&mut s, &mut x, Some(3), 200).unwrap();
        observation.bytes(format!("{:?}", (o.packet_number, o.generation, o.promoted)).as_bytes());

        // Server reply in phase 1 promotes the client's receive side.
        let mut r = send(&mut s, 0);
        let o = recv(&mut c, &mut r, None, 300).unwrap();
        observation.bytes(format!("{:?}", (o.generation, o.promoted)).as_bytes());
        observation.bytes(format!("{:?}", (c.recv_generation(), c.send_generation())).as_bytes());

        // After the window, the previous key is gone.
        let mut x = p1.clone();
        observation.bytes(
            format!(
                "{:?}",
                recv(&mut s, &mut x, Some(3), 100 + WINDOW).unwrap_err()
            )
            .as_bytes(),
        );
        {
            observation.bytes(&x);
            observation.bytes(&p1);
        };
        observation.words(&[u64::from(s.has_previous_recv_key())]);

        // Second update, initiated by the server this time.
        s.on_packet_acked(0);
        s.initiate_key_update().unwrap();
        let mut r = send(&mut s, 1);
        let o = recv(&mut c, &mut r, Some(0), 400).unwrap();
        observation.bytes(format!("{:?}", (o.generation, o.promoted)).as_bytes());
        observation.words(&[u64::from(c.send_key_phase())]);
        let mut p = send(&mut c, 4);
        // The client's response moves the server's receive side to phase 2.
        let o = recv(&mut s, &mut p, Some(3), 500).unwrap();
        observation.bytes(format!("{:?}", (o.generation, o.promoted)).as_bytes());
        observation.bytes(format!("{:?}", (s.recv_generation(), s.send_generation())).as_bytes());
    }
    observation.verdict("key_update_round_trip_and_retirement");
}

#[test]
fn rejects_long_header_on_one_rtt_and_bad_offsets() {
    let mut observation = Trace::default();
    let (mut c, mut s) = pair(Cipher::Aes128Gcm);
    let mut pkt = send(&mut c, 0);
    let good = pkt.clone();
    pkt[0] |= 0x80; // HP mask for long headers covers only 4 bits
    let before = pkt.clone();
    observation.words(&[u64::from(recv(&mut s, &mut pkt, None, 0).is_err())]);
    {
        observation.bytes(&pkt);
        observation.bytes(&before);
    };
    let mut pkt = good.clone();
    observation.bytes(
        format!(
            "{:?}",
            s.open_packet(&mut pkt, 0, 0, |_| Some(0)).unwrap_err()
        )
        .as_bytes(),
    );
    observation.bytes(
        format!(
            "{:?}",
            s.open_packet(&mut pkt, good.len() - 19, 0, |_| Some(0))
                .unwrap_err()
        )
        .as_bytes(),
    );
    observation.bytes(
        format!(
            "{:?}",
            s.open_packet(&mut pkt, usize::MAX, 0, |_| Some(0))
                .unwrap_err()
        )
        .as_bytes(),
    );
    {
        observation.bytes(&pkt);
        observation.bytes(&good);
    };
    observation.verdict("rejects_long_header_on_one_rtt_and_bad_offsets");
}

#[test]
fn initial_open_tamper_and_garbage_never_panic() {
    let mut observation = Trace::default();
    let secrets = InitialSecrets::new_v1(&DCID).unwrap();
    let (seal, _) = secrets.keys_for(Side::Client);
    let (_, open) = secrets.keys_for(Side::Server);
    let mut sealer = Sealer::new(seal);
    let mut opener = Opener::new(open);
    // Long header: first byte, version, dcid len + dcid, scid len, token len, length, pn
    let mut hdr = vec![0xc1, 0, 0, 0, 1, 8];
    hdr.extend_from_slice(&DCID);
    hdr.extend_from_slice(&[0, 0, 0x40, 0x3a, 0x00, 0x00]);
    let pn_offset = hdr.len() - 2;
    let mut pkt = hdr.clone();
    pkt.extend(std::iter::repeat_n(0u8, 40));
    pkt.resize(pkt.len() + 16, 0);
    let t = sealer.next_ticket().unwrap();
    sealer.seal(t, &mut pkt, pn_offset, 40).unwrap();
    let good = pkt.clone();
    for pos in 0..good.len() {
        let mut bad = good.clone();
        bad[pos] ^= 0x10;
        let r = opener.open_packet(&mut bad, pn_offset, |h| {
            Some(decode_pn(None, h.truncated_pn, h.pn_len))
        });
        observation.words(&[u64::from(r.is_err())]);
        let mut expect = good.clone();
        expect[pos] ^= 0x10;
        {
            observation.bytes(&bad);
            observation.bytes(&expect);
        };
    }
    observation.bytes(format!("{:?}", opener.largest_opened()).as_bytes());
    // Deterministic garbage of every length up to 80 bytes at many offsets.
    let mut x: u32 = 0x1234_5678;
    for len in 0..80 {
        let mut buf: Vec<u8> = (0..len)
            .map(|_| {
                x ^= x << 13;
                x ^= x >> 17;
                x ^= x << 5;
                x as u8
            })
            .collect();
        for off in 0..len + 2 {
            let _ = opener.open_packet(&mut buf, off, |h| Some(h.truncated_pn));
        }
    }
    let mut pkt = good.clone();
    observation.words(&[u64::from(
        opener
            .open_packet(&mut pkt, pn_offset, |h| Some(h.truncated_pn))
            .is_ok(),
    )]);
    observation.verdict("initial_open_tamper_and_garbage_never_panic");
}

#[test]
fn secret_length_checked() {
    let mut observation = Trace::default();
    observation.bytes(
        format!(
            "{:?}",
            TrafficSecret::new(Cipher::Aes256Gcm, &[0; 32]).err()
        )
        .as_bytes(),
    );
    let r = OneRttKeys::new(
        secret(Cipher::Aes128Gcm, 1),
        secret(Cipher::Aes256Gcm, 2),
        0,
    );
    observation.bytes(format!("{:?}", r.err().map(|_| ())).as_bytes());
    observation.verdict("secret_length_checked");
}
