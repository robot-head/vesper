//! Known-answer tests for every `vcr_*` call, from the published vectors
//! (FIPS 180-4, FIPS 197, RFC 4231, RFC 5869, RFC 7748, RFC 8032, RFC 8439,
//! RFC 9001, the GCM specification), plus the status and no-write-on-error
//! rules of the ABI and the handle leak counts. The Vesper side of the same
//! calls is tested in tests/crypto_shim.rs at the repository root.

use std::sync::Mutex;
use vesper_crypto_sys::*;

const BINARY: &str = "VESPER_CRYPTO_TEST";
const SUITE: &str = "crypto-host";
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;
use trace::Trace;

fn record_hex(bytes: &[u8], trace: &mut Trace) {
    use std::fmt::Write;
    let mut text = String::new();
    for byte in bytes {
        write!(text, "{byte:02x}").unwrap();
    }
    trace.bytes(text.as_bytes());
}

// Both frames contain complete values (bytes, counters and symbol names).
// Keep the Rust type constraint between the actual and reference expressions.
fn pair<A, B>(actual: &A, reference: &B, trace: &mut Trace)
where
    A: std::fmt::Debug + PartialEq<B> + ?Sized,
    B: std::fmt::Debug + ?Sized,
{
    trace.bytes(format!("{actual:?}").as_bytes());
    trace.bytes(format!("{reference:?}").as_bytes());
}

/// Handle-making tests run one at a time, so the leak counts do not race.
static SERIAL: Mutex<()> = Mutex::new(());

fn hex(s: &str) -> Vec<u8> {
    let s: String = s.chars().filter(|c| !c.is_whitespace()).collect();
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn hash_of(trace: &mut Trace, alg: u32, data: &[u8]) -> Vec<u8> {
    let mut out = vec![0; vcr_hash_len(alg) as usize];
    let r = unsafe { vcr_hash(alg, data.as_ptr(), data.len(), out.as_mut_ptr(), out.len()) };
    trace.words(&[r.into()]);
    out
}

#[test]
fn sha2_abc() {
    let mut t = Trace::default();
    record_hex(&hash_of(&mut t, hash::SHA256, b"abc"), &mut t);
    record_hex(&hash_of(&mut t, hash::SHA384, b"abc"), &mut t);
    record_hex(&hash_of(&mut t, hash::SHA512, b"abc"), &mut t);
    t.words(&[vcr_hash_len(99)]);
    let mut out = [0u8; 32];
    t.words(&[u64::from(unsafe {
        vcr_hash(99, [].as_ptr(), 0, out.as_mut_ptr(), 32)
    })]);
    t.words(&[u64::from(unsafe {
        vcr_hash(hash::SHA256, [].as_ptr(), 0, out.as_mut_ptr(), 31)
    })]);
    t.verdict("sha2_abc");
}

#[test]
fn running_hash_snapshots_and_counts() {
    let mut t = Trace::default();
    let serial = SERIAL.lock().unwrap();
    let before = live_handles();
    let h = vcr_hash_new(hash::SHA256);
    t.words(&[u64::from(h.is_null())]);
    if h.is_null() {
        return t.verdict("running_hash_snapshots_and_counts");
    };
    unsafe { vcr_hash_update(h, b"a".as_ptr(), 1) };
    let snap = unsafe { vcr_hash_clone(h) };
    unsafe { vcr_hash_update(h, b"bc".as_ptr(), 2) };
    let mut out = [0u8; 32];
    t.words(&[u64::from(unsafe {
        vcr_hash_digest(h, out.as_mut_ptr(), 32)
    })]);
    pair(
        &out.to_vec(),
        &hash_of(&mut t, hash::SHA256, b"abc"),
        &mut t,
    );
    // The state keeps running after a digest.
    t.words(&[u64::from(unsafe {
        vcr_hash_digest(h, out.as_mut_ptr(), 32)
    })]);
    pair(
        &out.to_vec(),
        &hash_of(&mut t, hash::SHA256, b"abc"),
        &mut t,
    );
    t.words(&[u64::from(unsafe {
        vcr_hash_digest(snap, out.as_mut_ptr(), 32)
    })]);
    pair(&out.to_vec(), &hash_of(&mut t, hash::SHA256, b"a"), &mut t);
    t.words(&[u64::from(unsafe {
        vcr_hash_digest(snap, out.as_mut_ptr(), 31)
    })]);
    t.words(&[before[2] as u64, live_handles()[2] as u64]);
    unsafe {
        vcr_hash_free(h);
        vcr_hash_free(snap);
        vcr_hash_free(std::ptr::null_mut());
    }
    t.words(&[u64::from(vcr_hash_new(0).is_null())]);
    pair(&live_handles(), &before, &mut t);
    drop(serial);
    t.verdict("running_hash_snapshots_and_counts");
}

#[test]
fn hmac_rfc4231_case_1() {
    let mut t = Trace::default();
    let key = [0x0bu8; 20];
    let mut out = [0u8; 32];
    let r = unsafe {
        vcr_hmac(
            hash::SHA256,
            key.as_ptr(),
            20,
            b"Hi There".as_ptr(),
            8,
            out.as_mut_ptr(),
            32,
        )
    };
    t.words(&[u64::from(r)]);
    record_hex(&out, &mut t);
    t.verdict("hmac_rfc4231_case_1");
}

#[test]
fn hkdf_rfc5869_case_1_and_quic_initial() {
    let mut t = Trace::default();
    let ikm = [0x0bu8; 22];
    let salt = hex("000102030405060708090a0b0c");
    let info = hex("f0f1f2f3f4f5f6f7f8f9");
    let mut prk = [0u8; 32];
    let r = unsafe {
        vcr_hkdf_extract(
            hash::SHA256,
            salt.as_ptr(),
            salt.len(),
            ikm.as_ptr(),
            ikm.len(),
            prk.as_mut_ptr(),
            32,
        )
    };
    t.words(&[u64::from(r)]);
    record_hex(&prk, &mut t);
    let mut okm = [0u8; 42];
    let r = unsafe {
        vcr_hkdf_expand(
            hash::SHA256,
            prk.as_ptr(),
            32,
            info.as_ptr(),
            info.len(),
            okm.as_mut_ptr(),
            42,
        )
    };
    t.words(&[u64::from(r)]);
    record_hex(&okm, &mut t);
    // Too long an output (more than 255 digests) or too short a PRK.
    let mut big = vec![0u8; 255 * 32 + 1];
    let r = unsafe {
        vcr_hkdf_expand(
            hash::SHA256,
            prk.as_ptr(),
            32,
            [].as_ptr(),
            0,
            big.as_mut_ptr(),
            big.len(),
        )
    };
    t.words(&[u64::from(r)]);
    t.bytes(&big);
    let r = unsafe {
        vcr_hkdf_expand(
            hash::SHA256,
            prk.as_ptr(),
            31,
            [].as_ptr(),
            0,
            okm.as_mut_ptr(),
            42,
        )
    };
    t.words(&[u64::from(r)]);
    // RFC 9001 §A.1: the QUIC v1 initial secret.
    let salt = hex("38762cf7f55934b34d179ae6a4c80cadccbb7f0a");
    let dcid = hex("8394c8f03e515708");
    let r = unsafe {
        vcr_hkdf_extract(
            hash::SHA256,
            salt.as_ptr(),
            salt.len(),
            dcid.as_ptr(),
            dcid.len(),
            prk.as_mut_ptr(),
            32,
        )
    };
    t.words(&[u64::from(r)]);
    record_hex(&prk, &mut t);
    t.verdict("hkdf_rfc5869_case_1_and_quic_initial");
}

fn aead(alg: u32, key: &[u8]) -> *mut Aead {
    unsafe { vcr_aead_new(alg, key.as_ptr(), key.len()) }
}

#[test]
fn aes_gcm_spec_cases_1_and_2() {
    let mut t = Trace::default();
    let serial = SERIAL.lock().unwrap();
    let before = live_handles();
    let a = aead(aead::AES_128_GCM, &[0; 16]);
    t.words(&[u64::from(a.is_null())]);
    if a.is_null() {
        return t.verdict("aes_gcm_spec_cases_1_and_2");
    };
    let nonce = [0u8; 12];
    // Case 1: empty plaintext and AAD.
    let mut buf = [0u8; 16];
    t.words(&[u64::from(unsafe {
        vcr_aead_seal(a, nonce.as_ptr(), 12, buf.as_mut_ptr(), 16, 0, 0)
    })]);
    record_hex(&buf, &mut t);
    // Case 2: 16 zero bytes.
    let mut buf = [0u8; 32];
    t.words(&[u64::from(unsafe {
        vcr_aead_seal(a, nonce.as_ptr(), 12, buf.as_mut_ptr(), 32, 0, 16)
    })]);
    record_hex(&buf, &mut t);
    t.words(&[u64::from(unsafe {
        vcr_aead_open(a, nonce.as_ptr(), 12, buf.as_mut_ptr(), 32, 0)
    })]);
    pair(&&buf[..16], &&[0; 16], &mut t);
    unsafe { vcr_aead_free(a) };
    pair(&live_handles(), &before, &mut t);
    drop(serial);
    t.verdict("aes_gcm_spec_cases_1_and_2");
}

#[test]
fn chacha20_poly1305_rfc8439_2_8_2() {
    let mut t = Trace::default();
    let serial = SERIAL.lock().unwrap();
    let key: Vec<u8> = (0x80..=0x9f).collect();
    let nonce = hex("070000004041424344454647");
    let aad = hex("50515253c0c1c2c3c4c5c6c7");
    let pt = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    let a = aead(aead::CHACHA20_POLY1305, &key);
    let mut buf = [aad.as_slice(), pt, &[0; 16]].concat();
    let r = unsafe {
        vcr_aead_seal(
            a,
            nonce.as_ptr(),
            12,
            buf.as_mut_ptr(),
            buf.len(),
            12,
            pt.len() as u64,
        )
    };
    t.words(&[u64::from(r)]);
    pair(&&buf[..12], &aad.as_slice(), &mut t);
    record_hex(&buf[12..28], &mut t);
    record_hex(&buf[buf.len() - 16..], &mut t);
    // A flipped AAD bit fails, and the buffer stays as it was.
    let mut bad = buf.clone();
    bad[0] ^= 1;
    let copy = bad.clone();
    let r = unsafe { vcr_aead_open(a, nonce.as_ptr(), 12, bad.as_mut_ptr(), bad.len(), 12) };
    t.words(&[u64::from(r)]);
    pair(&bad, &copy, &mut t);
    let r = unsafe { vcr_aead_open(a, nonce.as_ptr(), 12, buf.as_mut_ptr(), buf.len(), 12) };
    t.words(&[u64::from(r)]);
    pair(&&buf[12..12 + pt.len()], &pt.as_slice(), &mut t);
    unsafe { vcr_aead_free(a) };
    drop(serial);
    t.verdict("chacha20_poly1305_rfc8439_2_8_2");
}

#[test]
fn aead_lengths_and_codes() {
    let mut t = Trace::default();
    let serial = SERIAL.lock().unwrap();
    let before = live_handles();
    t.words(&[u64::from(aead(aead::AES_128_GCM, &[0; 32]).is_null())]);
    t.words(&[u64::from(aead(aead::AES_256_GCM, &[0; 16]).is_null())]);
    t.words(&[u64::from(aead(9, &[0; 32]).is_null())]);
    let a = aead(aead::AES_256_GCM, &[7; 32]);
    let mut buf = [5u8; 40];
    let n = [0u8; 12];
    // Nonce of the wrong length, buffer too short for aad + msg + tag, a
    // buffer too short to open: LENGTH, and nothing is written.
    t.words(&[u64::from(unsafe {
        vcr_aead_seal(a, n.as_ptr(), 11, buf.as_mut_ptr(), 40, 4, 4)
    })]);
    t.words(&[u64::from(unsafe {
        vcr_aead_seal(a, n.as_ptr(), 12, buf.as_mut_ptr(), 40, 4, 21)
    })]);
    t.words(&[u64::from(unsafe {
        vcr_aead_seal(a, n.as_ptr(), 12, buf.as_mut_ptr(), 40, u64::MAX, 1)
    })]);
    t.words(&[u64::from(unsafe {
        vcr_aead_open(a, n.as_ptr(), 12, buf.as_mut_ptr(), 40, 25)
    })]);
    t.bytes(&buf);
    // Bytes past aad + msg + tag are left alone.
    t.words(&[u64::from(unsafe {
        vcr_aead_seal(a, n.as_ptr(), 12, buf.as_mut_ptr(), 40, 4, 4)
    })]);
    t.bytes(&buf[24..]);
    t.words(&[u64::from(unsafe {
        vcr_aead_seal(std::ptr::null(), n.as_ptr(), 12, buf.as_mut_ptr(), 40, 4, 4)
    })]);
    unsafe { vcr_aead_free(a) };
    pair(&live_handles(), &before, &mut t);
    drop(serial);
    t.verdict("aead_lengths_and_codes");
}

#[test]
fn aes_block_fips197() {
    let mut t = Trace::default();
    let serial = SERIAL.lock().unwrap();
    let before = live_handles();
    for (key, want) in [
        (
            hex("000102030405060708090a0b0c0d0e0f"),
            "69c4e0d86a7b0430d8cdb78070b4c55a",
        ),
        (
            hex("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"),
            "8ea2b7ca516745bfeafc49904b496089",
        ),
    ] {
        let b = unsafe { vcr_aes_new(key.as_ptr(), key.len()) };
        t.words(&[u64::from(b.is_null())]);
        if b.is_null() {
            return t.verdict("aes_block_fips197");
        };
        let mut block = hex("00112233445566778899aabbccddeeff");
        t.words(&[u64::from(unsafe {
            vcr_aes_encrypt_block(b, block.as_mut_ptr(), 16)
        })]);
        pair(&block, &hex(want), &mut t);
        t.words(&[u64::from(unsafe {
            vcr_aes_encrypt_block(b, block.as_mut_ptr(), 15)
        })]);
        unsafe { vcr_aes_free(b) };
    }
    t.words(&[u64::from(
        unsafe { vcr_aes_new([0u8; 24].as_ptr(), 24) }.is_null(),
    )]);
    pair(&live_handles(), &before, &mut t);
    drop(serial);
    t.verdict("aes_block_fips197");
}

#[test]
fn chacha20_block_rfc8439_2_3_2_and_max_counter() {
    let mut t = Trace::default();
    let key: Vec<u8> = (0..32).collect();
    let nonce = hex("000000090000004a00000000");
    let mut out = [0u8; 64];
    let r = unsafe {
        vcr_chacha20_block(
            key.as_ptr(),
            32,
            1,
            nonce.as_ptr(),
            12,
            out.as_mut_ptr(),
            64,
        )
    };
    t.words(&[u64::from(r)]);
    record_hex(&out, &mut t);
    // The largest counter is defined (the QUIC sample chooses it).
    let r = unsafe {
        vcr_chacha20_block(
            key.as_ptr(),
            32,
            u32::MAX,
            nonce.as_ptr(),
            12,
            out.as_mut_ptr(),
            64,
        )
    };
    t.words(&[u64::from(r)]);
    let r = unsafe {
        vcr_chacha20_block(
            key.as_ptr(),
            31,
            1,
            nonce.as_ptr(),
            12,
            out.as_mut_ptr(),
            64,
        )
    };
    t.words(&[u64::from(r)]);
    t.verdict("chacha20_block_rfc8439_2_3_2_and_max_counter");
}

#[test]
fn x25519_rfc7748_6_1() {
    let mut t = Trace::default();
    let a = hex("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a");
    let b = hex("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb");
    let mut pa = [0u8; 32];
    let mut pb = [0u8; 32];
    unsafe {
        t.words(&[u64::from(vcr_x25519_base(
            a.as_ptr(),
            32,
            pa.as_mut_ptr(),
            32,
        ))]);
        t.words(&[u64::from(vcr_x25519_base(
            b.as_ptr(),
            32,
            pb.as_mut_ptr(),
            32,
        ))]);
    }
    record_hex(&pa, &mut t);
    record_hex(&pb, &mut t);
    let mut s1 = [0u8; 32];
    let mut s2 = [0u8; 32];
    unsafe {
        t.words(&[u64::from(vcr_x25519(
            a.as_ptr(),
            32,
            pb.as_ptr(),
            32,
            s1.as_mut_ptr(),
            32,
        ))]);
        t.words(&[u64::from(vcr_x25519(
            b.as_ptr(),
            32,
            pa.as_ptr(),
            32,
            s2.as_mut_ptr(),
            32,
        ))]);
    }
    let want = hex("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742");
    pair(&s1.to_vec(), &want, &mut t);
    pair(&s2.to_vec(), &want, &mut t);
    // A small-order point gives an all-zero secret: AUTH, nothing written.
    let mut s3 = [9u8; 32];
    t.words(&[u64::from(unsafe {
        vcr_x25519(a.as_ptr(), 32, [0u8; 32].as_ptr(), 32, s3.as_mut_ptr(), 32)
    })]);
    pair(&s3, &[9u8; 32], &mut t);
    t.verdict("x25519_rfc7748_6_1");
}

#[test]
fn ed25519_rfc8032_test_1() {
    let mut t = Trace::default();
    let seed = hex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60");
    let mut pk = [0u8; 32];
    let mut sig = [0u8; 64];
    unsafe {
        t.words(&[u64::from(vcr_ed25519_public(
            seed.as_ptr(),
            32,
            pk.as_mut_ptr(),
            32,
        ))]);
        t.words(&[u64::from(vcr_ed25519_sign(
            seed.as_ptr(),
            32,
            [].as_ptr(),
            0,
            sig.as_mut_ptr(),
            64,
        ))]);
    }
    record_hex(&pk, &mut t);
    record_hex(&sig, &mut t);
    unsafe {
        t.words(&[u64::from(vcr_ed25519_verify(
            pk.as_ptr(),
            32,
            [].as_ptr(),
            0,
            sig.as_ptr(),
            64,
        ))]);
        t.words(&[u64::from(vcr_ed25519_verify(
            pk.as_ptr(),
            32,
            b"x".as_ptr(),
            1,
            sig.as_ptr(),
            64,
        ))]);
        t.words(&[u64::from(vcr_ed25519_verify(
            pk.as_ptr(),
            32,
            [].as_ptr(),
            0,
            sig.as_ptr(),
            63,
        ))]);
        // The identity is a small-order key: refused by strict verification.
        let mut id = [0u8; 32];
        id[0] = 1;
        t.words(&[u64::from(vcr_ed25519_verify(
            id.as_ptr(),
            32,
            [].as_ptr(),
            0,
            sig.as_ptr(),
            64,
        ))]);
        t.words(&[u64::from(vcr_ed25519_check_public(pk.as_ptr(), 32))]);
        t.words(&[u64::from(vcr_ed25519_check_public(id.as_ptr(), 32))]);
        t.words(&[u64::from(vcr_ed25519_check_public(pk.as_ptr(), 31))]);
        // y = 2 is not on the curve.
        let mut off = [0u8; 32];
        off[0] = 2;
        t.words(&[u64::from(vcr_ed25519_check_public(off.as_ptr(), 32))]);
    }
    t.verdict("ed25519_rfc8032_test_1");
}

#[test]
fn mlkem768_round_trips_on_every_backend() {
    let mut t = Trace::default();
    let seed: Vec<u8> = (0..64).collect();
    let m = [0x42u8; 32];
    let mut first: Option<(Vec<u8>, Vec<u8>, Vec<u8>)> = None;
    for isa in [isa::PORTABLE, isa::AVX2, isa::NEON] {
        let mut ek = vec![0u8; MLKEM768_EK_LEN];
        let mut dk = vec![0u8; MLKEM768_DK_LEN];
        let r = unsafe {
            vcr_mlkem768_keygen(
                isa,
                seed.as_ptr(),
                64,
                ek.as_mut_ptr(),
                ek.len(),
                dk.as_mut_ptr(),
                dk.len(),
            )
        };
        let available = vcr_mlkem768_isa_available(isa);
        t.words(&[u64::from(available)]);
        if available == 0 {
            t.words(&[u64::from(r)]);
            continue;
        }
        t.words(&[u64::from(r)]);
        t.words(&[u64::from(unsafe {
            vcr_mlkem768_validate(isa, ek.as_ptr(), ek.len())
        })]);
        let mut ct = vec![0u8; MLKEM768_CT_LEN];
        let mut ss = [0u8; 32];
        let r = unsafe {
            vcr_mlkem768_encaps(
                isa,
                ek.as_ptr(),
                ek.len(),
                m.as_ptr(),
                32,
                ct.as_mut_ptr(),
                ct.len(),
                ss.as_mut_ptr(),
                32,
            )
        };
        t.words(&[u64::from(r)]);
        let mut back = [0u8; 32];
        let r = unsafe {
            vcr_mlkem768_decaps(
                isa,
                dk.as_ptr(),
                dk.len(),
                ct.as_ptr(),
                ct.len(),
                back.as_mut_ptr(),
                32,
            )
        };
        t.words(&[u64::from(r)]);
        t.bytes(&back);
        t.bytes(&ss);
        // Implicit rejection: a tampered ciphertext gives another secret.
        ct[0] ^= 1;
        let r = unsafe {
            vcr_mlkem768_decaps(
                isa,
                dk.as_ptr(),
                dk.len(),
                ct.as_ptr(),
                ct.len(),
                back.as_mut_ptr(),
                32,
            )
        };
        t.words(&[u64::from(r)]);
        t.bytes(&back);
        t.bytes(&ss);
        ct[0] ^= 1;
        // A coefficient >= q fails the modulus check.
        let mut bad = ek.clone();
        bad[0] = 0xff;
        bad[1] |= 0x0f;
        t.words(&[u64::from(unsafe {
            vcr_mlkem768_validate(isa, bad.as_ptr(), bad.len())
        })]);
        // Every backend computes the same bytes.
        let got = (ek, ct, ss.to_vec());
        match &first {
            None => first = Some(got),
            Some(f) => pair(&f, &&got, &mut t),
        }
    }
    t.words(&[first.is_some().into()]);
    t.words(&[u64::from(vcr_mlkem768_isa_available(7))]);
    t.verdict("mlkem768_round_trips_on_every_backend");
}

#[test]
fn pkcs8_signs_interoperable_signatures_and_preserves_outputs_on_failure() {
    let mut t = Trace::default();
    use ring::rand::SystemRandom;
    use ring::signature::{self as sig, EcdsaKeyPair, KeyPair, RsaKeyPair, UnparsedPublicKey};
    let rng = SystemRandom::new();
    let msg = b"test message";
    let sign = |alg, key: &[u8], output: &mut [u8], len: &mut u32| unsafe {
        vcr_pkcs8_sign(
            alg,
            key.as_ptr(),
            key.len(),
            msg.as_ptr(),
            msg.len(),
            output.as_mut_ptr(),
            output.len(),
            len,
            1,
        )
    };
    let mut check =
        |alg, key: &[u8], verify: &'static dyn sig::VerificationAlgorithm, public: &[u8]| {
            let mut output = [0; signing::MAX_SIGNATURE_BYTES];
            let mut len = 0;
            t.words(&[u64::from(sign(alg, key, &mut output, &mut len))]);
            let verified =
                UnparsedPublicKey::new(verify, public).verify(msg, &output[..len as usize]);
            t.words(&[verified.is_ok().into()]);
            let mut small = [0xaa];
            t.words(&[u64::from(sign(alg, key, &mut small, &mut len))]);
            pair(&small, &[0xaa], &mut t);
            let saved = (len, output);
            t.words(&[u64::from(sign(alg, &[], &mut output, &mut len))]);
            pair(&(len, output), &saved, &mut t);
        };
    for (alg, signing, verify) in [
        (
            signing::P256_SHA256,
            &sig::ECDSA_P256_SHA256_ASN1_SIGNING,
            &sig::ECDSA_P256_SHA256_ASN1,
        ),
        (
            signing::P384_SHA384,
            &sig::ECDSA_P384_SHA384_ASN1_SIGNING,
            &sig::ECDSA_P384_SHA384_ASN1,
        ),
    ] {
        let key = EcdsaKeyPair::generate_pkcs8(signing, &rng).unwrap();
        let pair = EcdsaKeyPair::from_pkcs8(signing, key.as_ref(), &rng).unwrap();
        check(alg, key.as_ref(), verify, pair.public_key().as_ref());
    }
    let key = include_bytes!("../fixtures/rsa2048.pk8");
    let pair = RsaKeyPair::from_pkcs8(key).unwrap();
    for (alg, verify) in [
        (signing::RSA_PSS_SHA256, &sig::RSA_PSS_2048_8192_SHA256),
        (signing::RSA_PSS_SHA384, &sig::RSA_PSS_2048_8192_SHA384),
        (signing::RSA_PSS_SHA512, &sig::RSA_PSS_2048_8192_SHA512),
    ] {
        check(alg, key, verify, pair.public_key().as_ref());
    }
    t.words(&[u64::from(sign(0, key, &mut [], &mut 0))]);
    t.verdict("pkcs8_signs_interoperable_signatures_and_preserves_outputs_on_failure");
}

#[test]
fn ecdsa_verifies_ring_signatures() {
    let mut t = Trace::default();
    use ring::rand::SystemRandom;
    use ring::signature::{self, EcdsaKeyPair, KeyPair};
    let rng = SystemRandom::new();
    for (sign, alg) in [
        (
            &signature::ECDSA_P256_SHA256_FIXED_SIGNING,
            ecdsa::P256_SHA256_FIXED,
        ),
        (
            &signature::ECDSA_P384_SHA384_FIXED_SIGNING,
            ecdsa::P384_SHA384_FIXED,
        ),
        (
            &signature::ECDSA_P256_SHA256_ASN1_SIGNING,
            ecdsa::P256_SHA256_ASN1,
        ),
        (
            &signature::ECDSA_P384_SHA384_ASN1_SIGNING,
            ecdsa::P384_SHA384_ASN1,
        ),
    ] {
        let pkcs8 = EcdsaKeyPair::generate_pkcs8(sign, &rng).unwrap();
        let kp = EcdsaKeyPair::from_pkcs8(sign, pkcs8.as_ref(), &rng).unwrap();
        let msg = b"attestation report";
        let sig = kp.sign(&rng, msg).unwrap();
        let pk = kp.public_key().as_ref();
        let v = |m: &[u8]| unsafe {
            vcr_ecdsa_verify(
                alg,
                pk.as_ptr(),
                pk.len(),
                m.as_ptr(),
                m.len(),
                sig.as_ref().as_ptr(),
                sig.as_ref().len(),
            )
        };
        t.words(&[u64::from(v(msg))]);
        t.words(&[u64::from(v(b"attestation repors"))]);
    }
    // The mixed-digest ASN.1 codes (X.509 paths) are known, so a bad key
    // is an authentication failure, not an unsupported algorithm.
    for alg in [ecdsa::P256_SHA384_ASN1, ecdsa::P384_SHA256_ASN1] {
        t.words(&[u64::from(unsafe {
            vcr_ecdsa_verify(alg, [].as_ptr(), 0, [].as_ptr(), 0, [].as_ptr(), 0)
        })]);
    }
    t.words(&[u64::from(unsafe {
        vcr_ecdsa_verify(9, [].as_ptr(), 0, [].as_ptr(), 0, [].as_ptr(), 0)
    })]);
    t.verdict("ecdsa_verifies_ring_signatures");
}

#[test]
fn random_ct_eq_and_zeroize() {
    let mut t = Trace::default();
    let mut a = [0u8; 64];
    let mut b = [0u8; 64];
    unsafe {
        t.words(&[u64::from(vcr_random(a.as_mut_ptr(), 64))]);
        t.words(&[u64::from(vcr_random(b.as_mut_ptr(), 64))]);
    }
    t.bytes(&a);
    t.bytes(&b);
    unsafe {
        t.words(&[u64::from(vcr_ct_eq(a.as_ptr(), 64, a.as_ptr(), 64))]);
        t.words(&[u64::from(vcr_ct_eq(a.as_ptr(), 64, b.as_ptr(), 64))]);
        t.words(&[u64::from(vcr_ct_eq(a.as_ptr(), 64, a.as_ptr(), 63))]);
        vcr_zeroize(a.as_mut_ptr(), 64);
    }
    pair(&a, &[0u8; 64], &mut t);
    t.verdict("random_ct_eq_and_zeroize");
}

#[test]
fn symbols_cover_every_call() {
    let mut t = Trace::default();
    let names: Vec<&str> = symbols().iter().map(|(n, _)| *n).collect();
    let vsys = include_str!("../../../../packages/vesper-crypto/crypto.vsys");
    let declared: Vec<&str> = vsys
        .lines()
        .filter_map(|l| l.trim().strip_prefix("fn "))
        .map(|l| &l[..l.find('(').unwrap()])
        .collect();
    pair(&names, &declared, &mut t);
    t.verdict("symbols_cover_every_call");
}

/// RSA PSS and PKCS #1 v1.5 against ring signatures made with a throwaway
/// 2048-bit test key (tests/fixtures/rsa2048.pk8, PKCS #8 DER, made with
/// `openssl genrsa -traditional 2048 | openssl pkcs8 -topk8 -nocrypt -outform der`).
#[test]
fn rsa_verifies_ring_signatures() {
    let mut t = Trace::default();
    use ring::rand::SystemRandom;
    use ring::signature::{self, KeyPair, RsaKeyPair};
    let kp = RsaKeyPair::from_pkcs8(include_bytes!("../fixtures/rsa2048.pk8")).unwrap();
    let rng = SystemRandom::new();
    let pk = kp.public_key().as_ref();
    let msg = b"tuf root metadata";
    let pads: [(&'static dyn signature::RsaEncoding, u32); 6] = [
        (&signature::RSA_PSS_SHA256, rsa::PSS_SHA256),
        (&signature::RSA_PSS_SHA384, rsa::PSS_SHA384),
        (&signature::RSA_PSS_SHA512, rsa::PSS_SHA512),
        (&signature::RSA_PKCS1_SHA256, rsa::PKCS1_SHA256),
        (&signature::RSA_PKCS1_SHA384, rsa::PKCS1_SHA384),
        (&signature::RSA_PKCS1_SHA512, rsa::PKCS1_SHA512),
    ];
    for (pad, alg) in pads {
        let mut sig = vec![0u8; kp.public().modulus_len()];
        kp.sign(pad, &rng, msg, &mut sig).unwrap();
        let v = |a: u32, m: &[u8]| unsafe {
            vcr_rsa_verify(
                a,
                pk.as_ptr(),
                pk.len(),
                m.as_ptr(),
                m.len(),
                sig.as_ptr(),
                sig.len(),
            )
        };
        t.words(&[u64::from(v(alg, msg))]);
        t.words(&[u64::from(v(alg, b"tuf root metadatb"))]);
        // A PSS signature is not a PKCS #1 one, and back.
        let other = if alg <= rsa::PSS_SHA512 {
            alg + 3
        } else {
            alg - 3
        };
        t.words(&[u64::from(v(other, msg))]);
    }
    t.words(&[u64::from(unsafe {
        vcr_rsa_verify(9, [].as_ptr(), 0, [].as_ptr(), 0, [].as_ptr(), 0)
    })]);
    t.verdict("rsa_verifies_ring_signatures");
}

// The private keys are non-exportable. Check mutual agreement and
// consumption on success, malformed peer input and abandoned exchange.
#[test]
fn ephemeral_ecdh_consumes_the_key_on_every_exit() {
    let mut t = Trace::default();
    let serial = SERIAL.lock().unwrap();
    let before = live_ecdh_handles();
    const SENTINEL: u8 = 0xa5;
    for (group, point_len, shared_len) in [(ecdh::P256, 65, 32), (ecdh::P384, 97, 48)] {
        let new = |point: &mut [u8]| {
            // SAFETY: the call writes only the provided public point buffer.
            unsafe { vcr_ecdh_new(group, point.as_mut_ptr(), point.len()) }
        };
        let mut public_a = vec![0; point_len];
        let mut public_b = vec![0; point_len];
        let a = new(&mut public_a);
        let b = new(&mut public_b);
        t.words(&[a.is_null().into(), b.is_null().into()]);
        if a.is_null() || b.is_null() {
            return t.verdict("ephemeral_ecdh_consumes_the_key_on_every_exit");
        };
        t.words(&[before as u64, live_ecdh_handles() as u64]);
        let agree = |key, peer: &[u8], dst: &mut [u8]| {
            // SAFETY: callers consume each newly generated handle once.
            unsafe { vcr_ecdh_agree(key, peer.as_ptr(), peer.len(), dst.as_mut_ptr(), dst.len()) }
        };
        let slot = EcdhSlot::default();
        t.words(&[u64::from(vcr_ecdh_take(&slot).is_null())]);
        // SAFETY: each call consumes the supplied live key.
        unsafe {
            t.words(&[u64::from(vcr_ecdh_put(&slot, a))]);
            t.words(&[u64::from(vcr_ecdh_put(&slot, new(&mut vec![0; point_len])))]);
        }
        t.words(&[before as u64, live_ecdh_handles() as u64]);
        let a = vcr_ecdh_take(&slot);
        t.words(&[u64::from(a.is_null())]);
        if a.is_null() {
            return t.verdict("ephemeral_ecdh_consumes_the_key_on_every_exit");
        };
        t.words(&[u64::from(vcr_ecdh_take(&slot).is_null())]);
        let mut first = vec![SENTINEL; shared_len];
        let mut second = vec![0; shared_len];
        t.words(&[u64::from(agree(a, &public_b, &mut first))]);
        t.words(&[u64::from(agree(b, &public_a, &mut second))]);
        pair(&first, &second, &mut t);
        pair(&live_ecdh_handles(), &before, &mut t);

        let mut unchanged = vec![SENTINEL; shared_len];
        public_b.fill(0);
        t.words(&[u64::from(agree(
            new(&mut public_a),
            &public_b,
            &mut unchanged,
        ))]);
        t.words(&[u64::from(agree(
            new(&mut public_a),
            &public_b,
            &mut unchanged[1..],
        ))]);
        t.words(&[u64::from(new(&mut unchanged).is_null())]);
        pair(&unchanged, &vec![SENTINEL; shared_len], &mut t);
        // SAFETY: the freshly generated handle has not been consumed.
        unsafe {
            t.words(&[u64::from(vcr_ecdh_put(&slot, new(&mut public_a)))]);
            vcr_ecdh_free(vcr_ecdh_take(&slot));
        }
        t.words(&[u64::from(vcr_ecdh_take(&slot).is_null())]);
        pair(&live_ecdh_handles(), &before, &mut t);
    }
    drop(serial);
    t.verdict("ephemeral_ecdh_consumes_the_key_on_every_exit");
}
