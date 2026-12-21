//! Collect the independent hash oracles and vendored C output.
//! The native Vesper consumer checks each response against the vectors or
//! the matching reference, including rejected input and untouched output.
const BINARY: &str = "VESPER_STD_HASH_TEST";
const SUITE: &str = "std-hash";
#[path = "../../../../tests/integration/host/trace.rs"]
pub mod trace;
use trace::Trace;

#[path = "../support/mod.rs"]
mod support;
use std::{
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

static NEXT: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!(
            "vesper-std-hash-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
}
impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn links_executables() -> bool {
    cfg!(unix)
        && Command::new("cc")
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
}

const STD: &str = "packages/vesper-std";

const FNV0: u64 = 14695981039346656037;

fn fold(acc: u64, bytes: &[u8]) -> u64 {
    bytes
        .iter()
        .fold(acc, |h, &b| (h ^ u64::from(b)).wrapping_mul(1099511628211))
}

/// XXH64 (xxHash specification 0.8), checked against the C implementation's
/// vectors below.
fn xxh64(data: &[u8], seed: u64) -> u64 {
    const P1: u64 = 0x9E3779B185EBCA87;
    const P2: u64 = 0xC2B2AE3D27D4EB4F;
    const P3: u64 = 0x165667B19E3779F9;
    const P4: u64 = 0x85EBCA77C2B2AE63;
    const P5: u64 = 0x27D4EB2F165667C5;
    let round = |acc: u64, x: u64| {
        acc.wrapping_add(x.wrapping_mul(P2))
            .rotate_left(31)
            .wrapping_mul(P1)
    };
    let merge = |acc: u64, v: u64| (acc ^ round(0, v)).wrapping_mul(P1).wrapping_add(P4);
    let u64_at = |i: usize| u64::from_le_bytes(data[i..i + 8].try_into().unwrap());
    let n = data.len();
    let mut i = 0;
    let mut h = if n >= 32 {
        let mut v = [
            seed.wrapping_add(P1).wrapping_add(P2),
            seed.wrapping_add(P2),
            seed,
            seed.wrapping_sub(P1),
        ];
        while i + 32 <= n {
            for (k, lane) in v.iter_mut().enumerate() {
                *lane = round(*lane, u64_at(i + 8 * k));
            }
            i += 32;
        }
        let mut h = v[0]
            .rotate_left(1)
            .wrapping_add(v[1].rotate_left(7))
            .wrapping_add(v[2].rotate_left(12))
            .wrapping_add(v[3].rotate_left(18));
        for lane in v {
            h = merge(h, lane);
        }
        h
    } else {
        seed.wrapping_add(P5)
    };
    h = h.wrapping_add(n as u64);
    while i + 8 <= n {
        h ^= round(0, u64_at(i));
        h = h.rotate_left(27).wrapping_mul(P1).wrapping_add(P4);
        i += 8;
    }
    if i + 4 <= n {
        let w = u32::from_le_bytes(data[i..i + 4].try_into().unwrap());
        h ^= u64::from(w).wrapping_mul(P1);
        h = h.rotate_left(23).wrapping_mul(P2).wrapping_add(P3);
        i += 4;
    }
    for &b in &data[i..] {
        h ^= u64::from(b).wrapping_mul(P5);
        h = h.rotate_left(11).wrapping_mul(P1);
    }
    h ^= h >> 33;
    h = h.wrapping_mul(P2);
    h ^= h >> 29;
    h = h.wrapping_mul(P3);
    h ^ (h >> 32)
}

fn fnv1a32(data: &[u8]) -> u32 {
    data.iter().fold(2166136261u32, |h, &b| {
        (h ^ u32::from(b)).wrapping_mul(16777619)
    })
}

#[test]
fn rust_references_match_official_vectors() {
    let mut trace = Trace::default();
    // BLAKE3 (the official test vectors and the reference paper).
    trace.bytes(blake3::hash(b"").to_hex().as_bytes());
    trace.bytes(blake3::hash(b"abc").to_hex().as_bytes());
    // XXH64 vectors of the C implementation.
    let hundred: Vec<u8> = (0..100u8).collect();
    trace.words(&[xxh64(b"", 0)]);
    trace.words(&[xxh64(&[42], 0)]);
    trace.words(&[xxh64(b"Hello, world!\0", 0)]);
    trace.words(&[xxh64(&hundred, 0)]);
    trace.words(&[xxh64(b"", 0xae05_4331_1b70_2d91)]);
    trace.words(&[xxh64(&hundred, 0xae05_4331_1b70_2d91)]);
    // FNV-1a test vectors (Fowler, Noll, Vo).
    trace.words(&[fold(FNV0, b"a")]);
    trace.words(&[u64::from(fnv1a32(b"a"))]);
    trace.verdict("rust_references_match_official_vectors");
}

fn host_target() -> Option<(&'static str, &'static str)> {
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        Some(("x86_64-unknown-linux-gnu", "sysv64"))
    } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        Some(("aarch64-unknown-linux-gnu", "aapcs64"))
    } else if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        Some(("aarch64-apple-darwin", "darwin64"))
    } else if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
        Some(("x86_64-pc-windows-msvc", "win64"))
    } else {
        None
    }
}

/// The C that hash-sys's `[package] objects` name for the host (the
/// wrappers, in manifest order), read from its Loom.toml.
fn host_c_objects() -> Vec<PathBuf> {
    let dir = support::repo_root().join(STD).join("hash/sys");
    let manifest = fs::read_to_string(dir.join("Loom.toml")).unwrap();
    let list = manifest.split("objects = [").nth(1).unwrap();
    let list = &list[..list.find(']').unwrap()];
    let arch = std::env::consts::ARCH;
    list.split('"')
        .skip(1)
        .step_by(2)
        .map(|e| dir.join(e.replace("@ARCH@", arch)))
        .filter(|f| f.is_file())
        .collect()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn c_bytes(bytes: &[u8]) -> String {
    let items: Vec<String> = bytes.iter().map(|b| format!("0x{b:02x}")).collect();
    format!(
        "{{{}}}",
        if items.is_empty() {
            "0".into()
        } else {
            items.join(", ")
        }
    )
}

/// The refusal rules of the `.vsys` library, against the C compiled from
/// hash-sys's `[package] objects`: a key that is not 32 bytes or a context
/// that is not UTF-8 gives NULL (`None`), and the one-shot derivation
/// returns 0 and leaves its output as it was. Good contexts (multi-byte
/// UTF-8, U+10FFFF, words of ASCII) match the `blake3` crate.
#[test]
fn sys_c_refuses_bad_keys_and_contexts() {
    let mut trace = Trace::default();
    if !links_executables() || host_target().is_none() {
        eprintln!("no C compiler or .vsys target; C refusal evidence unavailable");
        return;
    }
    const KEY: &[u8; 32] = b"whats the Elvish word for friend";
    let bad: [&[u8]; 9] = [
        &[0xff],
        &[0xc0, 0x80],             // overlong
        &[0xe0, 0x80, 0x80],       // overlong
        &[0xed, 0xa0, 0x80],       // surrogate
        &[0xf4, 0x90, 0x80, 0x80], // above U+10FFFF
        &[0xe2, 0x82],             // truncated
        &[b'a', 0x80],
        b"eight ok\xff",    // after a whole ASCII word
        b"seven o\xc0\x80", // overlong across a word
    ];
    let good = [
        "",
        "é",
        "€",
        "𐍈",
        "a\u{10ffff}",
        "eight ok",
        "sixteen bytes ok",
        "eight ok é",
    ];
    let mut c = String::from(
        "#include <stdint.h>\n#include <stdio.h>\n#include <stddef.h>\n\
         void *vesper_blake3_new_keyed(const uint8_t *, size_t);\n\
         void *vesper_blake3_new_derive_key(const uint8_t *, size_t);\n\
         void vesper_blake3_update(void *, const uint8_t *, size_t);\n\
         void vesper_blake3_finalize(const void *, uint8_t *, size_t);\n\
         void vesper_blake3_free(void *);\n\
         uint32_t vesper_blake3_derive_key_hash(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t);\n\
         static void put(const uint8_t *b, size_t n) { for (size_t i = 0; i < n; i++) printf(\"%02x\", b[i]); printf(\"\\n\"); }\n\
         static void keyed(const uint8_t *k, size_t n) {\n\
           void *h = vesper_blake3_new_keyed(k, n);\n\
           if (h == NULL) { printf(\"null\\n\"); return; }\n\
           uint8_t out[32]; vesper_blake3_update(h, (const uint8_t *)\"x\", 1); vesper_blake3_finalize(h, out, 32); vesper_blake3_free(h); put(out, 32);\n\
         }\n\
         static void derive(const uint8_t *c, size_t n) {\n\
           void *h = vesper_blake3_new_derive_key(c, n);\n\
           if (h == NULL) { printf(\"null\\n\"); } else {\n\
             uint8_t out[32]; vesper_blake3_update(h, (const uint8_t *)\"x\", 1); vesper_blake3_finalize(h, out, 32); vesper_blake3_free(h); put(out, 32);\n\
           }\n\
           uint8_t once[32]; for (int i = 0; i < 32; i++) once[i] = 7;\n\
           uint32_t ok = vesper_blake3_derive_key_hash(c, n, (const uint8_t *)\"x\", 1, once, 32);\n\
           printf(\"%u \", ok); put(once, 32);\n\
         }\n\
         int main(void) {\n",
    );
    let key = c_bytes(KEY);
    c.push_str(&format!(
        "  {{ static const uint8_t k[] = {key}; keyed(k, 31); keyed(k, 32); }}\n  {{ static const uint8_t k[33] = {key}; keyed(k, 33); }}\n"
    ));
    let mut reference = Trace::default();
    let crate_derive = |ctx: &str| {
        let mut h = blake3::Hasher::new_derive_key(ctx);
        h.update(b"x");
        hex(h.finalize().as_bytes())
    };
    let mut h = blake3::Hasher::new_keyed(KEY);
    h.update(b"x");
    reference.bytes(h.finalize().to_hex().as_bytes());
    for b in bad {
        trace.words(&[u64::from(std::str::from_utf8(b).is_ok())]);
        c.push_str(&format!(
            "  {{ static const uint8_t c[] = {}; derive(c, {}); }}\n",
            c_bytes(b),
            b.len()
        ));
    }
    for g in good {
        c.push_str(&format!(
            "  {{ static const uint8_t c[] = {}; derive(c, {}); }}\n",
            c_bytes(g.as_bytes()),
            g.len()
        ));
        reference.bytes(crate_derive(g).as_bytes());
    }
    c.push_str("  return 0;\n}\n");
    let t = Temp::new();
    let main = t.0.join("refusals.c");
    fs::write(&main, c).unwrap();
    let exe = t.0.join("refusals");
    let built = Command::new("cc")
        .arg("-O2")
        .arg(&main)
        .args(host_c_objects())
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    trace.words(&[u64::from(built.status.success())]);
    if !built.status.success() {
        eprintln!("{}", String::from_utf8_lossy(&built.stderr));
        return trace.verdict("sys_c_refuses_bad_keys_and_contexts");
    }
    let out = Command::new(&exe).output().unwrap();
    trace.words(&[u64::from(out.status.success())]);
    trace.bytes(&reference.0);
    for line in std::str::from_utf8(&out.stdout).unwrap().lines() {
        trace.bytes(line.as_bytes());
    }
    trace.verdict("sys_c_refuses_bad_keys_and_contexts");
}

/// The vendored C is the release the `blake3` dev-dependency pins, so the
/// crate is a valid reference for it.
#[test]
fn vendored_c_is_the_crate_version() {
    let mut trace = Trace::default();
    let header =
        fs::read_to_string(support::repo_root().join(STD).join("hash/sys/c/blake3.h")).unwrap();
    trace.bytes(header.as_bytes());
    trace.verdict("vendored_c_is_the_crate_version");
}
