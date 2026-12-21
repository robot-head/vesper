//! `VVec` strip-mining: every profile available here must agree bit for bit
//! with a scalar reference at its own vector length.
//!
//! Scalar profiles at many lane counts always run. SVE and RVV run when the
//! CPU has them (under QEMU: see .github/workflows/scalable-vectors.yml);
//! `VESPER_REQUIRE_SVE=1` / `VESPER_REQUIRE_RVV=1` turn "unavailable" into a
//! failure so a QEMU job cannot silently skip them.
pub mod observations;

use vesper_simd::ScanResult;
use vesper_simd::vvec::{
    IsaProfile, Lmul, MAX_LANES, Rvv, Scalar, Sve, VMask, VVec, VectorIsa, VvecError, kernels,
    scan_record_delimiters,
};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.next() as u8).collect()
    }
}

fn reference(data: &[u8], delim: u8) -> ScanResult {
    ScanResult {
        matches: data.iter().filter(|b| **b == delim).count() as u64,
        xor: data.iter().fold(0, |a, b| a ^ b),
    }
}

fn required(var: &str) -> bool {
    std::env::var(var).is_ok_and(|v| v == "1")
}

/// A mask with lanes chosen from `rng`, within `p`'s lanes.
fn random_mask<P: IsaProfile>(p: P, rng: &mut Rng) -> VMask<P> {
    let mut m = VMask::none(p);
    for i in 0..p.lanes() {
        if rng.next() & 3 != 0 {
            m = m.or(p.active_mask(0, i + 1).and_not(p.active_mask(0, i)));
        }
    }
    m
}

#[test]
fn random_masks_cover_every_lane() {
    crate::observations::collect("vvec/random_masks_cover_every_lane", || {
        let p = Scalar::new(100).unwrap();
        let mut rng = Rng(5);
        let mut seen = VMask::none(p);
        let mut holes = false;
        for _ in 0..32 {
            let m = random_mask(p, &mut rng);
            holes |= m.any() && m.count_ones() < m.last_active().unwrap() + 1;
            seen = seen.or(m);
        }
        crate::observations::pair("seen", &seen, &VMask::all(p));
        crate::observations::sample("holes", &holes);
    })
}

#[test]
fn mask_ops_across_scalar_widths_keep_the_left_profile() {
    crate::observations::collect(
        "vvec/mask_ops_across_scalar_widths_keep_the_left_profile",
        || {
            let narrow = Scalar::new(1).unwrap();
            let wide = Scalar::new(2).unwrap();
            let m = VMask::none(narrow).or(VMask::all(wide));
            crate::observations::sample("m.count ones", &m.count_ones());
            crate::observations::pair("m", &m, &VMask::all(narrow));
            crate::observations::sample("xor", &m.xor(VMask::all(wide)).count_ones());
            let v = VVec::load_masked(&[10, 20], 0, &m, 0).unwrap();
            crate::observations::pair("lanes", &v.as_slice(), &&[10]);
        },
    )
}

fn vec_of<P: IsaProfile>(p: P, bytes: &[u8]) -> VVec<P> {
    let mask = p.active_mask(0, bytes.len().min(p.lanes()));
    VVec::load_masked(bytes, 0, &mask, 0).unwrap()
}

/// Everything a profile must do, checked against plain Rust at the same
/// lane count.
fn check_profile<P: IsaProfile>(p: P, seed: u64) {
    // Keep each trace bounded without sampling the lane or offset matrix.
    crate::observations::collect("vvec/profile", || {
        let n = p.lanes();
        crate::observations::sample(
            "check_profile.bounded length",
            &(1..=MAX_LANES).contains(&n),
        );
        let mut rng = Rng(seed);

        // Governing predicates.
        for total in [0, 1, n - 1, n, n + 1, 3 * n + 5] {
            for offset in [0, 1, n / 2, n, total, total + 1] {
                let m = p.active_mask(offset, total);
                let want = n.min(total.saturating_sub(offset));
                crate::observations::pair("check_profile.popcount", &m.count_ones(), &want);
                crate::observations::pair("check_profile.profile popcount", &p.count(&m), &want);
                for lane in 0..MAX_LANES {
                    crate::observations::pair(
                        "check_profile.mask lane",
                        &m.test(lane),
                        &(lane < want),
                    );
                }
            }
        }
        let all = VMask::all(p);
        crate::observations::pair("check_profile.all lanes", &all.count_ones(), &n);
        crate::observations::sample("check_profile.complement", &(!all).count_ones());
        crate::observations::pair("check_profile.zero complement", &!VMask::none(p), &all);

        // Splat.
        for v in [0u8, 1, 0x5c, 0x80, 0xff] {
            crate::observations::pair(
                "check_profile.splat",
                &VVec::splat(p, v).as_slice(),
                &vec![v; n].as_slice(),
            );
        }

        // Masked loads and stores against a model, including strips that run
        // past the end of the slice with only in-bounds lanes active.
        for _ in 0..64 {
            let len = (rng.next() as usize) % (3 * n + 2);
            let data = rng.bytes(len);
            let offset = if len == 0 {
                0
            } else {
                (rng.next() as usize) % len
            };
            let mask = random_mask(p, &mut rng).and(p.active_mask(offset, len));
            let passthru = rng.next() as u8;
            let v = VVec::load_masked(&data, offset, &mask, passthru).unwrap();
            for i in 0..n {
                let want = if mask.test(i) {
                    data[offset + i]
                } else {
                    passthru
                };
                crate::observations::pair("check_profile.load", &v.as_slice()[i], &want);
            }
            let mut out = rng.bytes(len);
            let before = out.clone();
            let src = VVec::splat(p, 0xa5).bit_xor(&v);
            src.store_masked(&mut out, offset, &mask).unwrap();
            for (j, (got, old)) in out.iter().zip(&before).enumerate() {
                let lane = j.wrapping_sub(offset);
                let want = if j >= offset && mask.test(lane) {
                    src.as_slice()[lane]
                } else {
                    *old
                };
                crate::observations::pair("check_profile.store", got, &want);
            }
        }

        // An active lane past the end is a typed error, not a partial result.
        let data = rng.bytes(n);
        let mask = p.active_mask(0, n);
        crate::observations::pair(
            "check_profile.out of bounds",
            &VVec::load_masked(&data, 1, &mask, 0),
            &Err(VvecError::OutOfBounds {
                offset: 1,
                lane: n - 1,
                len: n,
            }),
        );
        let mut out = vec![0u8; n];
        crate::observations::sample(
            "check_profile.short store",
            &VVec::splat(p, 1).store_masked(&mut out, 1, &mask).is_err(),
        );
        crate::observations::pair("check_profile.unchanged bytes", &out, &vec![0u8; n]);
        crate::observations::sample(
            "check_profile.bad offset",
            &VVec::load_masked(&data, usize::MAX, &mask, 0).is_err(),
        );
        // An empty mask may sit anywhere.
        let none = VMask::none(p);
        crate::observations::pair(
            "check_profile.inactive mask",
            &VVec::load_masked(&data, usize::MAX, &none, 7).unwrap(),
            &VVec::splat(p, 7),
        );

        // Lane-wise operations and reductions.
        for _ in 0..64 {
            let (a, b) = (rng.bytes(n), rng.bytes(n));
            let mut b = b;
            for i in 0..n {
                if rng.next() & 3 == 0 {
                    b[i] = a[i];
                }
            }
            let (va, vb) = (vec_of(p, &a), vec_of(p, &b));
            let eq = va.simd_eq(&vb);
            let lt = va.simd_lt(&vb);
            for i in 0..n {
                crate::observations::pair("check_profile.equal", &eq.test(i), &(a[i] == b[i]));
                crate::observations::pair("check_profile.less", &lt.test(i), &(a[i] < b[i]));
            }
            crate::observations::sample(
                "check_profile.unused lanes",
                &(!eq.test(n) && !lt.test(n)),
            );
            let zip =
                |f: fn(u8, u8) -> u8| a.iter().zip(&b).map(|(x, y)| f(*x, *y)).collect::<Vec<_>>();
            crate::observations::pair(
                "check_profile.exclusive or",
                &va.bit_xor(&vb).as_slice(),
                &zip(|x, y| x ^ y),
            );
            crate::observations::pair(
                "check_profile.and",
                &va.bit_and(&vb).as_slice(),
                &zip(|x, y| x & y),
            );
            crate::observations::pair(
                "check_profile.or",
                &va.bit_or(&vb).as_slice(),
                &zip(|x, y| x | y),
            );
            crate::observations::pair(
                "check_profile.wrapping sum",
                &va.wrapping_add(&vb).as_slice(),
                &zip(u8::wrapping_add),
            );
            crate::observations::pair(
                "check_profile.reduced xor",
                &va.reduce_xor(),
                &a.iter().fold(0, |x, y| x ^ y),
            );
        }

        // The §14.3 scanner, per-op and whole-loop, at every offset and length.
        let buf = {
            let mut b = rng.bytes(4096 + 64);
            for i in (0..b.len()).step_by(7) {
                b[i] = b'\n';
            }
            b
        };
        for delim in [0u8, 7, b'\n', 255] {
            crate::observations::collect("vvec/scans", || {
                for offset in 0..32 {
                    for len in (0..300).chain([1000, 4096]) {
                        let data = &buf[offset..offset + len];
                        let want = reference(data, delim);
                        let (m, x) = scan_record_delimiters(p, data, delim);
                        crate::observations::pair(
                            "check_profile.manual",
                            &ScanResult { matches: m, xor: x },
                            &want,
                        );
                        crate::observations::pair(
                            "check_profile.kernel",
                            &kernels::scan(&p, data, delim),
                            &want,
                        );
                    }
                }
            });
        }
    });
}

/// A hardware profile must also agree with the scalar profile of the same
/// width on identical inputs, operation by operation.
fn check_against_scalar<P: IsaProfile>(p: P) {
    crate::observations::collect("vvec/hardware", || {
        let s = Scalar::new(p.lanes()).unwrap();
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        for _ in 0..256 {
            let len = (rng.next() as usize) % (2 * p.lanes() + 1) + 1;
            let data = rng.bytes(len);
            let offset = (rng.next() as usize) % len;
            let pass = rng.next() as u8;
            let hw = VVec::load_masked(&data, offset, &p.active_mask(offset, len), pass).unwrap();
            let sw = VVec::load_masked(&data, offset, &s.active_mask(offset, len), pass).unwrap();
            crate::observations::pair("check_against_scalar.load", &hw.as_slice(), &sw.as_slice());
            crate::observations::pair(
                "check_against_scalar.reduce",
                &hw.reduce_xor(),
                &sw.reduce_xor(),
            );
            let needle = data[offset];
            crate::observations::pair(
                "check_against_scalar.equal",
                &hw.simd_eq(&VVec::splat(p, needle)).words(),
                &sw.simd_eq(&VVec::splat(s, needle)).words(),
            );
            crate::observations::pair(
                "check_against_scalar.less",
                &hw.simd_lt(&VVec::splat(p, needle)).words(),
                &sw.simd_lt(&VVec::splat(s, needle)).words(),
            );
        }
    });
}

#[test]
fn scalar_profiles_at_many_vector_lengths() {
    crate::observations::collect("vvec/scalar_profiles_at_many_vector_lengths", || {
        for lanes in [1, 3, 16, 17, 32, 48, 64, 100, 128, 192, 256] {
            check_profile(Scalar::new(lanes).unwrap(), lanes as u64 + 1);
        }
        crate::observations::pair(
            "zero lanes",
            &Scalar::new(0),
            &Err(VvecError::InvalidLanes(0)),
        );
        crate::observations::pair(
            "excess lanes",
            &Scalar::new(MAX_LANES + 1),
            &Err(VvecError::InvalidLanes(MAX_LANES + 1)),
        );
    })
}

#[test]
fn sve_profile_matches_scalar() {
    crate::observations::collect("vvec/sve_profile_matches_scalar", || {
        let profile = Sve::detect();
        crate::observations::pair(
            "detection",
            &profile.is_ok(),
            &VectorIsa::Sve.is_available(),
        );
        match profile {
            Ok(p) => {
                eprintln!(
                    "SVE vector length: {} bytes ({} bits)",
                    p.lanes(),
                    p.lanes() * 8
                );
                check_profile(p, 11);
                check_against_scalar(p);
            }
            Err(e) => {
                crate::observations::sample("require sve", &required("VESPER_REQUIRE_SVE"));
                crate::observations::sample(
                    "unsupported",
                    &(matches!(e, VvecError::Unavailable(VectorIsa::Sve))
                        || cfg!(target_arch = "aarch64")),
                );
                eprintln!("SVE unavailable here ({e}); skipped");
            }
        }
    })
}

#[test]
fn rvv_profile_matches_scalar() {
    crate::observations::collect("vvec/rvv_profile_matches_scalar", || {
        let profile = Rvv::detect();
        crate::observations::pair(
            "detection",
            &profile.is_ok(),
            &VectorIsa::Rvv.is_available(),
        );
        match profile {
            Ok(p) => {
                crate::observations::pair("default group", &p.lmul(), &Lmul::M1);
                for lmul in [Lmul::M1, Lmul::M2, Lmul::M4, Lmul::M8] {
                    let bytes = p.lanes() * lmul.registers();
                    let profile = Rvv::detect_with_lmul(lmul);
                    if bytes > MAX_LANES {
                        crate::observations::pair(
                            "oversized group",
                            &profile,
                            &Err(VvecError::VectorTooLong {
                                isa: VectorIsa::Rvv,
                                bytes,
                            }),
                        );
                        continue;
                    }
                    let group = profile.unwrap();
                    eprintln!("RVV {lmul:?}: {bytes} lanes");
                    crate::observations::pair("group width", &group.lanes(), &bytes);
                    crate::observations::pair("register group", &group.lmul(), &lmul);
                    check_profile(group, 13);
                    check_against_scalar(group);
                }
            }
            Err(e) => {
                crate::observations::sample("require rvv", &required("VESPER_REQUIRE_RVV"));
                crate::observations::sample(
                    "group detection",
                    &Rvv::detect_with_lmul(Lmul::M8).is_err(),
                );
                eprintln!("RVV unavailable here ({e}); skipped");
            }
        }
    })
}

#[test]
fn hardware_isas_report_consistently() {
    crate::observations::collect("vvec/hardware_isas_report_consistently", || {
        // The vector-off run must actually exercise the unavailable path.
        for (isa, var) in [
            (VectorIsa::Sve, "VESPER_REQUIRE_SVE"),
            (VectorIsa::Rvv, "VESPER_REQUIRE_RVV"),
        ] {
            if std::env::var(var).as_deref() == Ok("0") {
                crate::observations::sample("disabled", &isa.is_available());
            }
        }
        crate::observations::sample("scalar", &VectorIsa::Scalar.is_available());
        crate::observations::sample("scalar width", &VectorIsa::Scalar.hardware_vector_bytes());
        for isa in [VectorIsa::Sve, VectorIsa::Rvv] {
            let bytes = isa.hardware_vector_bytes();
            crate::observations::pair("detection", &bytes.is_some(), &isa.is_available());
            if let Some(b) = bytes {
                crate::observations::sample("hardware width", &(b >= 16 && b % 16 == 0));
            }
        }
        if !cfg!(target_arch = "aarch64") {
            crate::observations::sample("sve absent", &VectorIsa::Sve.is_available());
        }
        if !cfg!(target_arch = "riscv64") {
            crate::observations::sample("rvv absent", &VectorIsa::Rvv.is_available());
        }
    })
}

// The hardware CI task links the target object emitted from source.ves.
// This exercises the source compiler's slice ABI, loop and mutable stores
// together with the predicated instructions, including disabled CPUs.
#[cfg(vesper_scalable_source)]
fn source_strip(bytes: &mut [u8]) {
    use vesper_simd::vvec::runtime;
    unsafe extern "C" {
        #[cfg_attr(target_arch = "aarch64", link_name = "mark_sve")]
        #[cfg_attr(target_arch = "riscv64", link_name = "mark_rvv")]
        fn mark(data: *const usize, n: usize, needle: u64, replacement: u64) -> u64;
    }
    const NEEDLE: u8 = 0;
    const REPLACEMENT: u8 = 231;
    let mut expected = bytes.to_vec();
    let result = if runtime::lanes() == 0 {
        u64::MAX
    } else {
        let mut count = 0;
        let mut checksum = 0;
        for x in &mut expected {
            checksum ^= *x;
            if *x == NEEDLE {
                *x = REPLACEMENT;
                count += 1;
            }
        }
        (count << u8::BITS) | u64::from(checksum)
    };
    let header = [bytes.len(), 0, bytes.as_mut_ptr() as usize];
    let slice = [header.as_ptr() as usize, 0, bytes.len()];
    // SAFETY: both descriptors and the exclusive buffer live for the call.
    let value = unsafe {
        mark(
            slice.as_ptr(),
            bytes.len(),
            NEEDLE.into(),
            REPLACEMENT.into(),
        )
    };
    crate::observations::pair("source_strip.value", &value, &result);
    crate::observations::pair("source_strip.bytes", &bytes, &expected);
}

#[cfg(vesper_scalable_source)]
#[test]
fn source_kernel_matches_scalar() {
    crate::observations::collect("vvec/source_kernel_matches_scalar", || {
        use vesper_simd::vvec::runtime;
        for group in [Lmul::M1, Lmul::M2, Lmul::M4, Lmul::M8] {
            runtime::with_lmul(group, || {
                let n = runtime::lanes();
                if required("VESPER_REQUIRE_RVV") {
                    let bytes = VectorIsa::Rvv.hardware_vector_bytes().unwrap() * group.registers();
                    crate::observations::pair(
                        "rvv width",
                        &n,
                        &(if bytes <= MAX_LANES { bytes } else { 0 }),
                    );
                }
                if required("VESPER_REQUIRE_SVE") {
                    crate::observations::pair(
                        "sve width",
                        &Some(n),
                        &VectorIsa::Sve.hardware_vector_bytes(),
                    );
                }
                for size in [0, 1, n.saturating_sub(1), n, n + 1, 2 * n + 1, 65_539] {
                    let mut data: Vec<u8> = (0..size).map(|i| (i % 7) as u8).collect();
                    source_strip(&mut data);
                }
            });
        }
    })
}

/// Inactive lanes must not be read: a strip whose tail lies on a
/// `PROT_NONE` page loads and stores without faulting.
#[cfg(unix)]
#[test]
fn masked_access_skips_a_guard_page() {
    crate::observations::collect("vvec/masked_access_skips_a_guard_page", || {
        fn run<P: IsaProfile>(p: P) {
            // SAFETY: plain anonymous mappings, unmapped before returning.
            unsafe {
                let page = libc::sysconf(libc::_SC_PAGESIZE) as usize;
                let base = libc::mmap(
                    std::ptr::null_mut(),
                    2 * page,
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                    -1,
                    0,
                );
                crate::observations::pair("run.mapping", &base, &libc::MAP_FAILED);
                // No pointer arithmetic is valid after a failed mapping.
                if base == libc::MAP_FAILED {
                    return;
                }
                crate::observations::sample(
                    "run.protection",
                    &libc::mprotect(base.cast::<u8>().add(page).cast(), page, libc::PROT_NONE),
                );
                let data = std::slice::from_raw_parts_mut(base.cast::<u8>(), page);
                for (i, b) in data.iter_mut().enumerate() {
                    *b = i as u8;
                }
                for k in 1..=p.lanes().min(64) {
                    // The last `k` bytes of the page; lanes past them are on the
                    // guard page and must stay inactive.
                    let offset = page - k;
                    let mask = p.active_mask(offset, page);
                    let v = VVec::load_masked(data, offset, &mask, 0xee).unwrap();
                    for i in 0..p.lanes() {
                        let want = if i < k { (offset + i) as u8 } else { 0xee };
                        crate::observations::pair("run.guarded lane", &v.as_slice()[i], &want);
                    }
                    v.bit_xor(&VVec::splat(p, 0xff))
                        .store_masked(data, offset, &mask)
                        .unwrap();
                    v.store_masked(data, offset, &mask).unwrap();
                    #[cfg(vesper_scalable_source)]
                    if P::ISA != VectorIsa::Scalar {
                        vesper_simd::vvec::runtime::with_lmul(p.lmul(), || {
                            source_strip(&mut data[offset..]);
                        });
                        v.store_masked(data, offset, &mask).unwrap();
                    }
                    let r = kernels::scan(&p, &data[offset..], (offset as u8).wrapping_add(1));
                    crate::observations::pair(
                        "run.scan",
                        &r,
                        &reference(&data[offset..], (offset as u8).wrapping_add(1)),
                    );
                }
                crate::observations::sample("run.unmap", &libc::munmap(base, 2 * page));
            }
        }
        run(Scalar::new(64).unwrap());
        if let Ok(p) = Sve::detect() {
            run(p);
        }
        for lmul in [Lmul::M1, Lmul::M2, Lmul::M4, Lmul::M8] {
            if let Ok(p) = Rvv::detect_with_lmul(lmul) {
                run(p);
            }
        }
    })
}
