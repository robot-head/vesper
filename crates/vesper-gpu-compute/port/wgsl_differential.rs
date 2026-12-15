//! Compare in-memory compilation against the installed naga oracle.
#[path = "../tests/support/wgsl.rs"]
mod oracle;

use std::{hint::black_box, time::Instant};

const KERNELS: &[(&str, &str)] = &[
    ("attention", include_str!("../src/shaders/attention.wgsl")),
    ("kv_write", include_str!("../src/shaders/kv_write.wgsl")),
    ("matmul", include_str!("../src/shaders/matmul.wgsl")),
    ("rms_norm", include_str!("../src/shaders/rms_norm.wgsl")),
    ("rope", include_str!("../src/shaders/rope.wgsl")),
    ("swiglu", include_str!("../src/shaders/swiglu.wgsl")),
    ("add", include_str!("../tests/support/add.wgsl")),
    ("nested", include_str!("../tests/support/nested.wgsl")),
    ("m", include_str!("../tests/support/clamp.wgsl")),
    (
        "keys_main",
        concat!(
            include_str!("../src/shaders/broadphase.wgsl"),
            include_str!("../src/shaders/bp_keys.wgsl")
        ),
    ),
    (
        "scan_main",
        concat!(
            include_str!("../src/shaders/broadphase.wgsl"),
            include_str!("../src/shaders/bp_scan.wgsl")
        ),
    ),
    (
        "sort_main",
        concat!(
            include_str!("../src/shaders/broadphase.wgsl"),
            include_str!("../src/shaders/bp_sort.wgsl")
        ),
    ),
    (
        "sweep_main",
        concat!(
            include_str!("../src/shaders/broadphase.wgsl"),
            include_str!("../src/shaders/bp_sweep.wgsl")
        ),
    ),
];

#[test]
fn compiled_interface_matches_naga() {
    const SPIRV_MAGIC: u32 = 0x0723_0203;
    let before = wgsl::live_allocations();
    for &(entry, source) in KERNELS {
        let expected = oracle::compile_wgsl(source, entry).unwrap();
        let module = wgsl::wgsl_compile(source.as_bytes());
        let view = module.as_ref();
        assert!(
            view.binary()
                .as_slice()
                .starts_with(&SPIRV_MAGIC.to_le_bytes()),
            "{entry} at {}",
            view.error_offset()
        );
        let layout = view.layout();
        let text = std::str::from_utf8(layout.as_slice()).unwrap();
        let [x, y, z] = expected.workgroup_size;
        assert_eq!(
            text.lines().next().unwrap(),
            format!("compute {entry} {x} {y} {z}")
        );
        let bindings = text
            .lines()
            .filter(|line| line.starts_with(|c: char| c.is_ascii_digit()))
            .count();
        assert_eq!(
            bindings, expected.storage_bindings as usize,
            "{entry}: {text}"
        );
        let immediate = text
            .lines()
            .find_map(|line| line.strip_prefix("immediate "))
            .map_or(0, |n| n.parse::<u32>().unwrap());
        assert_eq!(immediate, expected.immediate_bytes, "{entry}: {text}");
    }
    for source in [
        "",
        "fn (",
        "@compute @workgroup_size(0) fn main() {}",
        "@compute @workgroup_size(1) fn main() { let i = missing; }",
    ] {
        assert!(oracle::compile_wgsl(source, "main").is_err());
        let module = wgsl::wgsl_compile(source.as_bytes());
        assert!(module.as_ref().binary().as_slice().is_empty());
        assert!(module.as_ref().layout().as_slice().is_empty());
        assert!(module.as_ref().error_offset() <= source.len() as u64);
    }
    assert_eq!(wgsl::live_allocations(), before);
}

#[test]
#[ignore = "manual optimized ABBA"]
fn compile_abba() {
    const EPOCHS: usize = 11;
    const REPEATS: usize = 64;
    let measure = |candidate: bool| {
        let start = Instant::now();
        for _ in 0..REPEATS {
            for &(entry, source) in KERNELS {
                if candidate {
                    let module = wgsl::wgsl_compile(black_box(source.as_bytes()));
                    assert!(!black_box(module.as_ref().binary().as_slice()).is_empty());
                } else {
                    black_box(oracle::compile_wgsl(black_box(source), entry).unwrap());
                }
            }
        }
        start.elapsed().as_nanos()
    };
    measure(false);
    measure(true);
    let mut ratios = [0.0; EPOCHS];
    for ratio in &mut ratios {
        let a = measure(false);
        let b = measure(true);
        let b2 = measure(true);
        let a2 = measure(false);
        *ratio = (b + b2) as f64 / (a + a2) as f64;
    }
    ratios.sort_by(f64::total_cmp);
    println!(
        "Vesper/naga median {:.3} across {EPOCHS} ABBA epochs, {REPEATS} repeats of {} kernels. Ratios {ratios:?}",
        ratios[EPOCHS / 2],
        KERNELS.len()
    );
}
