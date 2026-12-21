//! The committed SPIR-V (`src/shaders/spirv/*.spv`) is naga's compilation of
//! the committed WGSL, and the Vesper interface reader agrees with naga on
//! every kernel's bindings and immediates. Runs everywhere: no device
//! needed. `VESPER_SPIRV_BLESS=1` rewrites the `.spv` files from the WGSL.
pub mod verdict;
use verdict::observe;
#[path = "../support/wgsl.rs"]
mod wgsl;

use vesper_gpu_compute::shader;
use vesper_gpu_compute::{broadphase, tensor};

/// Every bundled kernel: entry point, WGSL source and committed SPIR-V.
fn kernels(facts: &mut verdict::Trace) -> Vec<(&'static str, &'static str, &'static [u8])> {
    let sources = tensor::SOURCES.iter().chain(&broadphase::SOURCES);
    let spirv = tensor::SPIRV.iter().chain(&broadphase::SPIRV);
    sources
        .zip(spirv)
        .map(|((entry, source), (name, words))| {
            facts.bytes(entry.as_bytes());
            facts.bytes(name.as_bytes());
            (*entry, *source, *words)
        })
        .collect()
}

observe!(committed_spirv_is_the_compiled_wgsl, facts, {
    let bless = std::env::var("VESPER_SPIRV_BLESS").is_ok_and(|v| v == "1");
    facts.flag(cfg!(feature = "vesper-wgsl"));
    for (entry, source, selected) in kernels(&mut facts) {
        let path = format!(
            "{}/src/shaders/spirv/{entry}.spv",
            env!("CARGO_MANIFEST_DIR")
        );
        #[cfg(feature = "vesper-wgsl")]
        let reference = std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
        #[cfg(feature = "vesper-wgsl")]
        let committed = {
            let candidate = format!(
                "{}/src/shaders/spirv/vesper/{entry}.spv",
                env!("CARGO_MANIFEST_DIR")
            );
            facts.bytes(selected);
            facts.bytes(&std::fs::read(candidate).unwrap());
            reference.as_slice()
        };
        #[cfg(not(feature = "vesper-wgsl"))]
        let committed = selected;
        let compiled = wgsl::compile_wgsl(source, entry).unwrap_or_else(|e| panic!("{entry}: {e}"));
        facts.count(compiled.spirv[0]);
        let bytes = wgsl::bytes(&compiled.spirv);
        if bless && bytes != committed {
            std::fs::write(&path, &bytes).unwrap_or_else(|e| panic!("{path}: {e}"));
        }
        facts.bytes(&bytes);
        if bless {
            facts.bytes(&std::fs::read(&path).unwrap());
        } else {
            facts.bytes(committed);
        }
    }
});

observe!(
    the_vesper_reader_agrees_with_naga_on_every_interface,
    facts,
    {
        for (entry, source, committed) in kernels(&mut facts) {
            let compiled = wgsl::compile_wgsl(source, entry).unwrap();
            let actual = shader::interface(committed, entry).unwrap();
            facts.count(actual.storage_bindings);
            facts.count(actual.immediate_bytes);
            facts.count(compiled.storage_bindings);
            facts.count(compiled.immediate_bytes);
            facts.count(compiled.workgroup_size[0]);
        }
    }
);

// No `ArrayStride` may decorate an array type that a Workgroup pointer
// reaches (VUID-StandaloneSpirv-None-10684, reported by recent validation
// layers); storage-buffer arrays keep theirs.
observe!(workgroup_arrays_carry_no_explicit_layout, facts, {
    for (entry, _, committed) in kernels(&mut facts) {
        facts.bytes(entry.as_bytes());
        facts.bytes(committed);
    }
});

const ADD: &str = include_str!("../support/add.wgsl");

observe!(the_reader_refuses_what_the_runtime_does_not_bind, facts, {
    let add = wgsl::spirv(ADD, "add");
    facts.push(shader::interface(&add, "add"));
    facts.push((shader::interface(&add, "missing")).err());
    // Not SPIR-V: empty, not whole words, a wrong magic, a truncated
    // instruction, an id above the bound.
    facts.push((shader::interface(&[], "add")).err());
    facts.push((shader::interface(&add[..add.len() - 1], "add")).err());
    let mut magic = add.clone();
    magic[0] ^= 1;
    facts.push((shader::interface(&magic, "add")).err());
    let mut truncated = add[..24].to_vec();
    truncated[22] = 0xff;
    facts.push((shader::interface(&truncated, "add")).err());
    let mut small_bound = add.clone();
    small_bound[12..16].copy_from_slice(&1u32.to_le_bytes());
    facts.push((shader::interface(&small_bound, "add")).err());
    let uniform = "@group(0) @binding(0) var<uniform> u: vec4<f32>;
        @group(0) @binding(1) var<storage, read_write> b: array<f32>;
        @compute @workgroup_size(1) fn m() { b[0] = u.x; }";
    let gap = "@group(0) @binding(1) var<storage, read_write> b: array<u32>;
        @compute @workgroup_size(1) fn m() { b[0] = 1u; }";
    let group1 = "@group(1) @binding(0) var<storage, read_write> b: array<u32>;
        @compute @workgroup_size(1) fn m() { b[0] = 1u; }";
    for source in [uniform, gap, group1] {
        facts.push((shader::interface(&wgsl::spirv_unchecked(source, "m"), "m")).err());
    }
    // An array of storage buffers at one binding is a descriptor array,
    // which the runtime (one descriptor per binding) cannot bind.
    let array = "enable wgpu_binding_array;
        struct B { v: array<u32> }
        @group(0) @binding(0) var<storage, read_write> bs: binding_array<B, 2>;
        @compute @workgroup_size(1) fn m() { bs[0].v[0] = 1u; }";
    let caps = naga::valid::Capabilities::BUFFER_BINDING_ARRAY
        | naga::valid::Capabilities::STORAGE_BUFFER_BINDING_ARRAY;
    facts.push((shader::interface(&naga_spirv(array, caps, Some("m")), "m")).err());
    // A fragment entry point is not a compute entry point.
    let fragment = "@fragment fn f() -> @location(0) vec4<f32> { return vec4<f32>(0.0); }";
    let words = naga_spirv(fragment, naga::valid::Capabilities::empty(), None);
    facts.push((shader::interface(&words, "f")).err());
});

/// naga's SPIR-V for `source` with `caps`, for modules the test compiler
/// refuses (no compute entry point, descriptor arrays).
fn naga_spirv(source: &str, caps: naga::valid::Capabilities, compute: Option<&str>) -> Vec<u8> {
    let module = naga::front::wgsl::parse_str(source).unwrap();
    let info = naga::valid::Validator::new(naga::valid::ValidationFlags::all(), caps)
        .validate(&module)
        .unwrap();
    let pipeline = compute.map(|entry| naga::back::spv::PipelineOptions {
        shader_stage: naga::ShaderStage::Compute,
        entry_point: entry.to_owned(),
    });
    let options = naga::back::spv::Options {
        lang_version: (1, 3),
        ..naga::back::spv::Options::default()
    };
    let words = naga::back::spv::write_vec(&module, &info, &options, pipeline.as_ref()).unwrap();
    wgsl::bytes(&words)
}

observe!(the_test_compiler_refuses_bad_wgsl, facts, {
    facts.push((wgsl::compile_wgsl("fn (", "x")).err());
    let ill_typed = "@group(0) @binding(0) var<storage, read_write> b: array<u32>;
        @compute @workgroup_size(1) fn m() { b[0] = 1.5; }";
    facts.push((wgsl::compile_wgsl(ill_typed, "m")).err());
});
