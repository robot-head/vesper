pub mod observations;

use vesper_ignis_shader::{Compiler, Target, Targets, WireField, WireRecord};

const SAMPLE: &str = include_str!("../shaders/sample.slang");
const ENTRIES: &[&str] = &["integrate", "reverse"];

#[test]
fn one_module_three_targets_checked_layout_and_cache_recovery() {
    let Some(path) = std::env::var_os("VESPER_IGNIS_SLANG_WASM") else {
        eprintln!("set VESPER_IGNIS_SLANG_WASM for the Slang SDK integration test");
        return;
    };
    crate::observations::collect(
        "compile/one_module_three_targets_checked_layout_and_cache_recovery",
        || {
            let store = tempfile::tempdir().unwrap();
            let compiler = Compiler::open(path, store.path()).unwrap();
            let build = || {
                compiler
                    .compile(SAMPLE, ENTRIES, Targets::Portable)
                    .unwrap()
            };
            let first = build();
            crate::observations::ordering("compilation fuel", &first.fuel_consumed.unwrap(), &0);
            crate::observations::sample("artifact count", &first.artifacts.len());
            for target in [Target::Spirv, Target::Hlsl, Target::Metal] {
                let artifact = first.artifacts.iter().find(|a| a.target == target).unwrap();
                for entry in ENTRIES {
                    crate::observations::sample(
                        "empty entry",
                        &artifact.code(entry).unwrap().is_empty(),
                    );
                }
            }
            crate::observations::pair(
                "entry point images",
                &first.spirv(ENTRIES[0]).unwrap(),
                &first.spirv(ENTRIES[1]).unwrap(),
            );
            let mut fields = [
                WireField {
                    name: "position",
                    offset: 0,
                    bytes: 16,
                    scalar: "float32",
                    lanes: 4,
                },
                WireField {
                    name: "velocity",
                    offset: 16,
                    bytes: 16,
                    scalar: "float32",
                    lanes: 4,
                },
            ];
            let verify = |fields: &[WireField]| {
                first.verify(&WireRecord {
                    parameter: "particles",
                    size: 32,
                    fields,
                })
            };
            crate::observations::sample("valid wire record", &verify(&fields).err());
            fields[1].offset = 12;
            crate::observations::sample("misaligned offset", &verify(&fields).err());
            let wrong = WireRecord {
                parameter: "particles",
                size: 32,
                fields: &fields,
            };
            crate::observations::sample(
                "checked layout failure",
                &compiler
                    .compile_checked(SAMPLE, ENTRIES, Targets::Portable, &[wrong])
                    .err(),
            );
            fields[1].offset = 16;
            fields[1].scalar = "int32";
            crate::observations::sample("signed scalar", &verify(&fields).err());
            let second = build();
            crate::observations::pair("cache identity", &first.key, &second.key);
            crate::observations::sample("cache hit fuel", &second.fuel_consumed);
            let file = std::fs::read_dir(store.path())
                .unwrap()
                .next()
                .unwrap()
                .unwrap()
                .path();
            std::fs::write(file, b"truncated").unwrap();
            let rebuilt = build();
            crate::observations::sample("recompiled", &rebuilt.fuel_consumed.is_some());
            crate::observations::pair(
                "recovered image",
                &rebuilt.spirv(ENTRIES[0]).unwrap(),
                &first.spirv(ENTRIES[0]).unwrap(),
            );
            crate::observations::pair(
                "Vulkan cache key",
                &compiler
                    .compile(SAMPLE, ENTRIES, Targets::Vulkan)
                    .unwrap()
                    .key,
                &first.key,
            );
            crate::observations::sample(
                "bad shader",
                &compiler
                    .compile("bad shader!", ENTRIES, Targets::Portable)
                    .err(),
            );
            crate::observations::sample(
                "unknown entry",
                &compiler
                    .compile(SAMPLE, &["missing"], Targets::Vulkan)
                    .err(),
            );
            crate::observations::sample(
                "duplicate entry",
                &compiler.compile(SAMPLE, &["a", "a"], Targets::Vulkan).err(),
            );
            let ray = compiler
                .compile(
                    include_str!("../shaders/reorder.slang"),
                    &["shadeByMaterial"],
                    Targets::Vulkan,
                )
                .unwrap();
            let words = ray.spirv("shadeByMaterial").unwrap();
            let bytes: Vec<_> = words.into_iter().flat_map(u32::to_le_bytes).collect();
            crate::observations::bytes("reorder extension", &bytes, &[]);
            crate::observations::bytes("tracing extension", &bytes, &[]);
        },
    )
}
