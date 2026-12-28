//! `lean/IgnisTriBackendEquiv.lean` (§41.10): its bit tables are compared with
//! the constants in `d3d12.ves` and the translation in `translate.ves`, and it
//! is kernel-checked when `VESPER_LEAN` is set.
use std::{path::PathBuf, process::Command};

/// The repository root: this crate lives at `crates/vesper-oracles`.
const REPO_ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

fn model() -> String {
    let path = PathBuf::from(REPO_ROOT).join("lean/IgnisTriBackendEquiv.lean");
    std::fs::read_to_string(path).expect("read IgnisTriBackendEquiv.lean")
}

#[test]
fn model_has_no_escape_hatches() {
    let text = model();
    for line in text.lines() {
        let code = line.split("--").next().unwrap_or("");
        for word in ["sorry", "admit", "axiom", "native_decide", "unsafe"] {
            assert!(
                !code
                    .split(|c: char| !c.is_alphanumeric() && c != '_')
                    .any(|w| w == word),
                "{word} in: {line}"
            );
        }
    }
    for theorem in [
        "tri_backend_barriers_preserve_hazards",
        "vulkan14_refuses_raytracing_graphs",
        "lowerEdge_preserves_edge",
        "lowerBarriers_sound",
        "tri_backend_barriers_preserve_any_dag",
        "stage_only_compute_waw_rejected",
        "read_only_access_compute_waw_rejected",
        "vk_shading_masks_cover_vertex_attribute_input",
        "vertex_shader_only_missing_attribute_input_rejected",
    ] {
        assert!(
            text.contains(&format!("theorem {theorem}")),
            "missing theorem {theorem}"
        );
    }
}

const D3D12_SOURCE: &str = "crates/vesper-ignis/vesper/src/d3d12.ves";
const VK_SOURCE: &str = "crates/vesper-ignis-vulkan/vesper/core/src/translate.ves";

fn source(relative: &str) -> String {
    std::fs::read_to_string(PathBuf::from(REPO_ROOT).join(relative))
        .unwrap_or_else(|error| panic!("read {relative}: {error}"))
}

/// The lines from the one that starts with `header` up to the next blank line
/// or closing brace.
fn block<'a>(text: &'a str, header: &str) -> impl Iterator<Item = &'a str> {
    let mut lines = text
        .lines()
        .skip_while(move |line| !line.starts_with(header));
    assert!(lines.next().is_some(), "missing `{header}`");
    lines.take_while(|line| !line.is_empty() && *line != "}")
}

fn number(text: &str) -> u64 {
    let parsed = match text.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16),
        None => text.parse(),
    };
    parsed.unwrap_or_else(|error| panic!("`{text}` is not a number: {error}"))
}

/// The value of a Vesper `const` declaration.
fn constant(text: &str, name: &str) -> u64 {
    let declaration = format!("const {name}: ");
    let line = text
        .lines()
        .find(|line| line.trim_start_matches("pub ").starts_with(&declaration))
        .unwrap_or_else(|| panic!("missing `{declaration}`"));
    let (_, value) = line.split_once('=').expect("a const has a value");
    number(value.trim().trim_end_matches(';'))
}

/// The constructors of a model `inductive`.
fn constructors<'a>(model: &'a str, name: &str) -> Vec<&'a str> {
    let header = format!("inductive {name} where");
    let found: Vec<&str> = block(model, &header)
        .filter_map(|line| line.trim().strip_prefix("| "))
        .collect();
    assert!(!found.is_empty(), "no constructors of {name}");
    found
}

/// The number a model table gives to one constructor.
fn model_value(model: &str, table: &str, constructor: &str) -> u64 {
    let header = format!("def {table} ");
    let arm = format!("| .{constructor} => ");
    let value = block(model, &header)
        .find_map(|line| line.trim().strip_prefix(&arm))
        .unwrap_or_else(|| panic!("{table} has no arm for {constructor}"));
    number(value)
}

/// `depthStencil` under `SYNC` is `SYNC_DEPTH_STENCIL`.
fn vesper_name(prefix: &str, constructor: &str) -> String {
    let mut name = format!("{prefix}_");
    for letter in constructor.chars() {
        if letter.is_ascii_uppercase() {
            name.push('_');
        }
        name.push(letter.to_ascii_uppercase());
    }
    name
}

/// The Vulkan bits the `take(inout acc, bit, mask)` call for `bit` adds in
/// one translator function, or `None` when it takes no such bit.
fn vk_mask(translate: &str, function: &str, bit: &str) -> Option<u64> {
    let header = format!("pub fn {function}(");
    let body = block_to_brace(translate, &header);
    body.split("take(").skip(1).find_map(|call| {
        let arguments = call.split(");").next()?;
        let mut arguments = arguments.split(',').map(str::trim);
        if arguments.next() != Some("inout acc") || arguments.next() != Some(bit) {
            return None;
        }
        let mask = arguments.next()?;
        Some(
            mask.split('|')
                .fold(0, |bits, name| bits | constant(translate, name.trim())),
        )
    })
}

/// A function from its header to its closing brace.
fn block_to_brace<'a>(text: &'a str, header: &str) -> &'a str {
    let start = text
        .find(header)
        .unwrap_or_else(|| panic!("missing `{header}`"));
    let body = &text[start..];
    &body[..body.find("\n}").expect("a closing brace")]
}

#[test]
fn model_d3d12_bits_match_d3d12_ves() {
    let (model, d3d12) = (model(), source(D3D12_SOURCE));
    for (inductive, table, prefix) in [
        ("SyncScope", "d3d12SyncBits", "SYNC"),
        ("AccessScope", "d3d12AccessBits", "ACCESS"),
    ] {
        for constructor in constructors(&model, inductive) {
            assert_eq!(
                model_value(&model, table, constructor),
                constant(&d3d12, &vesper_name(prefix, constructor)),
                "{table} .{constructor}"
            );
        }
    }
}

#[test]
fn model_vk_masks_match_translate_ves() {
    let (model, translate) = (model(), source(VK_SOURCE));
    for constructor in constructors(&model, "SyncScope") {
        let mask = vk_mask(&translate, "stages", &vesper_name("SYNC", constructor));
        let refused = model.contains(&format!("| .vulkan14 => s != .{constructor}\n"));
        assert_eq!(
            refused,
            mask.is_none(),
            "SyncScope.loweredBy and `stages` disagree on .{constructor}"
        );
        assert_eq!(
            model_value(&model, "vkStageMask", constructor),
            mask.unwrap_or(0),
            "vkStageMask .{constructor}"
        );
    }
    for constructor in constructors(&model, "AccessScope") {
        // `accesses` returns no access for NO_ACCESS before its table.
        let mask = if constructor == "noAccess" {
            constant(&translate, "VK_ACCESS_NONE")
        } else {
            vk_mask(&translate, "accesses", &vesper_name("ACCESS", constructor))
                .unwrap_or_else(|| panic!("`accesses` takes no bit for .{constructor}"))
        };
        assert_eq!(
            model_value(&model, "vkAccessMask", constructor),
            mask,
            "vkAccessMask .{constructor}"
        );
    }
}

#[test]
fn lean_kernel_checks_the_model() {
    let Ok(lean) = std::env::var("VESPER_LEAN") else {
        eprintln!("VESPER_LEAN unset; IgnisTriBackendEquiv.lean not kernel-checked locally");
        return;
    };
    let dir = std::env::temp_dir().join(format!("vesper-ignis-lean-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let copy = dir.join("IgnisTriBackendEquiv.lean");
    std::fs::write(&copy, model()).unwrap();
    let root = std::path::Path::new(REPO_ROOT);
    let cwd = if root.join("lean-toolchain").is_file() {
        root
    } else {
        dir.as_path()
    };
    let out = Command::new(lean)
        .arg(&copy)
        .current_dir(cwd)
        .output()
        .expect("run lean");
    std::fs::remove_dir_all(&dir).ok();
    assert!(
        out.status.success(),
        "lean failed:\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}
