//! Provide native paths and independent object-file observations.
//! The Vesper consumer launches both compilers, controls refusals,
//! checks the ABI and compares all outputs.
mod support;
use std::path::{Path, PathBuf};
use vesper_port_harness::stage2::backend::Backend;

#[path = "../stage2_executable/compilers.rs"]
mod compilers;
#[path = "../stage2_executable/foreign_object.rs"]
mod foreign_object;

use compilers::qualified_compilers;

fn pilot() -> PathBuf {
    let here = std::fs::canonicalize(env!("CARGO_MANIFEST_DIR")).expect("crate directory");
    here.parent().expect("crates/").join("vesper-port-pilot")
}

/// The compiler: [`vesper_port_harness::COMPILER_ENV`], else the
/// workspace's debug build when it exists.
fn compiler() -> PathBuf {
    if Backend::from_environment().unwrap() == Backend::Sh7 {
        return qualified_compilers().0.clone();
    }
    let path = support::runner::compiler();
    if path.is_file() || path.components().count() > 1 {
        return path;
    }
    let mut executable = path;
    if !std::env::consts::EXE_EXTENSION.is_empty() && executable.extension().is_none() {
        executable.set_extension(std::env::consts::EXE_EXTENSION);
    }
    std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
        .map(|bin| bin.join(&executable))
        .find(|candidate| candidate.is_file())
        .unwrap_or_else(|| {
            panic!(
                "set {} or install vesper",
                vesper_port_harness::COMPILER_ENV
            )
        })
}

// Windows canonicalization adds a verbatim path prefix. Anvil accepts
// absolute drive-letter paths and supplies portable scratch leaf names.
fn absolute(path: &Path) -> String {
    let path = std::path::absolute(path).unwrap();
    let path = path.to_str().unwrap();
    path.strip_prefix(r"\\?\").unwrap_or(path).to_owned()
}

fn invoke(name: &str, target: &str) -> tempfile::TempDir {
    let work = tempfile::tempdir().unwrap();
    let mut command = support::command();
    command
        .env("VESPER_HARNESS_CANDIDATE", absolute(&compiler()))
        .env("VESPER_HARNESS_OUTPUT", absolute(work.path()))
        .env(
            "VESPER_HARNESS_SOURCE",
            absolute(&pilot().join("vesper/pilot.ves")),
        )
        .env("VESPER_HARNESS_TARGET", target)
        .env_remove("VESPER_HARNESS_REFERENCE");
    if Backend::from_environment().unwrap() == Backend::Sh7 {
        command.env(
            "VESPER_HARNESS_REFERENCE",
            absolute(&qualified_compilers().1),
        );
    }
    support::runner::check(command, name, &[]);
    work
}

#[test]
fn pilot_binding_is_current() {
    let work = invoke("pilot_binding_is_current", "");
    let generated = std::fs::read_to_string(work.path().join("binding.rs")).unwrap();
    let checked = vesper_port_harness::check_binding(&pilot().join("port/binding.rs"), &generated);
    support::verdict("checked_binding", &serde_json::to_vec(&checked).unwrap());
}

#[test]
fn objects_build_for_every_hosted_target() {
    for target in foreign_object::HOSTED_TARGETS {
        let work = invoke("objects_build_for_every_hosted_target", target);
        let candidate = std::fs::read(work.path().join("candidate.o")).unwrap();
        let reference = std::fs::read(work.path().join("reference.o")).unwrap();
        let boundary = foreign_object::compare(target, &candidate, &reference);
        let functions = foreign_object::inspect(&candidate, target)
            .unwrap()
            .functions;
        let record = serde_json::json!({
            "target": target,
            "boundary": boundary,
            "functions": functions,
        });
        support::verdict("inspected_object", &serde_json::to_vec(&record).unwrap());
    }
}

macro_rules! export_cases {
    ($($case:ident),* $(,)?) => {
        $(#[test]
        fn $case() {
            invoke(stringify!($case),"");
        })*
    }
}

export_cases! {
    pilot_interface_lists_every_pub_fn,
    heap_grants_keep_the_source_check_and_erase_only_static_permissions,
    inline_imports_require_all_source_names_to_resolve,
    unexportable_functions_are_refused_with_the_reason,
    every_refusal_is_reported_together,
    library_names_prefix_symbols,
    binding_declares_types_without_a_types_path,
    visibility_is_read_from_tokens,
    fip_exports_distinguish_plain_results_from_caller_slots,
}
