//! Observe the Rust build-script API on real files. Capture every
//! intermediate copy before the next call replaces the scratch tree.
mod support;
use serde_json::json;
use std::path::{Path, PathBuf};
use vesper_port_harness::{inputs, package_closure, prepare_source};

fn write(path: &Path, text: &str) {
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

/// `<tmp>/ports/app` depends on `<tmp>/libs/math` (a sibling tree, so the
/// copy must keep the relative layout).
fn fixture() -> tempfile::TempDir {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    write(
        &root.join("ports/app/Loom.toml"),
        "[package]\nname = \"@t/app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\n\"@t/math\" = { version = \"^0.1\", path = \"../../libs/math\" }\n\"@t/gone\" = { version = \"^0.1\", path = \"../gone\", optional = true }\n",
    );
    write(
        &root.join("ports/app/src/lib.ves"),
        "pub fn f() -> i64 { 1 }\n",
    );
    write(
        &root.join("ports/app/src/a/b.ves"),
        "pub fn g() -> i64 { 2 }\n",
    );
    write(
        &root.join("libs/math/Loom.toml"),
        "[package]\nname = \"@t/math\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );
    write(
        &root.join("libs/math/src/lib.ves"),
        "pub fn h() -> i64 { 2 }\n",
    );
    tmp
}

fn relative(path: &Path, root: &Path) -> String {
    path.strip_prefix(root)
        .unwrap()
        .to_string_lossy()
        .replace('\\', "/")
}

fn read(path: PathBuf) -> String {
    std::fs::read_to_string(path).unwrap()
}

#[test]
fn closure_follows_path_dependencies_and_skips_missing_ones() {
    let tmp = fixture();
    let root = tmp.path();
    let canonical = root.canonicalize().unwrap();
    let app = root.join("ports/app");
    let file = app.join("src/lib.ves");
    let paths = |paths: Vec<PathBuf>, base: &Path| {
        paths.iter().map(|p| relative(p, base)).collect::<Vec<_>>()
    };
    let values = json!({
        "closure": paths(package_closure(&app).unwrap(), &canonical),
        "inputs": paths(inputs(&app).unwrap(), &canonical),
        "file": paths(inputs(&file).unwrap(), root),
        "missing": inputs(&root.join("nowhere")),
    });
    support::verdict(
        "closure_follows_path_dependencies_and_skips_missing_ones",
        &serde_json::to_vec(&values).unwrap(),
    );
}

#[test]
fn edits_apply_to_a_copy_with_the_same_layout() {
    let tmp = fixture();
    let root = tmp.path();
    let app = root.join("ports/app");
    let scratch = root.join("scratch");
    let unchanged = prepare_source(&app, &scratch, &[]).unwrap();
    let edit =
        |from: &str, to: &str| prepare_source(&app, &scratch, &[(from.to_owned(), to.to_owned())]);
    let copy = edit("{ 1 }", "{ 3 }").unwrap();
    let mut values = json!({
        "unchanged": relative(&unchanged,root),
        "copy": relative(&copy,root),
        "entry": read(copy.join("src/lib.ves")),
        "nested": read(copy.join("src/a/b.ves")),
        "sibling": read(scratch.join("libs/math/src/lib.ves")),
        "original": read(app.join("src/lib.ves")),
    });
    let local = edit("{ 2 }", "{ 4 }").unwrap();
    values["local"] = json!(read(local.join("src/a/b.ves")));
    values["untouched"] = json!(read(scratch.join("libs/math/src/lib.ves")));
    let dep = edit("pub fn h", "pub fn k").unwrap();
    values["dependency"] = json!(read(dep.join("../../libs/math/src/lib.ves")));
    values["duplicate"] = json!(edit("pub fn", "fn"));
    values["missing"] = json!(edit("missing", "x"));
    support::verdict(
        "edits_apply_to_a_copy_with_the_same_layout",
        &serde_json::to_vec(&values).unwrap(),
    );
}

#[test]
fn a_single_file_is_edited_in_a_copy() {
    let tmp = fixture();
    let root = tmp.path();
    let file = root.join("ports/app/src/lib.ves");
    let copy = prepare_source(
        &file,
        &root.join("scratch"),
        &[("{ 1 }".to_owned(), "{ 5 }".to_owned())],
    )
    .unwrap();
    let values = json!({
        "copy": relative(&copy,root),
        "entry": read(copy),
        "original": read(file),
    });
    support::verdict(
        "a_single_file_is_edited_in_a_copy",
        &serde_json::to_vec(&values).unwrap(),
    );
}
