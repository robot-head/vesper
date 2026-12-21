//! Native API observers communicate JSON through a seekable file so a
//! large reply or diagnostic cannot block a writer holding a pipe.
use std::io::{Seek as _, Write as _};
use std::process::Stdio;

pub fn assess(name: &str, data: serde_json::Value) -> String {
    request(super::support::command(), name, data)
}

pub fn request(mut command: std::process::Command, name: &str, data: serde_json::Value) -> String {
    let mut input = tempfile::tempfile().expect("create observer input");
    serde_json::to_writer(&mut input, &data).expect("write observer JSON");
    input.flush().unwrap();
    input.rewind().unwrap();
    let output = command
        .env("VESPER_TEST_CASE", name)
        .stdin(Stdio::from(input))
        .output()
        .expect("start Vesper observer");
    assert!(
        output.status.success(),
        "Vesper rejected {name}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("observer result")
}

pub fn accepted(name: &str, data: serde_json::Value) {
    match assess(name, data).as_str() {
        "" => {}
        other => panic!("unexpected verdict output for {name}: {other}"),
    }
}

pub fn matches(name: &str, data: serde_json::Value) -> bool {
    comparison(name, assess(name, data))
}

pub fn comparison(name: &str, output: String) -> bool {
    match output.as_str() {
        "match" => true,
        "different" => false,
        other => panic!("unexpected comparison output for {name}: {other}"),
    }
}
