//! A repeated nonempty object is insufficient for SH7. The committed
//! binding is independent of the current builder, including for drop
//! helpers and the sequence runtime. Require both the JSON interface and
//! executable definitions to account for those same symbols.
use super::{Outputs, TRIPLE, foreign_object};
use serde_json::Value;
use std::path::Path;

type Error = Box<dyn std::error::Error>;

pub(super) fn verify(out: &Outputs, binding: &Path, library: &str) -> Result<(), Error> {
    let object = std::fs::read(&out.object)?;
    let metadata = serde_json::from_slice(&std::fs::read(&out.interface)?)?;
    let binding = std::fs::read_to_string(binding)?;
    let record = observe(&object, &metadata, &binding, library);
    if super::decision::matches("builder_object", record) {
        Ok(())
    } else {
        Err(format!("the object, metadata and committed binding for {library} disagree").into())
    }
}

fn observe(object: &[u8], metadata: &Value, binding: &str, library: &str) -> Value {
    match foreign_object::inspect(object, TRIPLE) {
        Ok(observed) => serde_json::json!({
            "metadata": metadata, "binding": binding, "library": library,
            "imports": observed.imports, "functions": observed.functions,
        }),
        Err(error) => serde_json::json!({"reader_error": error.to_string()}),
    }
}

#[test]
fn sh7_requires_definitions_for_the_committed_binding() {
    let binding = "    fn vesper_example_parse(\n    ) -> i64;";
    let metadata = serde_json::json!({
        "library": "example", "types": {}, "functions": [{"symbol": "vesper_example_parse"}],
    });
    let good = foreign_object::fixture("vesper_example_parse", 16, Some("free"));
    let mut cases = vec![observe(&good, &metadata, binding, "example")];
    for bad in [
        foreign_object::fixture("vesper_example_dummy", 16, Some("vesper_example_parse")),
        foreign_object::fixture("vesper_example_parse", 0, None),
        foreign_object::fixture("vesper_example_parse", 16, Some("vcl_define_function")),
        b"dummy".to_vec(),
    ] {
        cases.push(observe(&bad, &metadata, binding, "example"));
    }
    cases.push(observe(&good, &metadata, "", "example"));
    cases.push(observe(&good, &metadata, binding, "other"));
    for (field, value) in [
        (
            "types",
            serde_json::json!({"T": {"drop_symbol": "vesper_example_T_drop"}}),
        ),
        (
            "runtime",
            serde_json::json!({"seq_new": "vesper_example_seq_new"}),
        ),
        ("functions", serde_json::json!([])),
    ] {
        let mut altered = metadata.clone();
        altered[field] = value;
        cases.push(observe(&good, &altered, binding, "example"));
    }
    super::decision::accepted("builder_object_cases", Value::Array(cases));
}
