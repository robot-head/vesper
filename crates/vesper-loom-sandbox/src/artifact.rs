//! Classification of WebAssembly binaries before compilation.
//!
//! The sandbox executes only `wasm32-wasip2` components. A preview1
//! (`wasm32-wasip1`) core module is a different artifact with a different
//! import surface (`wasi_snapshot_preview1`), so it is rejected with a
//! precise classification rather than an opaque compile error. Adapting
//! preview1 modules (`wasi_snapshot_preview1.reactor.wasm`) is out of scope.

use serde::{Deserialize, Serialize};
#[cfg(any(test, not(vesper_port)))]
use wasmparser::{Encoding, Parser, Payload};

/// Import namespace of WASI preview1 (`wasm32-wasip1`) core modules.
#[cfg(any(test, not(vesper_port)))]
const WASI_PREVIEW1_MODULE: &str = "wasi_snapshot_preview1";
/// Import namespace of the pre-preview1 WASI snapshot.
#[cfg(any(test, not(vesper_port)))]
const WASI_UNSTABLE_MODULE: &str = "wasi_unstable";

#[cfg(vesper_port)]
const ARTIFACT_COMPONENT_CODE: u8 = 0;
#[cfg(vesper_port)]
const ARTIFACT_PREVIEW1_CODE: u8 = 1;
#[cfg(vesper_port)]
const ARTIFACT_CORE_CODE: u8 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ArtifactKind {
    /// A component-model binary (the only kind this host runs).
    Component,
    /// A core module importing `wasi_snapshot_preview1` (or the older
    /// `wasi_unstable`), i.e. a `wasm32-wasip1` build.
    Preview1Module,
    /// A core module with no WASI preview1 imports.
    CoreModule,
    /// Not a parseable WebAssembly binary header.
    NotWasm,
}

/// Classifies `bytes` by header and, for core modules, by import namespaces.
#[cfg(vesper_port)]
pub fn classify(bytes: &[u8]) -> ArtifactKind {
    match crate::binding::artifact_classify(bytes) {
        ARTIFACT_COMPONENT_CODE => ArtifactKind::Component,
        ARTIFACT_PREVIEW1_CODE => ArtifactKind::Preview1Module,
        ARTIFACT_CORE_CODE => ArtifactKind::CoreModule,
        _ => ArtifactKind::NotWasm,
    }
}

/// Classifies `bytes` by header and, for core modules, by import namespaces.
#[cfg(not(vesper_port))]
pub fn classify(bytes: &[u8]) -> ArtifactKind {
    classify_rust(bytes)
}

#[cfg(any(test, not(vesper_port)))]
fn classify_rust(bytes: &[u8]) -> ArtifactKind {
    let mut encoding = None;
    for payload in Parser::new(0).parse_all(bytes) {
        let Ok(payload) = payload else {
            return encoding.map_or(ArtifactKind::NotWasm, |e| match e {
                Encoding::Component => ArtifactKind::Component,
                Encoding::Module => ArtifactKind::CoreModule,
            });
        };
        match payload {
            Payload::Version { encoding: e, .. } => {
                if encoding.is_some() {
                    // Nested module/component inside a component.
                    continue;
                }
                encoding = Some(e);
                if e == Encoding::Component {
                    return ArtifactKind::Component;
                }
            }
            Payload::ImportSection(reader) => {
                for import in reader.into_imports() {
                    let Ok(import) = import else { break };
                    if import.module == WASI_PREVIEW1_MODULE
                        || import.module == WASI_UNSTABLE_MODULE
                    {
                        return ArtifactKind::Preview1Module;
                    }
                }
            }
            Payload::End(_) => break,
            _ => {}
        }
    }
    match encoding {
        Some(Encoding::Module) => ArtifactKind::CoreModule,
        Some(Encoding::Component) => ArtifactKind::Component,
        None => ArtifactKind::NotWasm,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_and_garbage_are_not_wasm() {
        assert_eq!(classify(b""), ArtifactKind::NotWasm);
        assert_eq!(classify(b"\x7fELF\x02\x01\x01"), ArtifactKind::NotWasm);
    }

    #[test]
    fn bare_core_module_header() {
        assert_eq!(classify(b"\0asm\x01\0\0\0"), ArtifactKind::CoreModule);
    }

    #[test]
    fn bare_component_header() {
        assert_eq!(classify(b"\0asm\x0d\0\x01\0"), ArtifactKind::Component);
    }

    #[test]
    fn vesper_artifact_classify_matches_wasmparser_reference() {
        let preview1 = b"\0asm\x01\0\0\0\x01\x04\x01\x60\0\0\x02\x1f\x01\x16wasi_snapshot_preview1\x05sched\x00\x00";
        let unstable = b"\0asm\x01\0\0\0\x01\x04\x01\x60\0\0\x02\x16\x01\x0dwasi_unstable\x05sched\x00\x00";
        let custom_import = b"\0asm\x01\0\0\0\x01\x04\x01\x60\0\0\x02\x0b\x01\x03env\x04ping\x00\x00";
        let truncated_core = b"\0asm\x01\0\0\0\x02\x7f";
        let cases: &[&[u8]] = &[
            b"",
            b"\0asm",
            b"\x7fELF\x02\x01\x01",
            b"\0asm\x01\0\0\0",
            b"\0asm\x0d\0\x01\0",
            preview1,
            unstable,
            custom_import,
            truncated_core,
        ];
        for sample in cases {
            assert_eq!(classify(sample), classify_rust(sample));
        }
    }
}
