use vesper_stage2_serial::{RUN_EXPORT, WasiHost, run, run_with_limit};
use wasm_encoder::{
    CodeSection, Component, ComponentSectionId, EntityType, ExportKind, ExportSection, Function,
    FunctionSection, ImportSection, Instruction, MemorySection, MemoryType, Module, RawSection,
    TypeSection, ValType,
};

const VCL: &str = "vesper:cranelift/vcl@0.1.0";
const VCL_DATA_NEW: &str = "vcl-data-new";
const PAGES: u64 = 3;
const HEAP: u32 = 1;

fn host() -> WasiHost {
    WasiHost::new(vec![], vec![], None, vec![])
}

// The large-heap Stage 2 ABI has a 32-bit import window beside a memory64
// heap. Exercise a real WASI import and return a value computed by the guest.
fn program(vcl: bool, shared: bool) -> Vec<u8> {
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([], [ValType::I32]);
    types.ty().function([], [ValType::I64]);
    let mut imports = ImportSection::new();
    imports.import(
        "wasi:cli/stdout@0.2.0",
        "get-stdout",
        EntityType::Function(0),
    );
    if vcl {
        imports.import(VCL, VCL_DATA_NEW, EntityType::Function(1));
    }
    let mut functions = FunctionSection::new();
    functions.function(0);
    let mut memories = MemorySection::new();
    for memory64 in [false, true] {
        memories.memory(MemoryType {
            minimum: PAGES,
            maximum: Some(PAGES),
            memory64,
            shared: shared && memory64,
            page_size_log2: None,
        });
    }
    let mut exports = ExportSection::new();
    exports.export(RUN_EXPORT, ExportKind::Func, imports.len());
    let mut body = Function::new([]);
    body.instruction(&Instruction::Call(0));
    body.instruction(&Instruction::I32Eqz);
    body.instruction(&Instruction::MemorySize(HEAP));
    body.instruction(&Instruction::I32WrapI64);
    body.instruction(&Instruction::I32Add);
    body.instruction(&Instruction::End);
    let mut code = CodeSection::new();
    code.function(&body);
    module.section(&types).section(&imports).section(&functions);
    module.section(&memories).section(&exports).section(&code);
    module.finish()
}

#[test]
fn runs_serial_wasi_with_a_memory64_heap() {
    assert_eq!(run(&program(false, false), host()).unwrap(), PAGES as i32);
}

#[test]
fn rejects_a_general_component_even_when_its_first_module_is_runnable() {
    let module = program(false, false);
    assert_eq!(run(&module, host()).unwrap(), PAGES as i32);
    let mut component = Component::new();
    for data in [&module, &Module::new().finish()] {
        component.section(&RawSection {
            id: ComponentSectionId::CoreModule.into(),
            data,
        });
    }
    let error = run(&component.finish(), host()).unwrap_err();
    assert!(error.contains("unsupported composition"), "{error}");
}

#[test]
fn enforces_the_bootstrap_linear_memory_limit() {
    const PAGE_BYTES: usize = 65536;
    let bytes = program(false, false);
    let minimum = PAGES as usize * PAGE_BYTES;
    assert!(run_with_limit(&bytes, host(), Some(minimum - 1)).is_err());
    assert_eq!(
        run_with_limit(&bytes, host(), Some(minimum)).unwrap(),
        PAGES as i32
    );
}

#[test]
fn rejects_even_an_unused_vcl_import() {
    let error = run(&program(true, false), host()).unwrap_err();
    assert!(
        error.contains(VCL) && error.contains(VCL_DATA_NEW),
        "{error}"
    );
}

#[test]
fn rejects_shared_memory_without_invoking_a_threaded_engine() {
    let error = run(&program(false, true), host()).unwrap_err();
    assert!(
        error.contains("shared") || error.contains("threads"),
        "{error}"
    );
}
