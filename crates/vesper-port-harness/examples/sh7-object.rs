//! Emit the target-specific link interface for the SH7 qualification task.
//! The existing object reader validates the format and relocation bounds.
//! AXL compares the two independent observations.

#[cfg(not(test))]
#[path = "../tests/stage2_executable/foreign_object.rs"]
mod foreign_object;

#[cfg(not(test))]
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let target = args.next().ok_or("expected target triple")?;
    let bytes = std::fs::read(args.next().ok_or("expected object path")?)?;
    let interface = foreign_object::inspect(&bytes, &target)?;
    let observation = serde_json::json!({
        "riscv_abi": interface.riscv_abi,
        "functions": interface.functions,
        "data": interface.data,
        "imports": interface.imports,
    });
    println!("{observation}");
    Ok(())
}
