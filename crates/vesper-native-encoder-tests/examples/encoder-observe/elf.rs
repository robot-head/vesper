//! Independent object writer and reader for the freestanding RV64 target.
use super::Result;
use object::write::{Object as WriteObject, Relocation, Symbol, SymbolSection};
use object::{
    Architecture, BinaryFormat, Endianness, Object, ObjectSection, ObjectSymbol, RelocationFlags,
    RelocationTarget, SectionKind, SymbolFlags, SymbolKind, SymbolScope, elf,
};

const CALLER: &[u8] = b"caller";
const CALLEE: &[u8] = b"callee";
const INSTRUCTION: u64 = size_of::<u32>() as u64;
const POINTER: u64 = size_of::<u64>() as u64;
const CALL_BYTES: u64 = 2 * INSTRUCTION;
const AUIPC_RA: u32 = 0x0000_0097;
const JALR_RA_RA: u32 = 0x0000_80e7;

// Keep an address literal after the call as the freestanding backend does.
// A second absolute relocation lives in .rodata and has a signed addend.
fn payload() -> (Vec<u8>, Vec<u8>) {
    let mut code = AUIPC_RA.to_le_bytes().to_vec();
    code.extend(JALR_RA_RA.to_le_bytes());
    code.extend(0u64.to_le_bytes());
    (code, vec![0; POINTER as usize])
}

pub fn reference(call: u32) -> Vec<u8> {
    let (code, data) = payload();
    let mut obj = WriteObject::new(BinaryFormat::Elf, Architecture::Riscv64, Endianness::Little);
    let text = obj.add_section(vec![], b".text".to_vec(), SectionKind::Text);
    let rodata = obj.add_section(vec![], b".rodata".to_vec(), SectionKind::ReadOnlyData);
    obj.append_section_data(text, &code, POINTER);
    obj.append_section_data(rodata, &data, POINTER);
    let caller = obj.add_symbol(Symbol {
        name: CALLER.to_vec(),
        value: 0,
        size: code.len() as u64,
        kind: SymbolKind::Text,
        scope: SymbolScope::Dynamic,
        weak: false,
        section: SymbolSection::Section(text),
        flags: SymbolFlags::None,
    });
    let callee = obj.add_symbol(Symbol {
        name: CALLEE.to_vec(),
        value: 0,
        size: 0,
        kind: SymbolKind::Unknown,
        scope: SymbolScope::Unknown,
        weak: false,
        section: SymbolSection::Undefined,
        flags: SymbolFlags::None,
    });
    for (section, offset, symbol, r_type, addend) in [
        (text, 0, callee, call, 0),
        (
            text,
            CALL_BYTES,
            caller,
            elf::R_RISCV_64,
            INSTRUCTION as i64,
        ),
        (rodata, 0, callee, elf::R_RISCV_64, -(POINTER as i64)),
    ] {
        obj.add_relocation(
            section,
            Relocation {
                offset,
                symbol,
                addend,
                flags: RelocationFlags::Elf { r_type },
            },
        )
        .unwrap();
    }
    obj.write().unwrap()
}

pub fn inspect(data: &[u8]) -> Result<()> {
    let file = object::File::parse(data)?;
    println!(
        "{:?} {:?} {:?} {:?}",
        file.kind(),
        file.architecture(),
        file.endianness(),
        file.flags()
    );
    for name in [".text", ".rodata"] {
        let section = file.section_by_name(name).ok_or("missing section")?;
        println!(
            "{name} {:?} {} {:?}",
            section.data()?,
            section.align(),
            section.flags()
        );
        for (offset, relocation) in section.relocations() {
            let RelocationTarget::Symbol(index) = relocation.target() else {
                return Err("non-symbol relocation".into());
            };
            let symbol = file.symbol_by_index(index)?;
            println!(
                "{offset} {} {:?} {}",
                symbol.name()?,
                relocation.flags(),
                relocation.addend()
            );
        }
    }
    for name in [CALLER, CALLEE] {
        let symbol = file.symbol_by_name_bytes(name).ok_or("missing symbol")?;
        println!(
            "{} {} {:?} {} {}",
            symbol.name()?,
            symbol.is_undefined(),
            symbol.kind(),
            symbol.address(),
            symbol.size()
        );
    }
    Ok(())
}
