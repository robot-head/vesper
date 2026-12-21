//! Load Vesper unwind records with independent ELF and DWARF readers.
use super::Result;
use gimli::{
    BaseAddresses, CfaRule, EhFrame, LittleEndian, Register, UnwindContext, UnwindSection,
};
use object::{Object, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget};

const TEXT_BASE: u64 = 0x1000;
const FRAME_BASE: u64 = 0x4000;
const ARM_LR: Register = Register(30);
const ARM_X19: Register = Register(19);
const ARM_X20: Register = Register(20);

pub fn rows(bytes: &[u8], offsets: &[&str]) -> Result<()> {
    let section = EhFrame::new(bytes, LittleEndian);
    let bases = BaseAddresses::default();
    let mut context = UnwindContext::new();
    for offset in offsets {
        let pc = TEXT_BASE
            .checked_add(offset.parse()?)
            .ok_or("PC overflow")?;
        let fde = section
            .fde_for_address(&bases, pc, EhFrame::cie_from_offset)
            .map_err(|e| e.to_string())?;
        let row = fde
            .unwind_info_for_address(&section, &bases, &mut context, pc)
            .map_err(|e| e.to_string())?;
        let CfaRule::RegisterAndOffset { register, offset } = row.cfa() else {
            return Err("unsupported CFA expression".into());
        };
        let ra = fde.cie().return_address_register();
        print!("{} {offset} {}", register.0, ra.0);
        if ra == ARM_LR {
            for reg in [ARM_LR, ARM_X19, ARM_X20] {
                print!(" {:?}", row.register(reg));
            }
        }
        println!();
    }
    Ok(())
}

pub fn relocate(bytes: &[u8]) -> Result<()> {
    let file = object::File::parse(bytes)?;
    let frame = file
        .section_by_name(".eh_frame")
        .ok_or("missing .eh_frame")?;
    let mut data = frame.data()?.to_owned();
    let mut pcs = Vec::new();
    for (field, relocation) in frame.relocations() {
        let RelocationTarget::Symbol(index) = relocation.target() else {
            return Err("expected section symbol".into());
        };
        let symbol = file.symbol_by_index(index)?;
        let target = file.section_by_index(symbol.section_index().ok_or("no section")?)?;
        let RelocationFlags::Elf { r_type } = relocation.flags() else {
            return Err("non-ELF relocation".into());
        };
        let addend = relocation.addend();
        println!(
            "{} {} {:?} {} {r_type} {addend}",
            target.name()?,
            target.size(),
            symbol.kind(),
            symbol.is_local()
        );
        if target.name()? == ".text" {
            let text = file.section_by_name(".text").ok_or("missing text")?;
            let pc = TEXT_BASE.checked_add_signed(addend).ok_or("bad PC")?;
            let delta = i32::try_from(i64::try_from(pc)? - i64::try_from(FRAME_BASE + field)?)?;
            let at = usize::try_from(field)?;
            data[at..at + size_of::<i32>()].copy_from_slice(&delta.to_le_bytes());
            pcs.push((pc, text.index() == target.index()));
        }
    }
    let section = EhFrame::new(&data, LittleEndian);
    let bases = BaseAddresses::default().set_eh_frame(FRAME_BASE);
    for (pc, local_text) in pcs {
        let fde = section
            .fde_for_address(&bases, pc, EhFrame::cie_from_offset)
            .map_err(|e| e.to_string())?;
        let mut context = UnwindContext::new();
        let row = fde
            .unwind_info_for_address(&section, &bases, &mut context, pc)
            .map_err(|e| e.to_string())?;
        let CfaRule::RegisterAndOffset { register, offset } = row.cfa() else {
            return Err("unsupported CFA expression".into());
        };
        println!(
            "{local_text} {} {} {} {offset} {}",
            fde.initial_address(),
            fde.len(),
            register.0,
            fde.cie().return_address_register().0
        );
    }
    Ok(())
}
