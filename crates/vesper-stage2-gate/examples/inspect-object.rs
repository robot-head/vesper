//! Tab-separated facts from the independently maintained object reader.
//! The Vesper consumer owns target selection, expectations and verdicts.
use object::{Object, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget};
use std::error::Error;
use std::io::{self, Write};

fn field(text: &str) -> io::Result<&str> {
    if text.contains(['\t', '\r', '\n']) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "invalid object name",
        ));
    }
    Ok(text)
}

fn flags(value: RelocationFlags) -> String {
    match value {
        RelocationFlags::Elf { r_type } => format!("elf:{r_type}"),
        RelocationFlags::Coff { typ } => format!("coff:{typ}"),
        RelocationFlags::MachO {
            r_type,
            r_pcrel,
            r_length,
        } => {
            format!("macho:{r_type}:{r_pcrel}:{r_length}")
        }
        other => format!("{other:?}"),
    }
}

fn main() -> Result<(), Box<dyn Error>> {
    let path = std::env::args_os().nth(1).ok_or("expected object file")?;
    let bytes = std::fs::read(path)?;
    let file = object::File::parse(bytes.as_slice())?;
    let mut output = io::BufWriter::new(io::stdout().lock());
    writeln!(
        output,
        "object\t{:?}\t{:?}\t{:?}",
        file.format(),
        file.architecture(),
        file.kind()
    )?;
    for symbol in file.symbols() {
        let section = match symbol.section_index() {
            Some(index) => field(file.section_by_index(index)?.name()?)?,
            None => "",
        };
        writeln!(
            output,
            "symbol\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            field(symbol.name()?)?,
            symbol.is_global(),
            symbol.is_definition(),
            symbol.is_undefined(),
            symbol.is_local(),
            section,
            symbol.address(),
            symbol.index().0,
        )?;
    }
    for section in file.sections() {
        let name = field(section.name()?)?;
        writeln!(
            output,
            "section\t{name}\t{:?}\t{}\t{}\t{}",
            section.kind(),
            section.align(),
            section.size(),
            section.address(),
        )?;
        if section.kind() == object::SectionKind::ReadOnlyData {
            write!(output, "bytes\t{name}\t")?;
            for byte in section.data()? {
                write!(output, "{byte:02x}")?;
            }
            writeln!(output)?;
        }
        for (offset, reloc) in section.relocations() {
            let tag = flags(reloc.flags());
            if let RelocationTarget::Symbol(index) = reloc.target() {
                let target = file.symbol_by_index(index)?;
                writeln!(
                    output,
                    "reloc\t{name}\t{tag}\t{}\t{}\t{offset}",
                    field(target.name()?)?,
                    index.0,
                )?;
            } else {
                writeln!(output, "reloc\t{name}\t{tag}\t\t\t{offset}")?;
            }
        }
    }
    output.flush()?;
    Ok(())
}
