//! Compare Win64 exception metadata at the relocatable-object boundary.
use super::{
    Backend, FIXTURES, OBJECT_DECLINES, checked, fixtures, foreign_object, observation,
    qualification_inputs, stage2,
};
use object::{
    Object, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget, SectionKind,
    SymbolKind, pe,
};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

const WINDOWS: &str = "x86_64-pc-windows-msvc";
const TEXT: &str = ".text";
const PDATA: &str = ".pdata";
const XDATA: &str = ".xdata";
const RDATA: &str = ".rdata";
const REFPTR: &str = ".Lrefptr.";
const RVA: usize = size_of::<u32>();
const RUNTIME_FUNCTION: usize = 3 * RVA;
const HEADER: usize = 4;
const SLOT: usize = size_of::<u16>();
const WORD: usize = size_of::<u64>();
// UNWIND_INFO has an eight-bit prologue length. Keep one byte beyond
// the largest representable prologue to check the end boundary.
const CODE_WINDOW: usize = u8::MAX as usize + 1;
const CALL_REL32: u8 = 0xe8;
const CALL_RIP: &[u8] = &[0xff, 0x15];

type Check<T> = Result<T, Box<dyn std::error::Error>>;

// Both writers use a single .text section. The three fields are implicit
// addends, so interpreting raw .pdata as already linked would alias every
// function at zero. Resolve each image-relative relocation independently.
type Frames<'a> = BTreeMap<usize, (usize, &'a [u8])>;

fn rows<'a>(file: &object::File<'a>) -> Check<Frames<'a>> {
    let mut result = BTreeMap::new();
    let (pdata, xdata) = match (file.section_by_name(PDATA), file.section_by_name(XDATA)) {
        (None, None) => return Ok(result),
        (Some(p), Some(x)) => (p, x),
        _ => return Err("incomplete .pdata/.xdata pair".into()),
    };
    let table = pdata.data()?;
    let programs = xdata.data()?;
    if table.is_empty()
        || !table.len().is_multiple_of(RUNTIME_FUNCTION)
        || pdata.align() < RVA as u64
        || xdata.align() < RVA as u64
        || xdata.relocations().next().is_some()
    {
        return Err("invalid or empty Win64 unwind sections".into());
    }
    let mut cells = BTreeMap::new();
    for (at, reloc) in pdata.relocations() {
        let RelocationTarget::Symbol(id) = reloc.target() else {
            return Err("non-symbol unwind relocation".into());
        };
        if !matches!(
            reloc.flags(),
            RelocationFlags::Coff {
                typ: pe::IMAGE_REL_AMD64_ADDR32NB
            }
        ) || cells
            .insert(at as usize, file.symbol_by_index(id)?)
            .is_some()
        {
            return Err(format!("invalid or duplicate unwind relocation at {at}").into());
        }
    }
    let mut next_info = 0;
    let mut previous_end = 0;
    for start in (0..table.len()).step_by(RUNTIME_FUNCTION) {
        let mut resolve = |at, section: &str| -> Check<usize> {
            let symbol = cells.remove(&at).ok_or("missing unwind relocation")?;
            if symbol.section_index()
                != Some(
                    file.section_by_name(section)
                        .ok_or("missing target")?
                        .index(),
                )
            {
                return Err(format!("wrong unwind target at {at}, expected {section}").into());
            }
            let addend = u32::from_le_bytes(table[at..at + RVA].try_into()?);
            Ok(usize::try_from(symbol.address() + u64::from(addend))?)
        };
        let begin = resolve(start, TEXT)?;
        let end = resolve(start + RVA, TEXT)?;
        let info = resolve(start + RUNTIME_FUNCTION - RVA, XDATA)?;
        if begin < previous_end || begin >= end || info != next_info {
            return Err(format!("invalid unwind row {begin}..{end} at {info}").into());
        }
        let [_, _, count, _] = *programs[info..]
            .first_chunk::<HEADER>()
            .ok_or("truncated UNWIND_INFO")?;
        next_info += (HEADER + usize::from(count) * SLOT).next_multiple_of(RVA);
        let record = programs
            .get(info..next_info)
            .ok_or("truncated unwind codes")?;
        result.insert(begin, (end, record));
        previous_end = end;
    }
    if !cells.is_empty() || next_info != programs.len() {
        return Err("orphan unwind relocations or .xdata records".into());
    }
    Ok(result)
}

// A PC-relative indirect call needs a local pointer cell, otherwise the
// processor interprets a function's opening bytes as an address. Check
// both relocation edges and the implicit addend before linking.
fn check_references(file: &object::File<'_>) -> Check<usize> {
    let mut cells = BTreeMap::new();
    let mut targets = BTreeSet::new();
    for symbol in file.symbols() {
        let Some(target) = symbol.name()?.strip_prefix(REFPTR) else {
            continue;
        };
        let target = target.parse::<usize>()?;
        let data = file.section_by_name(RDATA).ok_or("missing .rdata")?;
        let at = usize::try_from(symbol.address())?;
        if !symbol.is_local()
            || symbol.section_index() != Some(data.index())
            || data.align() < WORD as u64
            || !at.is_multiple_of(WORD)
            || data.data()?.get(at..at + WORD) != Some(&[0; WORD])
            || !targets.insert(target)
        {
            return Err("invalid or duplicate COFF reference cell".into());
        }
        let mut entries = data
            .relocations()
            .filter(|(offset, _)| *offset == symbol.address());
        let (_, relocation) = entries.next().ok_or("missing COFF reference relocation")?;
        let RelocationTarget::Symbol(id) = relocation.target() else {
            return Err("non-symbol COFF reference".into());
        };
        if id.0 != target
            || file.symbol_by_index(id)?.name()?.starts_with(REFPTR)
            || entries.next().is_some()
            || !matches!(
                relocation.flags(),
                RelocationFlags::Coff {
                    typ: pe::IMAGE_REL_AMD64_ADDR64
                }
            )
        {
            return Err("invalid COFF reference relocation".into());
        }
        cells.insert(symbol.index().0, false);
    }
    let text = file.section_by_name(TEXT).ok_or("missing .text")?;
    let code = text.data()?;
    for (offset, relocation) in text.relocations() {
        let RelocationTarget::Symbol(id) = relocation.target() else {
            return Err("non-symbol code relocation".into());
        };
        let at = usize::try_from(offset)?;
        if let Some(used) = cells.get_mut(&id.0) {
            if !matches!(
                relocation.flags(),
                RelocationFlags::Coff {
                    typ: pe::IMAGE_REL_AMD64_REL32
                }
            ) {
                return Err("invalid reference cell access".into());
            }
            *used = true;
        } else if code[..at].ends_with(CALL_RIP) {
            return Err("indirect call bypassed reference cell".into());
        }
    }
    if cells.values().any(|used| !used) {
        return Err("unreferenced COFF reference cell".into());
    }
    Ok(cells.len())
}

// Win64 permits no RUNTIME_FUNCTION for a frameless leaf. SH7 always puts
// probes and SUB RSP at the very start of a framed function. A direct call
// also requires an allocated frame (including the caller's shadow space).
fn coverage(bytes: &[u8], sh7: bool) -> Check<(BTreeSet<&str>, usize)> {
    let exports = foreign_object::inspect(bytes, WINDOWS)?.functions;
    let file = object::File::parse(bytes)?;
    let text = file.section_by_name(TEXT).ok_or("missing .text")?;
    if text.kind() != SectionKind::Text {
        return Err("non-executable .text".into());
    }
    let code = text.data()?;
    let mut frames = rows(&file)?;
    let count = frames.len();
    let mut entries = BTreeMap::new();
    for symbol in file
        .symbols()
        .filter(|s| s.kind() == SymbolKind::Text && s.is_definition())
    {
        let at = usize::try_from(symbol.address())?;
        if at >= code.len()
            || symbol.section_index() != Some(text.index())
            || entries
                .insert(at, (symbol.name()?, symbol.is_global()))
                .is_some()
        {
            return Err(format!("invalid or duplicate function at {at}").into());
        }
    }
    let calls = text
        .relocations()
        .filter_map(|(at, _)| {
            let prefix = &code[..at as usize];
            (prefix.ends_with(&[CALL_REL32]) || prefix.ends_with(CALL_RIP)).then_some(at as usize)
        })
        .collect::<BTreeSet<_>>();
    let mut observed = Vec::new();
    let mut covered = BTreeSet::new();
    let mut functions = entries.into_iter().peekable();
    while let Some((start, (name, global))) = functions.next() {
        let limit = functions.peek().map_or(code.len(), |entry| entry.0);
        let (end, record) = if let Some((end, record)) = frames.remove(&start) {
            if end > limit || code[end..limit].iter().any(|&byte| byte != 0) {
                return Err(format!("{name}: unwind range does not cover the function").into());
            }
            (end, record)
        } else {
            (limit, &[][..])
        };
        let body = &code[start..end];
        observed.push(serde_json::json!({
            "name":name,
            "code": &body[..body.len().min(CODE_WINDOW)],
            "record":record,
            "calls":calls.range(start..limit).next().is_some(),
        }));
        if global {
            covered.insert(name);
        }
    }
    if !frames.is_empty() || covered != exports {
        return Err("unmatched .pdata rows or uncovered exports".into());
    }
    observation::verdict(
        "windows_frames",
        &serde_json::to_vec(&serde_json::json!({
            "sh7":sh7,"frames":observed,
        }))
        .unwrap(),
    );
    Ok((covered, count))
}

fn compare(
    builder: &Path,
    wasmtime: &Path,
    compiler: &Path,
    name: &str,
    scratch: &Path,
) -> Check<(usize, usize)> {
    let package = fixtures().join(name);
    let dir = scratch.join(name);
    std::fs::create_dir_all(&dir)?;
    let object = dir.join("stage2.obj");
    let reference = dir.join("rust.obj");
    checked(
        Command::new(compiler)
            .args(["emit", "--emit", "object", "--target", WINDOWS])
            .arg(&package)
            .arg("-o")
            .arg(&reference),
    )?;
    let theirs = std::fs::read(&reference)?;
    let (reference, _) = coverage(&theirs, false).map_err(|e| format!("Rust: {e}"))?;
    let built = stage2::build_executable(&stage2::ExeRequest {
        builder,
        wasmtime,
        package: &package,
        target: WINDOWS,
        object: &object,
        scratch: &dir.join("scratch"),
    })?;
    if built.object != 0 {
        let why = OBJECT_DECLINES
            .get(built.object as usize)
            .copied()
            .unwrap_or("unknown reason");
        return Err(format!("declined ({why}): {}", built.error.trim_end()).into());
    }
    let ours = std::fs::read(&object)?;
    let (candidate, frames) = coverage(&ours, true).map_err(|e| format!("SH7: {e}"))?;
    if candidate != reference {
        return Err(format!("unwindable exports differ: {candidate:?} vs {reference:?}").into());
    }
    Ok((frames, check_references(&object::File::parse(&*ours)?)?))
}

#[test]
fn windows_unwind_controls() {
    observation::verdict("windows_unwind_controls", &[]);
}

#[test]
fn sh7_windows_unwind_matches_rust() {
    if Backend::from_environment().unwrap() != Backend::Sh7 {
        return;
    }
    let (builder, compiler) = qualification_inputs().expect("SH7 Windows inputs");
    let wasmtime = stage2::builder_host().unwrap();
    let scratch = tempfile::tempdir().unwrap();
    let mut failures = Vec::new();
    let mut compared = 0;
    let mut frames = 0;
    let mut references = 0;
    for &(name, _) in FIXTURES {
        match compare(&builder, &wasmtime, &compiler, name, scratch.path()) {
            Ok((rows, cells)) => {
                eprintln!("{name}: matched ({rows} SH7 unwind records, {cells} reference cells)");
                compared += 1;
                frames += rows;
                references += cells;
            }
            Err(e) => failures.push(format!("{name}: {e}")),
        }
    }
    for failure in &failures {
        eprintln!("{failure}");
    }
    observation::verdict(
        "windows_summary",
        &serde_json::to_vec(&serde_json::json!({
            "compared":compared,"total":FIXTURES.len(),"failures":failures.len(),
            "records":frames,"references":references,
        }))
        .unwrap(),
    );
    println!("flip-gate differential differences=0 cases={compared}");
}
