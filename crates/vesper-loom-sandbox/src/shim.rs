//! The one-request protocol of `vesper-loom-step serve`, which lets a host
//! without a Rust sandbox run components: `@vesper/forge-runner` writes one
//! request to the shim's standard input and reads one response from its
//! standard output. The Vesper side is
//! `packages/vesper-forge-runner/src/shim.ves`.
//!
//! All integers are little-endian. A string is a `u32` length and then its
//! bytes.
//!
//! ```text
//! request   "VLSQ" | u32 version | u8 operation | body
//! response  "VLSR" | u32 version | u8 status    | body
//! ```

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::time::Duration;

use crate::quote_host;
use crate::quote_transport as q;
use crate::transport::{
    DefId, Delimiter, Diagnostic, Direction, Invocation, Outcome, PROTOCOL_VERSION, PackedTable,
    Severity, Span, StepKind, Token, TokenKind, TransportLimits, TransportViolation, WIT_PACKAGE,
    WIT_SOURCE,
};
use crate::{
    Determinism, OutputFile, ResourceLimits, SandboxError, SandboxHost, StepComponent, StepConfig,
};

const REQUEST_MAGIC: &[u8; 4] = b"VLSQ";
const RESPONSE_MAGIC: &[u8; 4] = b"VLSR";
const VERSION: u32 = 1;

/// Operations.
const OP_IDENTITY: u8 = 1;
const OP_RUN: u8 = 2;
const OP_QUOTE: u8 = 3;

/// Response statuses.
const STATUS_IDENTITY: u8 = 0;
/// The guest ran to completion: a success or its own error result.
const STATUS_REPORT: u8 = 1;
/// The sandbox refused or stopped the run.
const STATUS_SANDBOX: u8 = 2;
/// The quotation transport refused the result.
const STATUS_QUOTE: u8 = 3;

/// Report results.
const RESULT_OK: u8 = 0;
const RESULT_GUEST_ERROR: u8 = 1;

/// Sandbox error codes, in the order of `SandboxError`'s variants.
const ERR_CONFIG: u8 = 0;
const ERR_NOT_A_COMPONENT: u8 = 1;
const ERR_COMPILE: u8 = 2;
const ERR_LINK: u8 = 3;
const ERR_PROTOCOL_MISMATCH: u8 = 4;
const ERR_FUEL: u8 = 5;
const ERR_MEMORY: u8 = 6;
const ERR_TABLE: u8 = 7;
const ERR_WALL_CLOCK: u8 = 8;
const ERR_TRAP: u8 = 9;
const ERR_TRANSPORT: u8 = 10;
const ERR_OUTPUT: u8 = 11;
const ERR_HOST: u8 = 12;

const DIRECTION_INPUT: u8 = 0;
const DIRECTION_OUTPUT: u8 = 1;

/// Packed tables of a transport violation.
const TABLE_TOKEN_TEXT: u64 = 0;
const TABLE_TOKEN_SCOPES: u64 = 1;
const TABLE_DIAGNOSTIC_TEXT: u64 = 2;

/// Transport violations, in the order of `TransportViolation`'s variants.
const VIOLATION_TOO_MANY_TOKENS: u8 = 0;
const VIOLATION_TOO_MUCH_TEXT: u8 = 1;
const VIOLATION_TOO_MANY_SCOPES: u8 = 2;
const VIOLATION_TOO_MANY_DIAGNOSTICS: u8 = 3;
const VIOLATION_TOO_MANY_SCOPES_TOTAL: u8 = 4;
const VIOLATION_UNBALANCED_DELIMITERS: u8 = 5;
const VIOLATION_SLICE_OUT_OF_BOUNDS: u8 = 6;
const VIOLATION_INVALID_UTF8: u8 = 7;
const VIOLATION_TOKENS_IN_FAILURE: u8 = 8;

/// Quotation transport errors, in the order of `q::Error`'s variants.
const QUOTE_INVALID_LIMITS: u8 = 0;
const QUOTE_BUDGET: u8 = 1;
const QUOTE_PROTOCOL: u8 = 2;
const QUOTE_ENTRY: u8 = 3;
const QUOTE_SLOT: u8 = 4;
const QUOTE_SLICE: u8 = 5;
const QUOTE_UTF8: u8 = 6;
const QUOTE_TOKEN: u8 = 7;
const QUOTE_DELIMITERS: u8 = 8;
const QUOTE_ITEMS_IN_FAILURE: u8 = 9;
const QUOTE_ALLOCATION: u8 = 10;
/// The resource of a quotation error that is not an exceeded budget.
const NO_RESOURCE: u8 = 0;

/// Step kinds.
const STEP_BUILD: u8 = 0;
const STEP_PROC: u8 = 1;
const STEP_DERIVE: u8 = 2;

/// Macro kinds and slot categories of a quotation.
const MACRO_PROC: u8 = 0;
const MACRO_DERIVE: u8 = 1;
const CATEGORY_EXPR: u8 = 0;

/// Token kind and delimiter tags, those of the raw records.
const KIND_IDENT: u8 = 0;
const KIND_PUNCT: u8 = 1;
const KIND_INT: u8 = 2;
const KIND_STRING: u8 = 3;
const KIND_OPEN: u8 = 4;
const KIND_CLOSE: u8 = 5;
const DELIM_PAREN: u8 = 0;
const DELIM_BRACKET: u8 = 1;
const DELIM_BRACE: u8 = 2;

/// Severity tags.
const SEVERITY_ERROR: u8 = 0;
const SEVERITY_WARNING: u8 = 1;
const SEVERITY_NOTE: u8 = 2;

/// Presence flags.
const ABSENT: u8 = 0;
const PRESENT: u8 = 1;

/// Item tags of a quotation outcome.
const ITEM_GENERATED: u8 = 0;
const ITEM_SLOT: u8 = 1;

/// Values of the request's limits: fuel, memory, table elements, instances,
/// memories, tables, stdio, output bytes, output entries, wall clock
/// nanoseconds, then the five transport limits.
const LIMIT_WORDS: usize = 15;
/// Values of a quotation's limits.
const QUOTE_LIMIT_WORDS: usize = 15;
/// Values of a determinism setting.
const DETERMINISM_WORDS: usize = 3;

const NANOS_PER_SECOND: u64 = 1_000_000_000;

#[cfg(target_os = "linux")]
const PROC_SELF_EXE: &str = "/proc/self/exe";
#[cfg(target_os = "linux")]
const PROC_SELF_MAPS: &str = "/proc/self/maps";
#[cfg(target_os = "linux")]
const MAPS_PERMS_FIELD: usize = 1;
#[cfg(target_os = "linux")]
const MAPS_FIELDS_BEFORE_PATH: usize = 3;
#[cfg(target_os = "linux")]
const EXECUTE_PERMISSION: char = 'x';
#[cfg(target_os = "linux")]
const DELETED_SUFFIX: &str = " (deleted)";
/// Marks a build value that could not be determined.
const UNKNOWN: &str = "unknown";

/// Answers one request. An error means the request itself is malformed or
/// cannot be served at all; a failed run is a response.
pub fn serve(request: &[u8]) -> Result<Vec<u8>, String> {
    let mut r = Reader {
        bytes: request,
        at: 0,
    };
    if r.take(REQUEST_MAGIC.len())? != REQUEST_MAGIC || r.u32()? != VERSION {
        return Err("not a shim request of this version".into());
    }
    let op = r.u8()?;
    let mut w = Writer(Vec::new());
    w.bytes(RESPONSE_MAGIC);
    w.u32(VERSION);
    match op {
        OP_IDENTITY => identity(&mut w),
        OP_RUN => run(&mut r, &mut w)?,
        OP_QUOTE => quote(&mut r, &mut w)?,
        other => return Err(format!("unknown operation {other}")),
    }
    if r.at != request.len() {
        return Err("trailing bytes after the request".into());
    }
    Ok(w.0)
}

fn identity(w: &mut Writer) {
    w.u8(STATUS_IDENTITY);
    w.string(&executable_path());
    match mapped_objects() {
        Some(paths) => {
            w.u8(PRESENT);
            w.count(paths.len());
            for path in &paths {
                w.string(path);
            }
        }
        None => w.u8(ABSENT),
    }
    w.u8(u8::from(cfg!(target_os = "linux")));
    w.string(env!("VESPER_SHIM_RUSTC"));
    w.string(env!("VESPER_SHIM_TARGET"));
    w.string(&cpu_features());
    w.string(WIT_PACKAGE);
    w.string(WIT_SOURCE);
    w.u32(PROTOCOL_VERSION);
    w.string(q::WIT_PACKAGE);
    w.string(q::WIT_SOURCE);
    w.u32(q::PROTOCOL_VERSION);
}

#[cfg(target_os = "linux")]
fn executable_path() -> String {
    // Reading through the link names the file this process runs.
    match std::fs::read_link(PROC_SELF_EXE) {
        Ok(path) => path.to_string_lossy().into_owned(),
        Err(_) => UNKNOWN.into(),
    }
}

#[cfg(not(target_os = "linux"))]
fn executable_path() -> String {
    match std::env::current_exe() {
        Ok(path) => path.to_string_lossy().into_owned(),
        Err(_) => UNKNOWN.into(),
    }
}

/// The files mapped executable into this process, in order, or `None` when
/// one of them cannot be named.
#[cfg(target_os = "linux")]
fn mapped_objects() -> Option<BTreeSet<String>> {
    let maps = std::fs::read_to_string(PROC_SELF_MAPS).ok()?;
    let mut paths = BTreeSet::new();
    for line in maps.lines() {
        let mut fields = line.split_whitespace();
        let perms = fields.nth(MAPS_PERMS_FIELD)?;
        let path: Vec<&str> = fields.skip(MAPS_FIELDS_BEFORE_PATH).collect();
        if !perms.contains(EXECUTE_PERMISSION) || path.is_empty() {
            continue;
        }
        let path = path.join(" ");
        if !path.starts_with('/') {
            continue;
        }
        if path.ends_with(DELETED_SUFFIX) {
            return None;
        }
        paths.insert(path);
    }
    (!paths.is_empty()).then_some(paths)
}

#[cfg(not(target_os = "linux"))]
fn mapped_objects() -> Option<BTreeSet<String>> {
    None
}

fn cpu_features() -> String {
    #[allow(unused_mut)]
    let mut found: Vec<&str> = Vec::new();
    #[cfg(target_arch = "x86_64")]
    {
        macro_rules! probe {
            ($($f:tt),*) => {$(
                if std::arch::is_x86_feature_detected!($f) { found.push($f); }
            )*};
        }
        probe!(
            "sse3",
            "ssse3",
            "sse4.1",
            "sse4.2",
            "popcnt",
            "avx",
            "avx2",
            "bmi1",
            "bmi2",
            "lzcnt",
            "fma",
            "avx512f",
            "avx512vl",
            "avx512dq",
            "avx512bitalg",
            "avx512vbmi"
        );
    }
    #[cfg(target_arch = "aarch64")]
    {
        macro_rules! probe {
            ($($f:tt),*) => {$(
                if std::arch::is_aarch64_feature_detected!($f) { found.push($f); }
            )*};
        }
        probe!("neon", "lse", "fp16", "paca", "bti");
    }
    format!("{}:{}", std::env::consts::ARCH, found.join(","))
}

/// The component and configuration every run request starts with.
struct Run {
    host: SandboxHost,
    component: Result<StepComponent, SandboxError>,
    config: StepConfig,
}

fn start(r: &mut Reader) -> Result<Run, String> {
    let bytes = r.string_bytes()?;
    let out = r.string()?;
    let mut config = StepConfig::new(PathBuf::from(out));
    let inputs = r.u32()?;
    for _ in 0..inputs {
        let guest = r.string()?;
        let host = r.string()?;
        config = config.input(PathBuf::from(host), guest);
    }
    let mut l = [0u64; LIMIT_WORDS];
    for word in &mut l {
        *word = r.u64()?;
    }
    let [
        fuel,
        max_memory_bytes,
        max_table_elements,
        max_instances,
        max_memories,
        max_tables,
        max_stdio_bytes,
        max_output_bytes,
        max_output_entries,
        wall_clock_ns,
        max_tokens,
        max_text_bytes,
        max_scopes_per_token,
        max_total_scopes,
        max_diagnostics,
    ] = l;
    config.limits = ResourceLimits {
        fuel,
        max_memory_bytes: size(max_memory_bytes)?,
        max_table_elements: size(max_table_elements)?,
        max_instances: size(max_instances)?,
        max_memories: size(max_memories)?,
        max_tables: size(max_tables)?,
        max_stdio_bytes: size(max_stdio_bytes)?,
        max_output_bytes,
        max_output_entries: size(max_output_entries)?,
        wall_clock_backstop: Duration::new(
            wall_clock_ns / NANOS_PER_SECOND,
            (wall_clock_ns % NANOS_PER_SECOND) as u32,
        ),
        transport: TransportLimits {
            max_tokens: size(max_tokens)?,
            max_text_bytes: size(max_text_bytes)?,
            max_scopes_per_token: size(max_scopes_per_token)?,
            max_total_scopes: size(max_total_scopes)?,
            max_diagnostics: size(max_diagnostics)?,
        },
    };
    let mut d = [0u64; DETERMINISM_WORDS];
    for word in &mut d {
        *word = r.u64()?;
    }
    let [wall_clock_ns, monotonic_ns, random_seed] = d;
    config.determinism = Determinism {
        wall_clock_ns,
        monotonic_ns,
        random_seed,
    };
    let host = SandboxHost::new().map_err(|e| format!("{e:?}"))?;
    let component = host.compile(&bytes);
    Ok(Run {
        host,
        component,
        config,
    })
}

fn size(value: u64) -> Result<usize, String> {
    usize::try_from(value).map_err(|_| "a limit does not fit this host".into())
}

fn run(r: &mut Reader, w: &mut Writer) -> Result<(), String> {
    let start = start(r)?;
    let invocation = read_invocation(r)?;
    let report = start
        .component
        .and_then(|c| start.host.run(&c, &start.config, &invocation));
    match report {
        Ok(report) => {
            w.u8(STATUS_REPORT);
            w.u64(report.fuel_consumed);
            w.u64(report.peak_memory_bytes as u64);
            match &report.result {
                Ok(outcome) => {
                    w.u8(RESULT_OK);
                    write_outcome(w, outcome);
                }
                Err(diagnostics) => {
                    w.u8(RESULT_GUEST_ERROR);
                    write_diagnostics(w, diagnostics);
                }
            }
            write_streams(w, &report.stdout, &report.stderr, &report.outputs);
        }
        Err(error) => write_sandbox_error(w, &error),
    }
    Ok(())
}

fn quote(r: &mut Reader, w: &mut Writer) -> Result<(), String> {
    let start = start(r)?;
    let invocation = read_quote_invocation(r)?;
    let limits = read_quote_limits(r)?;
    let report = start
        .component
        .map_err(quote_host::Error::from)
        .and_then(|c| {
            start
                .host
                .run_quotation(&c, &start.config, &invocation, limits)
        });
    match report {
        Ok(report) => {
            w.u8(STATUS_REPORT);
            w.u64(report.fuel_consumed);
            w.u64(report.peak_memory_bytes as u64);
            match &report.result {
                Ok(outcome) => {
                    w.u8(RESULT_OK);
                    write_quote_outcome(w, outcome);
                }
                Err(diagnostics) => {
                    w.u8(RESULT_GUEST_ERROR);
                    write_diagnostics(w, diagnostics);
                }
            }
            write_streams(w, &report.stdout, &report.stderr, &report.outputs);
        }
        Err(quote_host::Error::Sandbox(error)) => write_sandbox_error(w, &error),
        Err(quote_host::Error::Transport(error)) => write_quote_error(w, error),
    }
    Ok(())
}

fn read_kind(kind: u8, delimiter: u8) -> Result<TokenKind, String> {
    let delim = || match delimiter {
        DELIM_PAREN => Ok(Delimiter::Paren),
        DELIM_BRACKET => Ok(Delimiter::Bracket),
        DELIM_BRACE => Ok(Delimiter::Brace),
        _ => Err("unknown delimiter".to_owned()),
    };
    Ok(match kind {
        KIND_IDENT => TokenKind::Ident,
        KIND_PUNCT => TokenKind::Punct,
        KIND_INT => TokenKind::IntLiteral,
        KIND_STRING => TokenKind::StringLiteral,
        KIND_OPEN => TokenKind::Open(delim()?),
        KIND_CLOSE => TokenKind::Close(delim()?),
        _ => return Err("unknown token kind".into()),
    })
}

fn read_span(r: &mut Reader) -> Result<Span, String> {
    Ok(Span {
        file: r.u32()?,
        start: r.u32()?,
        end: r.u32()?,
    })
}

fn read_invocation(r: &mut Reader) -> Result<Invocation, String> {
    let step = match r.u8()? {
        STEP_BUILD => StepKind::BuildScript,
        STEP_PROC => StepKind::ProcMacro,
        STEP_DERIVE => StepKind::DeriveMacro,
        _ => return Err("unknown step kind".into()),
    };
    let entry = r.string()?;
    let args = read_strings(r)?;
    let count = r.u32()?;
    let mut tokens = Vec::new();
    for _ in 0..count {
        let kind = r.u8()?;
        let delimiter = r.u8()?;
        let kind = read_kind(kind, delimiter)?;
        let span = read_span(r)?;
        let text = r.string()?;
        let scopes = r.u32()?;
        let mut marks = Vec::new();
        for _ in 0..scopes {
            marks.push(r.u32()?);
        }
        let pre_resolved = match r.u8()? {
            ABSENT => None,
            _ => Some(DefId {
                package: r.u32()?,
                item: r.u32()?,
            }),
        };
        tokens.push(Token {
            kind,
            text,
            span,
            scopes: marks,
            pre_resolved,
        });
    }
    Ok(Invocation::new(step, entry)
        .with_args(args)
        .with_tokens(tokens))
}

fn read_strings(r: &mut Reader) -> Result<Vec<String>, String> {
    let count = r.u32()?;
    let mut strings = Vec::new();
    for _ in 0..count {
        strings.push(r.string()?);
    }
    Ok(strings)
}

fn read_quote_invocation(r: &mut Reader) -> Result<q::Invocation, String> {
    let protocol_version = r.u32()?;
    let kind = match r.u8()? {
        MACRO_PROC => q::MacroKind::ProcMacro,
        MACRO_DERIVE => q::MacroKind::DeriveMacro,
        _ => return Err("unknown macro kind".into()),
    };
    let entry = r.string()?;
    let args = read_strings(r)?;
    let count = r.u32()?;
    let mut slots = Vec::new();
    for _ in 0..count {
        let category = match r.u8()? {
            CATEGORY_EXPR => q::Category::Expr,
            _ => return Err("unknown slot category".into()),
        };
        let tokens_len = r.u32()?;
        let mut tokens = Vec::new();
        for _ in 0..tokens_len {
            let kind = r.u8()?;
            let delimiter = r.u8()?;
            let kind = read_kind(kind, delimiter)?;
            let reported_span = match r.u8()? {
                ABSENT => None,
                _ => Some(read_span(r)?),
            };
            tokens.push(q::InputToken {
                kind,
                text: r.string()?,
                reported_span,
            });
        }
        slots.push(q::InputSlot { category, tokens });
    }
    Ok(q::Invocation {
        protocol_version,
        kind,
        entry,
        args,
        slots,
    })
}

fn read_quote_limits(r: &mut Reader) -> Result<q::Limits, String> {
    let mut words = [0usize; QUOTE_LIMIT_WORDS];
    for word in &mut words {
        *word = size(r.u64()?)?;
    }
    let [
        max_slots,
        max_input_tokens,
        max_input_text_bytes,
        max_output_items,
        max_slot_occurrences,
        max_copied_output_text_bytes,
        max_diagnostics,
        max_diagnostic_text_bytes,
        max_expanded_tokens,
        max_expanded_text_bytes,
        max_expanded_scopes,
        max_depth,
        max_record_bytes,
        max_invocation_bytes,
        max_work,
    ] = words;
    Ok(q::Limits {
        max_slots,
        max_input_tokens,
        max_input_text_bytes,
        max_output_items,
        max_slot_occurrences,
        max_copied_output_text_bytes,
        max_diagnostics,
        max_diagnostic_text_bytes,
        max_expanded_tokens,
        max_expanded_text_bytes,
        max_expanded_scopes,
        max_depth,
        max_record_bytes,
        max_invocation_bytes,
        max_work,
    })
}

fn write_kind(w: &mut Writer, kind: TokenKind) {
    let delim = |d| match d {
        Delimiter::Paren => DELIM_PAREN,
        Delimiter::Bracket => DELIM_BRACKET,
        Delimiter::Brace => DELIM_BRACE,
    };
    let (k, d) = match kind {
        TokenKind::Ident => (KIND_IDENT, DELIM_PAREN),
        TokenKind::Punct => (KIND_PUNCT, DELIM_PAREN),
        TokenKind::IntLiteral => (KIND_INT, DELIM_PAREN),
        TokenKind::StringLiteral => (KIND_STRING, DELIM_PAREN),
        TokenKind::Open(x) => (KIND_OPEN, delim(x)),
        TokenKind::Close(x) => (KIND_CLOSE, delim(x)),
    };
    w.u8(k);
    w.u8(d);
}

fn write_span(w: &mut Writer, span: Option<Span>) {
    match span {
        Some(s) => {
            w.u8(PRESENT);
            w.u32(s.file);
            w.u32(s.start);
            w.u32(s.end);
        }
        None => w.u8(ABSENT),
    }
}

fn write_claim(w: &mut Writer, claim: Option<DefId>) {
    match claim {
        Some(d) => {
            w.u8(PRESENT);
            w.u32(d.package);
            w.u32(d.item);
        }
        None => w.u8(ABSENT),
    }
}

fn write_diagnostics(w: &mut Writer, diagnostics: &[Diagnostic]) {
    w.count(diagnostics.len());
    for d in diagnostics {
        w.u8(match d.severity {
            Severity::Error => SEVERITY_ERROR,
            Severity::Warning => SEVERITY_WARNING,
            Severity::Note => SEVERITY_NOTE,
        });
        write_span(w, d.span);
        w.string(&d.message);
    }
}

fn write_outcome(w: &mut Writer, outcome: &Outcome) {
    w.count(outcome.tokens.len());
    for t in &outcome.tokens {
        write_kind(w, t.kind);
        w.u32(t.span.file);
        w.u32(t.span.start);
        w.u32(t.span.end);
        w.string(&t.text);
        w.count(t.scopes.len());
        for s in &t.scopes {
            w.u32(*s);
        }
        write_claim(w, t.pre_resolved);
    }
    write_diagnostics(w, &outcome.diagnostics);
}

fn write_quote_outcome(w: &mut Writer, outcome: &q::Outcome) {
    w.count(outcome.items.len());
    for item in &outcome.items {
        match item {
            q::Item::InputSlot(n) => {
                w.u8(ITEM_SLOT);
                w.u32(*n);
            }
            q::Item::Generated(t) => {
                w.u8(ITEM_GENERATED);
                write_kind(w, t.kind);
                write_span(w, t.reported_span);
                write_claim(w, t.claimed_def);
                w.string(&t.text);
            }
        }
    }
    write_diagnostics(w, &outcome.diagnostics);
}

fn write_streams(w: &mut Writer, stdout: &[u8], stderr: &[u8], outputs: &[OutputFile]) {
    w.blob(stdout);
    w.blob(stderr);
    w.count(outputs.len());
    for file in outputs {
        w.string(&file.path);
    }
}

fn table_code(table: PackedTable) -> u64 {
    match table {
        PackedTable::TokenText => TABLE_TOKEN_TEXT,
        PackedTable::TokenScopes => TABLE_TOKEN_SCOPES,
        PackedTable::DiagnosticText => TABLE_DIAGNOSTIC_TEXT,
    }
}

/// The variant of a transport violation and up to three of its values, in
/// declaration order.
fn violation_words(violation: &TransportViolation) -> (u8, [u64; 3]) {
    use TransportViolation as V;
    let n = |v: usize| v as u64;
    match *violation {
        V::TooManyTokens { count, limit } => (VIOLATION_TOO_MANY_TOKENS, [n(count), n(limit), 0]),
        V::TooMuchText { bytes, limit } => (VIOLATION_TOO_MUCH_TEXT, [n(bytes), n(limit), 0]),
        V::TooManyScopes {
            token,
            count,
            limit,
        } => (VIOLATION_TOO_MANY_SCOPES, [n(token), n(count), n(limit)]),
        V::TooManyDiagnostics { count, limit } => {
            (VIOLATION_TOO_MANY_DIAGNOSTICS, [n(count), n(limit), 0])
        }
        V::TooManyScopesTotal { count, limit } => {
            (VIOLATION_TOO_MANY_SCOPES_TOTAL, [n(count), n(limit), 0])
        }
        V::UnbalancedDelimiters { token } => (VIOLATION_UNBALANCED_DELIMITERS, [n(token), 0, 0]),
        V::SliceOutOfBounds { table, index } => (
            VIOLATION_SLICE_OUT_OF_BOUNDS,
            [table_code(table), n(index), 0],
        ),
        V::InvalidUtf8 { table, index } => {
            (VIOLATION_INVALID_UTF8, [table_code(table), n(index), 0])
        }
        V::TokensInFailure { count } => (VIOLATION_TOKENS_IN_FAILURE, [n(count), 0, 0]),
    }
}

/// The error's code, its values and its text. A transport violation adds
/// its direction, variant and values after them.
fn write_sandbox_error(w: &mut Writer, error: &SandboxError) {
    use SandboxError as E;
    let (code, value) = match error {
        E::Config(_) => (ERR_CONFIG, 0),
        E::NotAComponent { .. } => (ERR_NOT_A_COMPONENT, 0),
        E::Compile { .. } => (ERR_COMPILE, 0),
        E::Link { .. } => (ERR_LINK, 0),
        E::ProtocolMismatch { guest, .. } => (ERR_PROTOCOL_MISMATCH, u64::from(*guest)),
        E::FuelExhausted { limit } => (ERR_FUEL, *limit),
        E::MemoryLimitExceeded { limit, .. } => (ERR_MEMORY, *limit as u64),
        E::TableLimitExceeded { limit, .. } => (ERR_TABLE, *limit as u64),
        E::WallClockTimeout { limit } => (ERR_WALL_CLOCK, limit.as_nanos() as u64),
        E::Trap { .. } => (ERR_TRAP, 0),
        E::Transport { .. } => (ERR_TRANSPORT, 0),
        E::Output(_) => (ERR_OUTPUT, 0),
        E::Host { .. } => (ERR_HOST, 0),
    };
    w.u8(STATUS_SANDBOX);
    w.u8(code);
    w.u64(value);
    w.string(&format!("{error:?}"));
    if let E::Transport {
        direction,
        violation,
    } = error
    {
        w.u8(match direction {
            Direction::Input => DIRECTION_INPUT,
            Direction::Output => DIRECTION_OUTPUT,
        });
        let (variant, words) = violation_words(violation);
        w.u8(variant);
        for word in words {
            w.u64(word);
        }
    }
}

/// A quotation transport error: its variant in declaration order, and the
/// resource of an exceeded budget.
fn write_quote_error(w: &mut Writer, error: q::Error) {
    use q::Error as E;
    let (code, resource) = match error {
        E::InvalidLimits => (QUOTE_INVALID_LIMITS, NO_RESOURCE),
        // The resource is its position among `q::Resource`'s variants.
        E::Budget(r) => (QUOTE_BUDGET, r as u8),
        E::Protocol => (QUOTE_PROTOCOL, NO_RESOURCE),
        E::Entry => (QUOTE_ENTRY, NO_RESOURCE),
        E::Slot => (QUOTE_SLOT, NO_RESOURCE),
        E::Slice => (QUOTE_SLICE, NO_RESOURCE),
        E::Utf8 => (QUOTE_UTF8, NO_RESOURCE),
        E::Token => (QUOTE_TOKEN, NO_RESOURCE),
        E::Delimiters => (QUOTE_DELIMITERS, NO_RESOURCE),
        E::ItemsInFailure => (QUOTE_ITEMS_IN_FAILURE, NO_RESOURCE),
        E::Allocation => (QUOTE_ALLOCATION, NO_RESOURCE),
    };
    w.u8(STATUS_QUOTE);
    w.u8(code);
    w.u8(resource);
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let slice = self
            .at
            .checked_add(n)
            .and_then(|end| self.bytes.get(self.at..end))
            .ok_or("truncated request")?;
        self.at += n;
        Ok(slice)
    }
    fn array<const N: usize>(&mut self) -> Result<[u8; N], String> {
        self.take(N)?
            .try_into()
            .map_err(|_| "truncated request".into())
    }
    fn u8(&mut self) -> Result<u8, String> {
        Ok(u8::from_le_bytes(self.array()?))
    }
    fn u32(&mut self) -> Result<u32, String> {
        Ok(u32::from_le_bytes(self.array()?))
    }
    fn u64(&mut self) -> Result<u64, String> {
        Ok(u64::from_le_bytes(self.array()?))
    }
    fn string_bytes(&mut self) -> Result<Vec<u8>, String> {
        let n = self.u32()? as usize;
        Ok(self.take(n)?.to_vec())
    }
    fn string(&mut self) -> Result<String, String> {
        String::from_utf8(self.string_bytes()?).map_err(|_| "a string is not UTF-8".into())
    }
}

struct Writer(Vec<u8>);

impl Writer {
    fn bytes(&mut self, b: &[u8]) {
        self.0.extend_from_slice(b);
    }
    fn u8(&mut self, v: u8) {
        self.0.push(v);
    }
    fn u32(&mut self, v: u32) {
        self.bytes(&v.to_le_bytes());
    }
    fn u64(&mut self, v: u64) {
        self.bytes(&v.to_le_bytes());
    }
    /// Every count in a response is bounded by the transport, stdio or
    /// output limits, all far below `u32::MAX`.
    fn count(&mut self, n: usize) {
        self.u32(u32::try_from(n).unwrap_or(u32::MAX));
    }
    fn blob(&mut self, b: &[u8]) {
        self.count(b.len());
        self.bytes(b);
    }
    fn string(&mut self, s: &str) {
        self.blob(s.as_bytes());
    }
}
