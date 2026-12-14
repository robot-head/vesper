//! The input of `@vesper/backend-checks` (SH4 lane 17, #1291): the emitted
//! Cranelift functions of one build, the world facts the verifiers read, the
//! capability facts, the policy and the source, as little-endian u64 words
//! in one `Str` (the layout is documented in
//! packages/vesper-backend-checks/src/input.ves).
//!
//! Everything Cranelift computes is input here: the instruction tables, the
//! opcode properties, the machine code the stack verifier measures (compiled
//! with the object ISA, exactly as `native_verifiers::measure_emitted` does)
//! and `verify_function`'s verdict. The verifiers' own logic is not.
#![allow(dead_code)]

use crate::cranelift_codegen::control::ControlPlane;
use crate::cranelift_codegen::ir::ExternalName;
use crate::cranelift_codegen::{Context, FinalizedRelocTarget};
use std::collections::{BTreeSet, HashMap};
use vesper::capability_effects::{self, Capability};
use vesper::check::World;
use vesper::native::{self, EmittedFunction};
use vesper::native_verifiers::{NativeVerifier, NativeVerifierPolicy};

/// Interned strings: index 0 is the empty string, as in `@vesper/check-data`'s
/// `Names`, and indices are the Vesper symbols.
#[derive(Default)]
pub struct Enc {
    strs: Vec<String>,
    map: HashMap<String, u64>,
    pub w: Vec<u64>,
}

impl Enc {
    pub fn new() -> Self {
        let mut e = Self::default();
        e.s("");
        e
    }
    pub fn s(&mut self, s: &str) -> u64 {
        if let Some(&i) = self.map.get(s) {
            return i;
        }
        let i = self.strs.len() as u64;
        self.strs.push(s.to_string());
        self.map.insert(s.to_string(), i);
        i
    }
    fn put(&mut self, x: u64) {
        self.w.push(x);
    }
    fn str(&mut self, s: &str) {
        let i = self.s(s);
        self.put(i);
    }
    fn strs<'a>(&mut self, list: impl IntoIterator<Item = &'a String>) {
        let v: Vec<u64> = list.into_iter().map(|s| self.s(s)).collect();
        self.put(v.len() as u64);
        self.w.extend(v);
    }
    fn opt_str(&mut self, s: Option<&str>) {
        match s {
            Some(s) => {
                self.put(1);
                self.str(s);
            }
            None => {
                self.put(0);
                self.put(0);
            }
        }
    }
    fn list(&mut self, v: &[u64]) {
        self.put(v.len() as u64);
        self.w.extend_from_slice(v);
    }
    /// The string table, then the words.
    pub fn finish(self) -> Vec<u8> {
        let mut out = Vec::new();
        let push = |out: &mut Vec<u8>, x: u64| out.extend_from_slice(&x.to_le_bytes());
        push(&mut out, self.strs.len() as u64);
        for s in &self.strs {
            push(&mut out, s.len() as u64);
            let mut b = s.as_bytes().to_vec();
            b.resize(s.len().div_ceil(8) * 8, 0);
            out.extend_from_slice(&b);
        }
        push(&mut out, self.w.len() as u64);
        for x in &self.w {
            push(&mut out, *x);
        }
        out
    }
}

pub fn verifier_mask(set: &BTreeSet<NativeVerifier>) -> u64 {
    set.iter()
        .map(|v| match v {
            NativeVerifier::ConstTime => 1,
            NativeVerifier::Stack => 2,
            NativeVerifier::Realtime => 4,
            NativeVerifier::DetFloat => 8,
        })
        .sum()
}

fn cap_mask(caps: &BTreeSet<Capability>) -> u64 {
    caps.iter()
        .map(|c| match c {
            Capability::ConstTime => 1,
            Capability::Realtime => 2,
            Capability::DetFloat => 4,
            Capability::ConstDenorm => 8,
        })
        .sum()
}

pub use vesper_cranelift_sys::verification::clif;

impl vesper_cranelift_sys::verification::ClifWriter for Enc {
    fn words(&mut self) -> &mut Vec<u64> {
        &mut self.w
    }

    fn str(&mut self, text: &str) {
        Enc::str(self, text);
    }
}

// ------------------------------------------------------------------ the case

/// What one run asks for.
pub enum Mode<'a> {
    /// `verify_emitted(world, functions, target, verifiers, policy)`.
    Emitted(&'a BTreeSet<NativeVerifier>, &'a NativeVerifierPolicy),
    /// `verify_native_with_capabilities`'s verification half: `requested`
    /// plus the capability verifiers under the derived policy over `base`.
    Capabilities(&'a BTreeSet<NativeVerifier>, &'a NativeVerifierPolicy),
}

fn policy(e: &mut Enc, p: &NativeVerifierPolicy) {
    e.put(p.const_time.len() as u64);
    for (k, c) in &p.const_time {
        e.str(k);
        e.strs(&c.secret);
        e.strs(&c.declassify);
        e.strs(&c.constant_time_callees);
    }
    e.put(p.stack.roots.len() as u64);
    for (k, b) in &p.stack.roots {
        e.str(k);
        e.put(u64::from(*b));
    }
    e.put(p.stack.external_bounds.len() as u64);
    for (k, b) in &p.stack.external_bounds {
        e.str(k);
        e.put(u64::from(*b));
    }
    let rt = &p.realtime;
    e.put(rt.roots.len() as u64);
    for (k, b) in &rt.roots {
        e.str(k);
        e.w.extend([u64::from(b.is_some()), b.unwrap_or(0)]);
    }
    match &rt.allowed_effects {
        Some(list) => {
            e.put(1);
            e.strs(list);
        }
        None => e.w.extend([0, 0]),
    }
    e.put(rt.symbols.len() as u64);
    for (k, s) in &rt.symbols {
        e.str(k);
        e.strs(&s.effects);
        e.put(s.frame_bytes);
    }
    e.put(rt.effects.len() as u64);
    for (k, list) in &rt.effects {
        e.str(k);
        e.strs(list);
    }
    e.put(rt.loop_bounds.len() as u64);
    for (k, b) in &rt.loop_bounds {
        e.str(k);
        e.put(*b);
    }
    e.w.extend([
        u64::from(rt.reject_unbounded_loops),
        u64::from(rt.max_loop_iterations.is_some()),
        rt.max_loop_iterations.unwrap_or(0),
    ]);
    let d = &p.det_float;
    match &d.functions {
        Some(list) => {
            e.put(1);
            e.strs(list);
        }
        None => e.w.extend([0, 0]),
    }
    e.put(u64::from(d.allow_fma));
    e.strs(&d.allowed_float_calls);
    e.opt_str(d.reduction_order.as_deref());
}

/// `verify_function`'s verdict on an emitted function (input.ves): valid,
/// invalid (then its error), or not run because the detfloat verifier does
/// not audit the function.
const VERDICT_OK: u64 = 0;
const VERDICT_INVALID: u64 = 1;
const VERDICT_NOT_RUN: u64 = 2;

/// The status of an emitted function's machine code (input.ves): compiled
/// (then the code), failed (then the error), no ISA, or not compiled
/// because the stack verifier does not reach it.
const CODE_COMPILED: u64 = 0;
const CODE_FAILED: u64 = 1;
const CODE_NO_ISA: u64 = 2;
const CODE_NOT_REACHED: u64 = 3;

/// Encodes one verification run (input.ves documents the sections).
pub fn encode(
    world: &World,
    functions: &[EmittedFunction],
    target: Option<&str>,
    mode: &Mode,
    file: &str,
    source: &str,
) -> Vec<u8> {
    let mut e = Enc::new();
    let (kind, requested, base) = match mode {
        Mode::Emitted(v, p) => (0, *v, *p),
        Mode::Capabilities(v, p) => (1, *v, *p),
    };
    e.put(kind);
    e.put(verifier_mask(requested));
    e.str(file);
    e.str(source);
    e.put(u64::from(native::needs_nan_canonicalization(world)));
    // The world's functions, in `world.functions` order.
    e.put(world.functions.len() as u64);
    for f in world.functions.values() {
        e.str(&f.name);
        e.w.extend([f.span.start as u64, f.span.end as u64]);
        e.put(cap_mask(&capability_effects::capabilities(&f.effects)));
        e.put(cap_mask(&native::closure_capabilities(f)));
        // `native_verifiers::not_emitted`'s "specialized into its callers".
        let specialized = f.effects.tail.is_some()
            || f.effects
                .instances
                .iter()
                .any(|x| !capability_effects::is_capability_effect(&x.name))
            || f.params
                .iter()
                .any(|p| matches!(p.ty, vesper::ast::Type::Function { .. }))
            || matches!(f.result, vesper::ast::Type::Function { .. });
        e.put(u64::from(specialized));
        e.put(u64::from(capability_effects::is_declassify_gate(&f.name)));
        let params: Vec<String> = f.params.iter().map(|p| p.name.clone()).collect();
        e.strs(&params);
    }
    // Capability facts (`capability_policies`), for mode 1.
    if kind == 1 {
        let checked = vesper::check::Checked {
            world: world.clone(),
            diagnostics: Vec::new(),
            expression_types: Default::default(),
        };
        let caps = capability_effects::capability_policies(&checked).unwrap();
        e.put(caps.const_time.len() as u64);
        for c in &caps.const_time {
            e.str(&c.function);
            let idx: Vec<u64> = c.secret_params.iter().map(|&i| i as u64).collect();
            e.list(&idx);
            e.strs(&c.declassify_callees);
            e.strs(&c.constant_time_callees);
        }
        e.put(caps.realtime.functions.len() as u64);
        for r in &caps.realtime.functions {
            e.str(&r.function);
            e.w.extend([
                u64::from(r.stack_budget_bytes.is_some()),
                r.stack_budget_bytes.unwrap_or(0),
            ]);
        }
        e.put(u64::from(caps.realtime.reject_unbounded_loops));
        e.put(caps.det_float.len() as u64);
        for d in &caps.det_float {
            e.str(&d.function);
            e.strs(&d.allowed_float_calls);
            e.put(u64::from(d.allow_fma));
        }
    }
    policy(&mut e, base);
    // The ISA the stack verifier measures with.
    let optimized = functions.iter().any(|f| f.optimized);
    let isa = native::object_isa_optimized(world, target, optimized);
    match &isa {
        Ok(isa) => {
            e.put(0);
            // The names of `Architecture::X86_64` and `Architecture::Aarch64(_)`
            // (not `x86_64h`, not an `aarch64` with a variant's suffix).
            let arch = isa.triple().architecture.to_string();
            match arch.as_str() {
                "x86_64" => e.put(0),
                a if a == "aarch64" || a.starts_with("aarch64_") => e.put(1),
                _ => e.put(2),
            }
            e.str(&arch);
        }
        Err(msg) => {
            e.put(1);
            e.put(0);
            e.str(msg);
        }
    }
    // What `verify_emitted` (mode 0) never reaches is left out: a
    // const-time entry naming a function that was not emitted fails before
    // the stack verifier compiles anything, the stack verifier stops at the
    // first function that does not compile, and the detfloat verifier runs
    // `verify_function` only on the functions it audits.
    let emitted_mode = kind == 0;
    let fails_early = emitted_mode
        && requested.contains(&NativeVerifier::ConstTime)
        && base
            .const_time
            .keys()
            .any(|k| !functions.iter().any(|f| f.key == *k));
    let mut compile = !emitted_mode || (requested.contains(&NativeVerifier::Stack) && !fails_early);
    let audited = |key: &str| {
        !emitted_mode
            || (!fails_early
                && requested.contains(&NativeVerifier::DetFloat)
                && base.det_float.functions.as_ref().is_none_or(|list| {
                    list.iter().any(|n| {
                        key.strip_prefix(n.as_str())
                            .is_some_and(|rest| rest.is_empty() || rest.starts_with("::cold#"))
                    })
                }))
    };
    // The emitted functions.
    e.put(functions.len() as u64);
    for f in functions {
        e.str(&f.key);
        e.str(&f.source);
        e.str(&f.symbol);
        e.put(u64::from(f.func_id));
        e.put(u64::from(f.optimized));
        e.strs(&f.inlined);
        e.put(f.callees.len() as u64);
        for (id, sym) in &f.callees {
            e.put(u64::from(*id));
            e.str(sym);
        }
        let bound: Vec<String> = native::function_arguments(&f.vars).into_values().collect();
        e.strs(&bound);
        // The instance's parameter layouts (const-time).
        match f.instance(world) {
            Err(msg) => {
                e.put(1);
                e.str(&msg);
            }
            Ok(inst) => {
                e.put(0);
                match vesper::layout::Layout::of(world, &inst.result) {
                    Ok(l) => {
                        e.put(u64::from(l.aggregate()));
                        e.str("");
                    }
                    Err(msg) => {
                        e.put(2);
                        e.str(&msg);
                    }
                }
                e.put(inst.params.len() as u64);
                for p in &inst.params {
                    e.str(&p.name);
                    if p.pass == vesper::ast::Pass::Inout {
                        e.put(1);
                        e.str("");
                    } else {
                        match vesper::layout::Layout::of(world, &p.ty) {
                            Ok(l) => {
                                e.put(u64::from(l.aggregate()));
                                e.str("");
                            }
                            Err(msg) => {
                                e.put(2);
                                e.str(&msg);
                            }
                        }
                    }
                }
            }
        }
        // Cranelift's verdict on the function (Kinetic's audit runs it).
        if audited(&f.key) {
            let flags = crate::cranelift_codegen::settings::Flags::new(
                crate::cranelift_codegen::settings::builder(),
            );
            match crate::cranelift_codegen::verify_function(&f.function, &flags) {
                Ok(()) => {
                    e.put(VERDICT_OK);
                    e.str("");
                }
                Err(err) => {
                    e.put(VERDICT_INVALID);
                    e.str(&err.to_string());
                }
            }
        } else {
            e.put(VERDICT_NOT_RUN);
            e.str("");
        }
        // The machine code the stack verifier measures.
        match &isa {
            Ok(_) if !compile => e.put(CODE_NOT_REACHED),
            Ok(isa) => {
                let mut ctx = Context::for_function(f.function.clone());
                match ctx.compile(&**isa, &mut ControlPlane::default()) {
                    Ok(compiled) => {
                        let code = compiled.code_buffer();
                        e.put(CODE_COMPILED);
                        e.put(code.len() as u64);
                        let words: Vec<u64> = code
                            .chunks(8)
                            .map(|c| {
                                let mut b = [0u8; 8];
                                b[..c.len()].copy_from_slice(c);
                                u64::from_le_bytes(b)
                            })
                            .collect();
                        e.list(&words);
                        e.put(u64::from(compiled.frame_size));
                        let mut libcalls = BTreeSet::new();
                        for reloc in compiled.buffer.relocs() {
                            if let FinalizedRelocTarget::ExternalName(ExternalName::LibCall(lc)) =
                                &reloc.target
                            {
                                libcalls.insert(format!("libcall:{lc}"));
                            }
                        }
                        e.strs(&libcalls);
                    }
                    Err(err) => {
                        e.put(CODE_FAILED);
                        e.str(&format!("{:?}", err.inner));
                        compile = !emitted_mode;
                    }
                }
            }
            Err(_) => e.put(CODE_NO_ISA),
        }
        clif(&mut e, &f.function);
    }
    e.finish()
}

// ------------------------------------------------------------------ reports

/// A report as the Vesper package prints it: `render`'s text, then one line
/// per report field (lib.ves `dump`).
pub fn dump(
    report: &vesper::native_verifiers::NativeVerifierReport,
    file: &str,
    source: &str,
) -> String {
    let mut out = vesper::native_verifiers::render(report, file, source);
    out.push_str("--\n");
    let names: Vec<&str> = report.verifiers.iter().map(|v| v.name()).collect();
    out.push_str(&format!("verifiers {}\n", names.join(",")));
    out.push_str(&format!("functions {}\n", report.functions));
    for n in &report.notes {
        out.push_str(&format!("note {n}\n"));
    }
    for f in &report.findings {
        let opt = |x: Option<usize>| x.map_or("-".to_string(), |v| v.to_string());
        out.push_str(&format!(
            "finding {} {} {} {} {} {} {}\n",
            f.verifier.name(),
            f.function,
            f.inst.map_or("-".to_string(), |v| v.to_string()),
            f.rule,
            f.span.map_or("-".to_string(), |(a, b)| format!("{a}..{b}")),
            opt(f.location),
            f.message
        ));
    }
    if let Some(s) = &report.stack {
        for r in &s.roots {
            out.push_str(&format!(
                "root {} {} {} {} {}\n",
                r.root,
                r.budget_bytes,
                r.worst_case_bytes
                    .map_or("-".to_string(), |v| v.to_string()),
                u8::from(r.within_budget),
                r.worst_path.join(" -> ")
            ));
        }
        for f in &s.findings {
            out.push_str(&format!(
                "stack {} {} {} {}\n",
                f.function,
                f.inst.map_or("-".to_string(), |v| v.to_string()),
                f.rule,
                f.message
            ));
        }
    }
    out
}

/// `verify_emitted` / the verification half of
/// `verify_native_with_capabilities`, as the dump or `error <msg>`.
pub fn rust_text(
    world: &World,
    functions: &[EmittedFunction],
    target: Option<&str>,
    mode: &Mode,
    file: &str,
    source: &str,
) -> String {
    use vesper::native_verifiers as nv;
    let result = match mode {
        Mode::Emitted(v, p) => nv::verify_emitted(world, functions, target, v, p),
        Mode::Capabilities(requested, base) => (|| {
            let mut verifiers = (*requested).clone();
            verifiers.extend(nv::capability_verifiers(world));
            if verifiers.is_empty() {
                return Ok(nv::NativeVerifierReport {
                    verifiers,
                    functions: 0,
                    findings: Vec::new(),
                    stack: None,
                    notes: Vec::new(),
                });
            }
            // `derive_policy` with `explicit_det_float_all`: an explicit
            // `--verify=detfloat` over a base without `det_float.functions`
            // audits every emitted function.
            let mut derived = nv::policy_from_capabilities(world, functions, base)?;
            if requested.contains(&NativeVerifier::DetFloat) && base.det_float.functions.is_none() {
                derived.policy.det_float.functions = None;
            }
            let mut report =
                nv::verify_emitted(world, functions, target, &verifiers, &derived.policy)?;
            report.notes.extend(derived.notes);
            report.findings.splice(0..0, derived.findings);
            Ok(report)
        })(),
    };
    match result {
        Ok(r) => dump(&r, file, source),
        Err(e) => format!("error {e}\n"),
    }
}

struct ReportWords<'a> {
    w: &'a [u64],
    at: usize,
}

impl ReportWords<'_> {
    fn next(&mut self) -> u64 {
        let x = self.w[self.at];
        self.at += 1;
        x
    }

    fn string(&mut self) -> String {
        let n = self.next() as usize;
        let mut b = Vec::with_capacity(n + 8);
        for _ in 0..n.div_ceil(8) {
            b.extend(self.next().to_le_bytes());
        }
        b.truncate(n);
        String::from_utf8(b).expect("utf-8")
    }
}

fn verifier_from_bit(bit: u64) -> NativeVerifier {
    match bit {
        1 => NativeVerifier::ConstTime,
        2 => NativeVerifier::Stack,
        4 => NativeVerifier::Realtime,
        8 => NativeVerifier::DetFloat,
        other => panic!("unknown verifier bit {other}"),
    }
}

/// Decodes the words returned by `backend_verify_report_bytes` into a
/// `Result<NativeVerifierReport, String>`.
pub fn decode_report(
    words: &[u64],
) -> Result<vesper::native_verifiers::NativeVerifierReport, String> {
    use vesper::native_verifiers::{NativeFinding, NativeVerifierReport};
    use vesper::stack_bound::{GraphOrigin, StackBoundReport, StackFinding, StackRootBound};

    let mut r = ReportWords { w: words, at: 0 };
    if r.next() != 0 {
        let msg = r.string();
        assert_eq!(r.at, words.len(), "trailing error report words");
        return Err(msg);
    }
    let mask = r.next();
    let mut verifiers = BTreeSet::new();
    for (bit, v) in [
        (1, NativeVerifier::ConstTime),
        (2, NativeVerifier::Stack),
        (4, NativeVerifier::Realtime),
        (8, NativeVerifier::DetFloat),
    ] {
        if mask & bit != 0 {
            verifiers.insert(v);
        }
    }
    let functions = r.next() as usize;
    let nnotes = r.next() as usize;
    let notes = (0..nnotes).map(|_| r.string()).collect();
    let nf = r.next() as usize;
    let mut findings = Vec::with_capacity(nf);
    for _ in 0..nf {
        let verifier = verifier_from_bit(r.next());
        let function = r.string();
        let has_inst = r.next() != 0;
        let inst_v = r.next();
        let rule = r.string();
        let message = r.string();
        let has_span = r.next() != 0;
        let (s0, s1) = (r.next() as usize, r.next() as usize);
        let has_loc = r.next() != 0;
        let loc = r.next() as usize;
        findings.push(NativeFinding {
            verifier,
            function,
            inst: has_inst.then_some(inst_v as u32),
            rule,
            message,
            span: has_span.then_some((s0, s1)),
            location: has_loc.then_some(loc),
        });
    }
    let stack = if r.next() != 0 {
        let nsr = r.next() as usize;
        let mut roots = Vec::with_capacity(nsr);
        for _ in 0..nsr {
            let root = r.string();
            let budget_bytes = r.next() as u32;
            let has_worst = r.next() != 0;
            let worst = r.next();
            let within_budget = r.next() != 0;
            let np = r.next() as usize;
            let worst_path = (0..np).map(|_| r.string()).collect();
            roots.push(StackRootBound {
                root,
                budget_bytes,
                worst_case_bytes: has_worst.then_some(worst),
                worst_path,
                within_budget,
            });
        }
        let nsf = r.next() as usize;
        let mut sfindings = Vec::with_capacity(nsf);
        for _ in 0..nsf {
            let function = r.string();
            let has_inst = r.next() != 0;
            let inst_v = r.next();
            let rule = r.string();
            let message = r.string();
            sfindings.push(StackFinding {
                function,
                inst: has_inst.then_some(inst_v as u32),
                rule,
                message,
            });
        }
        Some(StackBoundReport {
            origin: GraphOrigin::Cranelift,
            roots,
            findings: sfindings,
        })
    } else {
        None
    };
    assert_eq!(r.at, words.len(), "trailing report words");
    Ok(NativeVerifierReport {
        verifiers,
        functions,
        findings,
        stack,
        notes,
    })
}
