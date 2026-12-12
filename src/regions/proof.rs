//! Check the model against the types the source checker actually assigned.
//! Intern labels, including generated ones, without assuming their spelling.
use super::{
    Cut, INSERT_OPERATION, REGION_EFFECT, SET_OPERATION, is_handle_name, pattern_binds,
    payload_parts, row_label, ty_of, visit_expr,
};
use crate::ast::{Effect, Effects, Expr, ExprKind, Pass, Pattern, PatternKind, Statement, Type};
use crate::check::{World, free_names};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

type Entry<'a> = (Option<&'a Pattern>, &'a Expr);

#[derive(Default)]
struct Shapes {
    labels: BTreeMap<String, usize>,
}

impl Shapes {
    fn label(&mut self, name: &str) -> usize {
        let next = self.labels.len();
        *self.labels.entry(name.to_owned()).or_insert(next)
    }

    fn product(items: impl Iterator<Item = String>) -> String {
        items.fold(".empty".to_string(), |rest, t| {
            format!("(.pair {t} {rest})")
        })
    }

    fn effects(&mut self, row: &Effects) -> String {
        Self::product(row.instances.iter().map(|e| {
            let label = match &e.label {
                Some(name) => format!("(some {})", self.label(name)),
                None => "none".to_string(),
            };
            let args = Self::product(e.args.iter().map(|t| self.ty(t)));
            format!("(.effect {label} {args})")
        }))
    }

    fn ty(&mut self, ty: &Type) -> String {
        if let Some((name, payload)) = payload_parts(ty) {
            return format!("(.storage {} {})", self.label(name), self.ty(payload));
        }
        if let Type::Named(name, args) = ty
            && is_handle_name(name)
            && let [r] = args.as_slice()
            && let Some(label) = row_label(r)
        {
            return format!("(.key {})", self.label(label));
        }
        match ty {
            Type::Named(_, args) | Type::Tuple(args) => {
                Self::product(args.iter().map(|t| self.ty(t)))
            }
            Type::Function {
                params,
                result,
                effects,
                ..
            } => {
                let params = Self::product(params.iter().map(|(_, t)| self.ty(t)));
                format!(
                    "(.function {params} {} {})",
                    self.ty(result),
                    self.effects(effects)
                )
            }
            Type::Row(row) => self.effects(row),
            Type::Infer | Type::IntLiteral(_) | Type::PartITerm(_) => ".empty".to_string(),
        }
    }

    fn expression(&mut self, world: &World, e: &Expr) -> String {
        self.ty(ty_of(world, e).unwrap_or(&Type::Infer))
    }

    // Export syntax and types, leaving brand tests and the decision about
    // whether a call can publish an edge to the kernel. All argument sites
    // of a call contribute to a single diagnostic at the call's span.
    fn sites(&mut self, world: &World, e: &Expr) -> Vec<String> {
        let mut sites = Vec::new();
        match &e.kind {
            ExprKind::Assign(_, _, rhs) => {
                sites.push(format!(".assign {}", self.expression(world, rhs)));
            }
            ExprKind::Handle {
                state: Some((_, init)),
                ..
            } => {
                sites.push(format!(".handler {}", self.expression(world, init)));
            }
            ExprKind::Closure { body, .. } => {
                let free = free_names(e);
                let mut captured = Vec::new();
                visit_expr(body, &mut |use_site| {
                    if let ExprKind::Name(name) = &use_site.kind
                        && free.contains(name)
                    {
                        captured.push(self.expression(world, use_site));
                    }
                });
                sites.push(format!(
                    ".capture {} {}",
                    self.expression(world, e),
                    Self::product(captured.into_iter())
                ));
            }
            ExprKind::Call { callee, args, .. } => {
                let receiver = match &callee.kind {
                    ExprKind::Field(object, _) => {
                        format!("(.method {})", self.expression(world, object))
                    }
                    ExprKind::Name(_) => ".named".into(),
                    _ => ".indirect".into(),
                };
                match &callee.kind {
                    ExprKind::Name(name) if world.functions.contains_key(name) => {}
                    ExprKind::Field(..) => {}
                    _ => sites.push(format!(".invoke {}", self.expression(world, callee))),
                }
                for (i, arg) in args.iter().enumerate() {
                    let stored = i + 1 == args.len()
                        && matches!(&callee.kind,
                        ExprKind::Field(_, op) if matches!(op.as_str(), SET_OPERATION | INSERT_OPERATION));
                    sites.push(format!(
                        ".argument {receiver} {} {} {stored}",
                        self.expression(world, &arg.expr),
                        arg.pass == Pass::Inout
                    ));
                }
            }
            _ => {}
        }
        sites
    }

    // Export each side independently. The kernel decides when to
    // split the tuple and when to use the initializer's whole origin.
    fn binder(&mut self, pat: &Pattern) -> String {
        if let PatternKind::Tuple(ps) = &pat.kind {
            return ps.iter().rev().fold("(.group [])".to_owned(), |tail, p| {
                format!("(.tuple {} {tail})", self.binder(p))
            });
        }
        let names: Vec<_> = pattern_binds(pat).iter().map(|n| self.label(n)).collect();
        format!("(.group {names:?})")
    }

    fn initializer(&mut self, world: &World, e: &Expr) -> String {
        match &e.kind {
            ExprKind::Name(n) => format!("(.atom (.name {}))", self.label(n)),
            ExprKind::Tuple(vs) => {
                let whole = self.expression(world, e);
                vs.iter()
                    .rev()
                    .fold("(.atom (.value .empty))".to_owned(), |tail, v| {
                        format!("(.tuple {whole} {} {tail})", self.initializer(world, v))
                    })
            }
            _ => format!("(.atom (.value {}))", self.expression(world, e)),
        }
    }

    fn interval(&mut self, world: &World, before: &[Entry<'_>], after: &[Entry<'_>]) -> String {
        let mut suffix = Vec::new();
        for &(pat, e) in after {
            let uses = free_names(e)
                .into_iter()
                .fold(".empty".to_owned(), |acc, n| {
                    format!("(.both (.name {}) {acc})", self.label(&n))
                });
            let names: Vec<_> = pat
                .into_iter()
                .flat_map(pattern_binds)
                .map(|n| self.label(&n))
                .collect();
            suffix.push(format!("({uses}, {names:?})"));
        }
        let mut block = format!("(.rewind [] [{}] [] [])", suffix.join(", "));
        for &(pat, e) in before.iter().rev() {
            let mut sites = Vec::new();
            visit_expr(e, &mut |node| sites.extend(self.sites(world, node)));
            let tree = sites.into_iter().fold(".pure".to_owned(), |acc, site| {
                format!("(.seq (.write ({site})) {acc})")
            });
            let binds = pat.map_or_else(
                || "[]".to_owned(),
                |p| {
                    format!(
                        "(components {} {})",
                        self.binder(p),
                        self.initializer(world, e)
                    )
                },
            );
            // Project onto one checkpoint. The proof also permits other
            // active marks to come and go at each statement.
            block = format!("(.stmt [0] {tree} {binds} {block})");
        }
        block
    }

    fn audit_block(&mut self, world: &World, block: &Expr, scans: &mut Vec<(String, usize, bool)>) {
        let ExprKind::Block { statements, tail } = &block.kind else {
            return;
        };
        let entries: Vec<Entry<'_>> = statements
            .iter()
            .map(|s| match s {
                Statement::Let { pat, value, .. } => (Some(pat), value),
                Statement::Expr(e) => (None, e),
            })
            .chain(tail.as_deref().map(|e| (None, e)))
            .collect();
        let mut proven = BTreeSet::new();
        let mut rows = vec![];
        super::rewind_flow(world, statements, tail.as_deref(), &mut proven, &mut rows);
        for (i, &(_, e)) in entries.iter().enumerate() {
            if !proven.remove(&e.span.start) {
                continue;
            }
            let (op, arg) = super::mark_operation(world, e).unwrap();
            assert_eq!(op, super::REWIND_OPERATION);
            let ExprKind::Name(mark) = &arg.kind else {
                panic!("indirect mark certified")
            };
            let start = entries[..i]
                .iter()
                .rposition(|(pat, _)| pat.is_some_and(|p| pattern_binds(p).contains(mark)))
                .expect("certified rewind has a lexical binder");
            let (_, init) = entries[start];
            let cap = self.label(super::watermark_label(ty_of(world, init).unwrap()).unwrap());
            assert!(matches!(&init.kind, ExprKind::Call { callee, .. }
                if matches!(&callee.kind, ExprKind::Field(_, op) if op == super::CHECKPOINT_OPERATION)));
            let accepted = !rows
                .iter()
                .any(|d| d.related.iter().any(|r| r.span == e.span));
            let syntax = self.interval(world, &entries[start + 1..i], &entries[i + 1..]);
            scans.push((syntax, cap, accepted));
        }
        assert!(proven.is_empty());
    }
}

#[test]
fn checked_type_trees_agree_with_lean() {
    let Some(lean) = std::env::var_os("VESPER_LEAN") else {
        eprintln!("set VESPER_LEAN to audit the region type classifier");
        return;
    };
    let mut cases = BTreeSet::new();
    let mut decisions = BTreeSet::new();
    let mut scans = Vec::new();
    let mut count = 0;
    for entry in std::fs::read_dir("tests/regions").unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_none_or(|ext| ext != "ves") {
            continue;
        }
        let parsed = crate::parser::parse(&std::fs::read_to_string(&path).unwrap());
        assert!(parsed.diagnostics.is_empty(), "{path:?}");
        let world = crate::check::check(&parsed.module).world;
        audit_intervals(&world, &mut scans);
        let mut shapes = Shapes::default();
        let types: Vec<_> = world.types.values().map(|ty| (ty, shapes.ty(ty))).collect();
        for (label, id) in shapes.labels.clone() {
            let cap = Effect {
                label: Some(label),
                name: REGION_EFFECT.to_owned(),
                args: vec![],
            };
            for (ty, tree) in &types {
                let branded = crate::check::contains_capability(ty, &cap);
                let mutable = super::contains_storage_of(ty, &cap);
                cases.insert((tree.clone(), id, branded, mutable));
                count += 1;
            }
            for body in world.functions.values().filter_map(|f| f.body.as_ref()) {
                let mut cut = Cut {
                    cap: cap.clone(),
                    young: BTreeSet::new(),
                    writes: vec![],
                };
                cut.observe(&world, body);
                visit_expr(body, &mut |e| {
                    let sites = shapes.sites(&world, e);
                    if !sites.is_empty() {
                        decisions.insert((sites.join(", "), id, cut.writes.contains(&e.span)));
                    }
                });
            }
        }
    }
    assert!(cases.iter().any(|(_, _, _, mutable)| *mutable));
    assert!(cases.iter().any(|(_, _, branded, _)| !branded));
    eprintln!(
        "auditing {count} type and label pairs, {} distinct reductions",
        cases.len()
    );
    let mut audit = std::fs::read_to_string("lean/StrataRegions.lean").unwrap();
    audit.push_str("\nopen Vesper.StrataRegions\n");
    for (tree, id, branded, mutable) in cases {
        writeln!(audit, "example : (let t : CapShape := {tree}; (t.branded {id}, t.mutableAt {id})) = ({branded}, {mutable}) := rfl").unwrap();
    }
    assert!(decisions.iter().any(|(_, _, observed)| *observed));
    assert!(decisions.iter().any(|(_, _, observed)| !observed));
    eprintln!("auditing {} distinct write decisions", decisions.len());
    for (sites, id, observed) in decisions {
        writeln!(audit, "example : ([{sites}] : List WriteSite).any (WriteSite.observe {id}) = {observed} := rfl").unwrap();
    }
    let cases = std::fs::read_to_string("tests/regions/rewind_cases.txt").unwrap();
    for body in cases.lines().chain([
        "let x = r.ref(1); r.rewind(sink m); let x = keep; r.get(x)",
        "let pair = (keep, r.box(2)); let (_, y) = pair; r.rewind(sink m); r.get(y)",
        "let pair = (keep, r.box(2)); let (x, _) = pair; r.rewind(sink m); let x = keep; r.get(x)",
        "let pair = (keep, r.box(2)); let (x, x) = pair; r.rewind(sink m); r.get(x)",
        "let x = r.ref(1); r.rewind(sink m); let x = r.get(x); x",
        "let n = r.checkpoint(); let x = r.box(2); r.rewind(sink n); r.rewind(sink m); r.get(keep)",
        "let (x, y) = (keep, r.ref(1)); r.rewind(sink m); r.get(x)",
    ]) {
        let parsed = crate::parser::parse(&format!(
            "fn main() -> i64 {{ region r {{ let keep = r.box(1); let outer = r.box(keep); let m = r.checkpoint(); {body} }} }}"
        ));
        assert!(parsed.diagnostics.is_empty(), "{body}");
        audit_intervals(&crate::check::check(&parsed.module).world, &mut scans);
    }
    let accepted = scans.iter().filter(|(_, _, ok)| *ok).count();
    assert!(accepted > 0 && accepted < scans.len());
    eprintln!(
        "auditing {} lexical intervals ({accepted} accepted)",
        scans.len()
    );
    for (block, cap, ok) in scans {
        writeln!(audit, "example : (let p : Lexical := {block}; (p.visit {cap} (fun _ => false) false, p.twoPass (fun _ => {cap}) 0 [])) = ({ok}, {ok}) := rfl").unwrap();
    }
    let mut child = Command::new(lean)
        .arg("--stdin")
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(audit.as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
}

fn audit_intervals(world: &World, scans: &mut Vec<(String, usize, bool)>) {
    let mut shapes = Shapes::default();
    for body in world.functions.values().filter_map(|f| f.body.as_ref()) {
        visit_expr(body, &mut |node| shapes.audit_block(world, node, scans));
    }
}
