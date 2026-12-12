//! Check the model against the types the source checker actually assigned.
//! Intern labels, including generated ones, without assuming their spelling.
use super::{REGION_EFFECT, is_handle_name, payload_parts, row_label};
use crate::ast::{Effect, Effects, Type};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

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
}

#[test]
fn checked_type_trees_agree_with_lean() {
    let Some(lean) = std::env::var_os("VESPER_LEAN") else {
        eprintln!("set VESPER_LEAN to audit the region type classifier");
        return;
    };
    let mut cases = BTreeSet::new();
    let mut count = 0;
    for entry in std::fs::read_dir("tests/regions").unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_none_or(|ext| ext != "ves") {
            continue;
        }
        let parsed = crate::parser::parse(&std::fs::read_to_string(&path).unwrap());
        assert!(parsed.diagnostics.is_empty(), "{path:?}");
        let world = crate::check::check(&parsed.module).world;
        let mut shapes = Shapes::default();
        let types: Vec<_> = world.types.values().map(|ty| (ty, shapes.ty(ty))).collect();
        for (label, id) in shapes.labels {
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
