//! Replay the physical search and insertion descent on lowered package IR.
//! Branch observations range over occupied words and every comparison;
//! the loop header represents an arbitrary legal cursor.
use std::collections::{BTreeMap, BTreeSet};
use vesper::{
    ast::{Literal, Pass, Pattern, PatternKind},
    ir::{FunctionIr, Op, Terminator, ValueId},
    seq::SeqOp,
};

const MODULE: &str = "vesper_2std__collections__btree__";
const METHODS: &str = "vesper_2std__collections__btree__CacheBTree::";
const EDIT: &str = "vesper_2std__collections__btree_1edit__";
const CMP: &str = "impl$Ord.u64$cmp";
const KEYS_PER_ROW: i128 = 16;
const KIDS_PER_ROW: i128 = 17;

#[derive(Clone, Debug, PartialEq, Eq)]
enum V {
    Name(&'static str),
    Number(i128),
    Tagged(&'static str, Vec<V>),
    Unit,
}
use V::{Name as N, Number as W, Unit};

fn op(tag: &'static str, args: impl Into<Vec<V>>) -> V {
    V::Tagged(tag, args.into())
}
fn mul(a: V, factor: i128) -> V {
    op("wrapping_mul", [a, W(factor)])
}
fn addr(a: V, factor: i128, slot: V) -> V {
    op("wrapping_add", [mul(a, factor), slot])
}
fn inc(i: V) -> V {
    op("wrapping_add", [i, W(1)])
}
fn dec(i: V) -> V {
    op("wrapping_sub", [i, W(1)])
}
fn slice(row: &'static str) -> V {
    op("slice", [N(row)])
}
fn read_at(row: &'static str, index: V, fallback: V) -> V {
    op("at", [slice(row), index, fallback])
}

const ROW: V = N("row");
const LEAF: V = N("leaf");
const NODE: V = N("node");
const TREE: V = N("self");
const KEY: V = N("key");
const SLOT: V = N("slot");
const CURSOR: V = N("i");
const HEIGHT: V = N("h");
const END: V = N("n");
const FOUND: V = N("found");
const NONE_ID: V = N("none_id");

#[derive(Clone, Copy)]
enum Case {
    Scan {
        child: bool,
        end: bool,
        present: bool,
        ordering: &'static str,
    },
    Walk {
        insert: bool,
        end: bool,
    },
    Position {
        empty: bool,
        end: bool,
        present: bool,
        ordering: &'static str,
    },
    LeafShift {
        end: bool,
    },
    LeafCount,
    Kid,
}

fn constructor(p: &Pattern) -> Option<&str> {
    match &p.kind {
        PatternKind::Constructor { name, .. } => Some(name),
        _ => None,
    }
}

struct Replay<'a> {
    f: &'a FunctionIr,
    method_suffix: &'a str,
    case: Case,
    locals: BTreeMap<&'a str, V>,
    values: BTreeMap<ValueId, V>,
    events: Vec<V>,
    header: Option<usize>,
}

impl<'a> Replay<'a> {
    fn local(&self, suffix: &str) -> &'a str {
        let mut names = self.f.locals.keys().filter(|n| n.ends_with(suffix));
        let name = names.next().expect("missing BTree cursor");
        assert!(names.next().is_none());
        name
    }

    fn begin_loop(&mut self, block: usize) {
        assert_eq!(self.header.replace(block), None);
        self.values.clear();
        match self.case {
            Case::Scan { child, .. } => {
                let index = self.local("_i");
                assert_eq!(self.locals[index], W(0));
                let count = self.local("_n");
                let base = self.local("_base");
                let expected = if child {
                    read_at("icount", ROW, W(0))
                } else {
                    op("leaf_count", [TREE, ROW])
                };
                assert_eq!(self.locals[count], expected);
                assert_eq!(self.locals[base], mul(ROW, KEYS_PER_ROW));
                self.locals.insert(index, CURSOR);
                self.locals.insert(count, END);
            }
            Case::Walk { insert, .. } => {
                let node = self.local("_node");
                let height = self.local("_h");
                assert_eq!(
                    (self.locals[node].clone(), self.locals[height].clone()),
                    (N("root"), N("height"))
                );
                assert_eq!(
                    self.events,
                    if insert {
                        vec![op("clear", [N("path")]), op("clear", [N("slots")])]
                    } else {
                        vec![]
                    }
                );
                self.events.clear();
                self.locals.insert(node, NODE);
                self.locals.insert(height, HEIGHT);
            }
            Case::LeafShift { .. } => {
                let i = self.local("_i");
                let n = self.local("_n");
                let base = self.local("_base");
                let occupied = read_at("lcount", LEAF, W(0));
                assert_eq!(self.locals[i], occupied);
                assert_eq!(self.locals[n], occupied);
                assert_eq!(self.locals[base], mul(LEAF, KEYS_PER_ROW));
                self.locals.insert(i, CURSOR);
                self.locals.insert(n, END);
            }
            _ => panic!("unexpected BTree loop"),
        }
    }

    fn branch(&self, demand: &V) -> bool {
        match self.case {
            Case::Scan { end, .. } => {
                assert_eq!(*demand, op(">=", [CURSOR, END]));
                end
            }
            Case::Walk { end, .. } if *demand == op("==", [HEIGHT, W(0)]) => end,
            Case::Walk { insert: true, .. } if *demand == op("==", [N("root"), NONE_ID]) => false,
            Case::Position { empty, .. } if *demand == op("==", [N("root"), NONE_ID]) => empty,
            Case::Position { end, .. } => {
                assert_eq!(
                    *demand,
                    op(
                        ">=",
                        [
                            op("leaf_pos", [TREE, LEAF, KEY]),
                            op("leaf_count", [TREE, LEAF])
                        ]
                    )
                );
                end
            }
            Case::LeafShift { end } => {
                assert_eq!(*demand, op("<=", [CURSOR, SLOT]));
                end
            }
            _ => panic!("unexpected BTree guard {demand:?}"),
        }
    }

    fn call(&mut self, callee: &str, inputs: Vec<V>) -> V {
        let pref = callee.strip_prefix(METHODS);
        let method = pref.and_then(|name| name.strip_suffix(self.method_suffix));
        match method {
            Some("child_slot") => op("child_slot", inputs),
            Some("leaf_count") => {
                assert!(matches!(&inputs[..], [_, N("row") | N("leaf") | N("node")]));
                op("leaf_count", inputs)
            }
            Some("leaf_pos") => {
                assert_eq!(inputs[0], TREE);
                assert_eq!(inputs[2], KEY);
                op("leaf_pos", inputs)
            }
            Some("kid") => op("kid", inputs),
            Some("find_leaf") => {
                assert_eq!(inputs, [TREE, KEY]);
                self.events.push(op("find_leaf", inputs));
                LEAF
            }
            _ => {
                if callee == CMP {
                    return op("cmp", inputs);
                }
                let label = callee
                    .strip_prefix(MODULE)
                    .or_else(|| callee.strip_prefix(EDIT))
                    .expect("foreign call in BTree");
                match label {
                    "at" => op("at", inputs),
                    "none_1id" => {
                        assert!(inputs.is_empty());
                        NONE_ID
                    }
                    "write_1leaf_1entry" => {
                        self.events.push(op("write_entry", inputs));
                        Unit
                    }
                    _ => panic!("unexpected BTree callee {callee}"),
                }
            }
        }
    }

    fn select(&mut self, value: &V) -> &'static str {
        let V::Tagged(label, inputs) = value else {
            panic!("unexpected BTree match");
        };
        match (*label, self.case) {
            ("get", Case::Scan { child, present, .. }) => {
                assert_eq!(
                    *inputs,
                    [
                        N(if child { "ikeys" } else { "lkeys" }),
                        addr(ROW, KEYS_PER_ROW, CURSOR)
                    ]
                );
                self.events.push(value.clone());
                if present {
                    "Option::Some"
                } else {
                    "Option::None"
                }
            }
            (
                "cmp",
                Case::Scan {
                    child, ordering, ..
                },
            ) => {
                assert_eq!(*inputs, if child { [KEY, FOUND] } else { [FOUND, KEY] });
                ordering
            }
            ("get", Case::Position { present, .. }) => {
                assert_eq!(
                    *inputs,
                    [
                        N("lkeys"),
                        addr(LEAF, KEYS_PER_ROW, op("leaf_pos", [TREE, LEAF, KEY]))
                    ]
                );
                self.events.push(value.clone());
                if present {
                    "Option::Some"
                } else {
                    "Option::None"
                }
            }
            ("cmp", Case::Position { ordering, .. }) => {
                assert_eq!(*inputs, [FOUND, KEY]);
                ordering
            }
            _ => panic!("unexpected BTree match on {value:?}"),
        }
    }

    fn back_edge(&self) {
        match self.case {
            Case::Scan {
                present: true,
                end: false,
                child,
                ordering,
            } => {
                assert_eq!(ordering == "Less", !child);
                assert_eq!(self.locals[self.local("_i")], inc(CURSOR));
                assert_eq!(self.events.len(), 1);
            }
            Case::Walk { insert, end: false } => {
                let slot = op("child_slot", [TREE, NODE, KEY]);
                assert_eq!(
                    self.locals[self.local("_node")],
                    op("kid", [TREE, NODE, slot.clone()])
                );
                assert_eq!(self.locals[self.local("_h")], dec(HEIGHT));
                assert_eq!(
                    self.events,
                    if insert {
                        vec![
                            op("push", [N("path"), NODE]),
                            op("push", [N("slots"), slot]),
                        ]
                    } else {
                        vec![]
                    }
                );
            }
            Case::LeafShift { end: false } => {
                assert_eq!(self.locals[self.local("_i")], dec(CURSOR));
                let from = addr(LEAF, KEYS_PER_ROW, dec(CURSOR));
                let to = addr(LEAF, KEYS_PER_ROW, CURSOR);
                assert_eq!(
                    self.events,
                    [
                        op(
                            "set",
                            [N("lkeys"), to.clone(), read_at("lkeys", from.clone(), KEY)]
                        ),
                        op("set", [N("lvids"), to, read_at("lvids", from, N("value"))]),
                    ]
                );
            }
            _ => panic!("unexpected BTree back edge"),
        }
    }

    fn expected_return(&self) -> V {
        match self.case {
            Case::Scan { end: true, .. } => {
                assert!(self.events.is_empty());
                END
            }
            Case::Scan { present: false, .. } => {
                assert_eq!(self.events.len(), 1);
                END
            }
            Case::Scan {
                child, ordering, ..
            } => {
                assert_eq!(ordering == "Less", child);
                assert_eq!(self.events.len(), 1);
                CURSOR
            }
            Case::Walk {
                insert: false,
                end: true,
            } => {
                assert!(self.events.is_empty());
                NODE
            }
            Case::Position {
                empty,
                end,
                present,
                ordering,
            } => {
                assert_eq!(
                    self.events.len(),
                    if empty {
                        0
                    } else if end {
                        1
                    } else {
                        2
                    }
                );
                if !empty && !end && present && ordering == "Equal" {
                    read_at(
                        "lvids",
                        addr(LEAF, KEYS_PER_ROW, op("leaf_pos", [TREE, LEAF, KEY])),
                        NONE_ID,
                    )
                } else {
                    NONE_ID
                }
            }
            Case::LeafShift { end: true } => {
                assert_eq!(
                    self.events,
                    [
                        op(
                            "write_entry",
                            [
                                N("lkeys"),
                                N("lvids"),
                                addr(LEAF, KEYS_PER_ROW, SLOT),
                                KEY,
                                N("value")
                            ]
                        ),
                        op("set", [N("lcount"), LEAF, inc(END)]),
                    ]
                );
                Unit
            }
            Case::Kid => read_at("ikids", addr(ROW, KIDS_PER_ROW, SLOT), NONE_ID),
            Case::LeafCount => read_at("lcount", ROW, W(0)),
            _ => panic!("premature BTree return"),
        }
    }
}

fn replay(f: &FunctionIr, method_suffix: &str, case: Case) {
    let args: &[V] = match case {
        Case::Walk { insert: true, .. } => &[TREE, KEY, N("value")],
        Case::Walk { .. } | Case::Position { .. } => &[TREE, KEY],
        Case::Scan { .. } => &[TREE, ROW, KEY],
        Case::Kid => &[TREE, ROW, SLOT],
        Case::LeafCount => &[TREE, ROW],
        Case::LeafShift { .. } => &[TREE, LEAF, SLOT, KEY, N("value")],
    };
    assert_eq!(f.params.len(), args.len());
    let may_write = matches!(
        case,
        Case::Walk { insert: true, .. } | Case::LeafShift { .. }
    );
    assert_eq!(
        f.params[0].pass,
        if may_write { Pass::Inout } else { Pass::In }
    );
    assert!(f.external_captures.is_empty());
    let mut m = Replay {
        f,
        method_suffix,
        case,
        locals: f
            .params
            .iter()
            .zip(args)
            .map(|(p, v)| (p.name.as_str(), v.clone()))
            .collect(),
        values: BTreeMap::new(),
        events: Vec::new(),
        header: None,
    };
    let mut pc = 0;
    let mut seen = BTreeSet::new();
    loop {
        if m.header == Some(pc) {
            m.back_edge();
            return;
        }
        assert!(seen.insert(pc));
        let block = &f.blocks[pc];
        for (index, ins) in block.instructions.iter().enumerate() {
            assert!(!ins.fallible);
            let v = match &ins.op {
                Op::Unit => Unit,
                Op::Loop => {
                    m.begin_loop(pc);
                    Unit
                }
                Op::Constant(Literal::Int(i)) => W(*i),
                Op::Read {
                    root,
                    path,
                    projections,
                    ..
                } if projections.is_empty() => match path.as_slice() {
                    [] => m.locals[root.as_str()].clone(),
                    [field] if root == &f.params[0].name => N(match field.as_str() {
                        "lcount" => "lcount",
                        "lkeys" => "lkeys",
                        "lvids" => "lvids",
                        "icount" => "icount",
                        "ikeys" => "ikeys",
                        "ikids" => "ikids",
                        "path" => "path",
                        "slots" => "slots",
                        "root" => "root",
                        "height" => "height",
                        _ => panic!("unexpected BTree field {field}"),
                    }),
                    _ => panic!("unexpected BTree place"),
                },
                Op::Bind { pattern, value } => {
                    let v = m.values[value].clone();
                    match &pattern.kind {
                        PatternKind::Bind(slot) => {
                            assert!(m.locals.insert(slot, v).is_none());
                        }
                        PatternKind::Constructor {
                            name,
                            fields,
                            named: false,
                        } if name == "Option::Some" => {
                            let [(_, p)] = fields.as_slice() else {
                                panic!("missing record payload");
                            };
                            let PatternKind::Bind(slot) = &p.kind else {
                                panic!("missing record binder");
                            };
                            assert!(m.locals.insert(slot, FOUND).is_none());
                        }
                        PatternKind::Constructor { fields, .. } if fields.is_empty() => {}
                        PatternKind::Wild => {}
                        _ => panic!("unexpected BTree binding"),
                    }
                    Unit
                }
                Op::Write { place, op, value }
                    if op == "=" && m.locals.contains_key(place.as_str()) =>
                {
                    assert!(["_i", "_node", "_h"].iter().any(|s| place.ends_with(s)));
                    m.locals.insert(place, m.values[value].clone());
                    Unit
                }
                Op::Binary(tag, a, b) => op(
                    match tag.as_str() {
                        "wrapping_add" => "wrapping_add",
                        "wrapping_sub" => "wrapping_sub",
                        "wrapping_mul" => "wrapping_mul",
                        "==" => "==",
                        ">=" => ">=",
                        "<=" => "<=",
                        _ => panic!("unexpected BTree arithmetic {tag}"),
                    },
                    [m.values[a].clone(), m.values[b].clone()],
                ),
                Op::Seq {
                    op: primitive,
                    args,
                } => {
                    let inputs: Vec<_> = args.iter().map(|a| m.values[&a.value].clone()).collect();
                    let [N(field), ..] = inputs.as_slice() else {
                        panic!("unknown arena receiver");
                    };
                    let place = args[0].place.as_ref().expect("arena must be a place");
                    assert_eq!(
                        (place.root.as_str(), place.path.as_slice()),
                        (f.params[0].name.as_str(), &[field.to_string()][..])
                    );
                    let read = matches!(primitive, SeqOp::AsSlice | SeqOp::TryGet);
                    assert_eq!(args[0].pass, if read { Pass::In } else { Pass::Inout });
                    match primitive {
                        SeqOp::AsSlice => op("slice", inputs),
                        SeqOp::TryGet => op("get", inputs),
                        SeqOp::Clear | SeqOp::Push | SeqOp::TrySet => {
                            assert!(may_write);
                            m.events.push(op(
                                match primitive {
                                    SeqOp::Clear => "clear",
                                    SeqOp::Push => "push",
                                    SeqOp::TrySet => "set",
                                    _ => unreachable!(),
                                },
                                inputs,
                            ));
                            Unit
                        }
                        _ => panic!("unexpected BTree arena primitive {primitive:?}"),
                    }
                }
                Op::Call {
                    callee,
                    args,
                    capability: None,
                    ..
                } => {
                    let inputs: Vec<_> = args.iter().map(|a| m.values[&a.value].clone()).collect();
                    if matches!(
                        case,
                        Case::Walk {
                            insert: true,
                            end: true
                        }
                    ) && callee == &format!("{METHODS}leaf_pos{method_suffix}")
                    {
                        assert_eq!(inputs, [TREE, NODE, KEY]);
                        assert!(m.events.is_empty());
                        for (suffix, expected) in
                            [("_leaf", NODE), ("_n", op("leaf_count", [TREE, NODE]))]
                        {
                            let mut bound =
                                m.locals.iter().filter(|(name, _)| name.ends_with(suffix));
                            assert_eq!(bound.next().map(|(_, value)| value), Some(&expected));
                            assert!(bound.next().is_none());
                        }
                        return;
                    }
                    if callee.ends_with("__write_1leaf_1entry") {
                        assert_eq!([args[0].pass, args[1].pass], [Pass::Inout, Pass::Inout]);
                        for (arg, field) in args[..2].iter().zip(["lkeys", "lvids"]) {
                            let place = arg
                                .place
                                .as_ref()
                                .expect("entry write must address an arena");
                            assert_eq!(place.root, f.params[0].name);
                            assert_eq!(place.path, [field]);
                        }
                        assert!(args[2..].iter().all(|a| a.pass == Pass::In));
                    } else {
                        assert!(args.iter().all(|a| a.pass == Pass::In));
                    }
                    m.call(callee, inputs)
                }
                Op::Exit { value, owner } if owner == &f.name => {
                    assert_eq!(index + 1, block.instructions.len());
                    assert!(matches!(block.terminator, Terminator::Unreachable));
                    assert_eq!(m.values[value], m.expected_return());
                    return;
                }
                unknown => panic!("unexpected BTree instruction {unknown:?}"),
            };
            m.values.insert(ins.dest, v);
        }
        match &block.terminator {
            Terminator::Return(v) => {
                assert_eq!(m.values[v], m.expected_return());
                return;
            }
            Terminator::Branch { condition, yes, no } => {
                pc = if m.branch(&m.values[condition]) {
                    *yes
                } else {
                    *no
                }
            }
            Terminator::Match { value, arms } => {
                let v = m.values[value].clone();
                let name = m.select(&v);
                pc = arms
                    .iter()
                    .find_map(|(pat, target)| {
                        (constructor(pat) == Some(name) || matches!(pat.kind, PatternKind::Wild))
                            .then_some(*target)
                    })
                    .expect("unhandled BTree arm");
            }
            Terminator::Jump { block, args } => {
                let params = &f.blocks[*block].params;
                assert_eq!(params.len(), args.len());
                let copied: Vec<_> = args.iter().map(|a| m.values[a].clone()).collect();
                m.values.extend(params.iter().copied().zip(copied));
                pc = *block;
            }
            op => panic!("unexpected BTree terminator {op:?}"),
        }
    }
}

#[test]
fn production_btree_descent_and_leaf_edits_match_the_model() {
    let dir = super::driver(super::DRIVER);
    let ir = vesper::ir::lower(&super::load(&dir.0));
    let mut checked = 0;
    for insert in ir
        .functions
        .values()
        .filter(|f| f.name.starts_with(&format!("{METHODS}insert$mono$")))
    {
        let suffix = insert
            .name
            .strip_prefix(&format!("{METHODS}insert"))
            .unwrap();
        let get = |name| &ir.functions[&format!("{METHODS}{name}{suffix}")];
        let mut reversed = get("leaf_pos").clone();
        let mut cmp = reversed
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.instructions)
            .filter_map(|instruction| match &mut instruction.op {
                Op::Call { callee, args, .. } if callee == CMP => Some(args),
                _ => None,
            });
        cmp.next().expect("missing leaf comparison").swap(0, 1);
        assert!(cmp.next().is_none());
        assert!(
            std::panic::catch_unwind(|| replay(
                &reversed,
                suffix,
                Case::Scan {
                    child: false,
                    end: false,
                    present: true,
                    ordering: "Less",
                }
            ))
            .is_err()
        );
        for end in [false, true] {
            replay(insert, suffix, Case::Walk { insert: true, end });
            replay(get("find_leaf"), suffix, Case::Walk { insert: false, end });
            replay(get("leaf_insert_at"), suffix, Case::LeafShift { end });
        }
        replay(get("kid"), suffix, Case::Kid);
        replay(get("leaf_count"), suffix, Case::LeafCount);
        for (child, name) in [(true, "child_slot"), (false, "leaf_pos")] {
            replay(
                get(name),
                suffix,
                Case::Scan {
                    child,
                    end: true,
                    present: false,
                    ordering: "Equal",
                },
            );
            replay(
                get(name),
                suffix,
                Case::Scan {
                    child,
                    end: false,
                    present: false,
                    ordering: "Equal",
                },
            );
            for ordering in ["Less", "Equal", "Greater"] {
                replay(
                    get(name),
                    suffix,
                    Case::Scan {
                        child,
                        end: false,
                        present: true,
                        ordering,
                    },
                );
            }
        }
        for (empty, end, present) in [
            (true, true, false),
            (false, true, false),
            (false, false, false),
            (false, false, true),
        ] {
            for ordering in ["Less", "Equal", "Greater"] {
                replay(
                    get("position"),
                    suffix,
                    Case::Position {
                        empty,
                        end,
                        present,
                        ordering,
                    },
                );
            }
        }
        checked += 1;
    }
    assert!(checked > 0, "missing package BTree specialization");
}
