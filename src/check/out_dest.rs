use super::{Checker, Env, Place, World};
use crate::ast::{Expr, ExprKind, Literal, Mode, PARAM_INDEX_SELECTOR, Param, Pass, Span, Type};
use std::collections::BTreeMap;
use std::rc::Rc;
use vesper_core::out_tree::{FieldId, FieldSchema, Limits, OutInitTree};

pub(super) fn out_parameter(parameter: &Param) -> bool {
    parameter.pass == Pass::Out
        || parameter.projection_passes.contains(&Pass::Out)
        || parameter.ty.name() == PARAM_INDEX_SELECTOR
}

impl Checker<'_> {
    pub(super) fn check_out_dest(&mut self, span: Span) -> Type {
        self.error(OUT_ERROR, "out destinations are not supported yet", span);
        Type::Infer
    }
}

pub(super) const UNINIT: &str = "uninit";
/// Reserved IR storage constructor. Only the checked form of a typed
/// mutable declaration can create it. It never calls a user constructor.
pub(crate) const OUT_STORAGE: &str = "$out_storage";

pub(super) const OUT_ERROR: &str = "E1595";

// The descriptor of an out slice already exists. Its *elements* are
// write-only. An immutable binding identity is a valid cut even when
// the caller supplies its numeric value at run time.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Bound {
    Index(i128),
    Capture(String, Span),
    Length,
}

fn bound(e: &Expr, root: &str, env: &Env) -> Option<Bound> {
    match &e.kind {
        ExprKind::Literal(Literal::Int(n)) => Some(Bound::Index(*n)),
        ExprKind::Name(n) => {
            let b = env.bindings.get(n)?;
            (b.frozen || b.pass == Pass::In).then(|| Bound::Capture(n.clone(), b.span.clone()))
        }
        ExprKind::Call { callee, args, .. }
            if args.is_empty()
                && matches!(&callee.kind,ExprKind::Field(base,m)
            if m=="len" && matches!(&base.kind,ExprKind::Name(n) if n==root)) =>
        {
            Some(Bound::Length)
        }
        _ => None,
    }
}

/// An argument can return before the call, and the call itself can abort.
/// Only its normal continuation owns the newly initialized destinations.
pub(super) struct Initialized<'a> {
    pub(super) intervals: Vec<&'a Expr>,
    pub(super) places: Vec<(Place, Span)>,
}

impl Initialized<'_> {
    pub(super) fn commit(self, checker: &mut Checker<'_>, env: &mut Env) {
        for interval in self.intervals {
            checker.init_interval(env, interval);
        }
        for (destination, site) in self.places {
            checker.init_out(env, &destination, &site);
        }
    }
}

/// Branches share the fixed field layout, but fork initialization state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Slot {
    schema: Rc<FieldSchema>,
    tree: OutInitTree,
    pub(super) local: bool,
    interval: Option<(Bound, Bound)>,
}

impl Slot {
    pub(super) fn complete(&self) -> bool {
        self.tree.is_complete(&self.schema)
    }
    pub(super) fn join(&self, other: &Self) -> Option<Self> {
        if self.interval != other.interval {
            return None;
        }
        Some(Self {
            interval: self.interval.clone(),
            schema: self.schema.clone(),
            local: self.local,
            tree: self.tree.join(&other.tree, &self.schema).ok()?,
        })
    }
}

impl Checker<'_> {
    fn out_schema(&self, ty: &Type, depth: usize, remaining: &mut usize) -> Option<FieldSchema> {
        if depth > Limits::default().max_depth {
            return None;
        }
        *remaining = remaining.checked_sub(1)?;
        let fields = self
            .world
            .adts
            .get(ty.name())
            .filter(|a| !a.is_enum)
            .and_then(|a| a.variants.first())
            .map(|v| &v.fields);
        let Some(fields) = fields.filter(|fs| !fs.is_empty()) else {
            return Some(FieldSchema::Leaf {
                mode: self.mode(ty),
            });
        };
        let mut result = BTreeMap::new();
        for (i, field) in fields.iter().enumerate() {
            let child = self.world.field(ty, std::slice::from_ref(&field.name))?;
            let id = FieldId(u16::try_from(i).ok()?);
            result.insert(id, self.out_schema(&child, depth + 1, remaining)?);
        }
        Some(FieldSchema::Struct(result))
    }

    pub(super) fn out_slot(&mut self, p: &Param) -> Option<Box<Slot>> {
        if p.pass != Pass::Out {
            return None;
        }
        self.destination_slot(&p.ty, p.span.clone(), false)
    }

    pub(super) fn destination_slot(
        &mut self,
        ty: &Type,
        span: Span,
        local: bool,
    ) -> Option<Box<Slot>> {
        if local && crate::seq::is_slice_type(ty) {
            self.error(OUT_ERROR, "a slice destination needs backing storage", span);
            return None;
        }
        let mut remaining = Limits::default().max_nodes;
        let Some(schema) = self.out_schema(ty, 0, &mut remaining) else {
            self.error(
                OUT_ERROR,
                "out destination exceeds field layout limits",
                span,
            );
            return None;
        };
        Some(Box::new(Slot {
            schema: Rc::new(schema),
            tree: OutInitTree::new(),
            interval: None,
            local,
        }))
    }

    fn out_path(&self, mut ty: Type, place: &Place) -> Option<Vec<FieldId>> {
        let mut ids = Vec::with_capacity(place.path.len());
        for name in &place.path {
            let adt = self.world.adts.get(ty.name())?;
            let index = adt
                .variants
                .first()?
                .fields
                .iter()
                .position(|f| f.name == *name)?;
            ids.push(FieldId(u16::try_from(index).ok()?));
            ty = self.world.field(&ty, std::slice::from_ref(name))?;
        }
        Some(ids)
    }

    // A split is discharged only when the two subcalls cover [0,len).
    // Evaluate their arguments (and check bounds) before committing them.
    pub(super) fn init_interval(&mut self, env: &mut Env, expr: &Expr) {
        let Some((base, lo, hi)) = crate::seq::interval(expr) else {
            return;
        };
        let Some(p) = Place::from_expr(base) else {
            return;
        };
        if !env
            .bindings
            .get(&p.root)
            .is_some_and(|b| b.slot.is_some() && crate::seq::is_slice_type(&b.ty))
        {
            return;
        }
        let Some((mut start, mut end)) = bound(lo, &p.root, env).zip(bound(hi, &p.root, env))
        else {
            self.error(
                OUT_ERROR,
                "out slice needs stable interval bounds",
                expr.span.clone(),
            );
            return;
        };
        let slot = env.binding_mut(&p.root).unwrap().slot.as_mut().unwrap();
        if slot.complete() {
            self.error(
                OUT_ERROR,
                "out slice is already initialized",
                expr.span.clone(),
            );
            return;
        }
        if let Some((a, b)) = slot.interval.take() {
            if b == start {
                start = a;
            } else if end == a {
                end = b;
            } else {
                self.error(
                    OUT_ERROR,
                    "out slice writes must cover adjacent intervals",
                    expr.span.clone(),
                );
                return;
            }
        }
        if start == Bound::Index(0) && end == Bound::Length {
            self.init_out(env, &p, &expr.span);
        } else {
            slot.interval = Some((start, end));
        }
    }

    /// Only commit the write after evaluating the RHS. An effect during
    /// evaluation still sees the previous initialization state.
    pub(super) fn init_out(&mut self, env: &mut Env, place: &Place, span: &Span) -> bool {
        let Some(binding) = env.bindings.get(&place.root).filter(|b| b.slot.is_some()) else {
            return false;
        };
        if self.dead != 0 {
            return true;
        }
        let Some(path) = self.out_path(binding.ty.clone(), place) else {
            self.error(OUT_ERROR, "invalid out destination field", span.clone());
            return true;
        };
        let slot = env.binding_mut(&place.root).unwrap().slot.as_mut().unwrap();
        if slot.interval.is_some()
            || slot
                .tree
                .initialize_path(&path, &slot.schema, Limits::default())
                .is_err()
        {
            self.error(
                OUT_ERROR,
                format!(
                    "out destination '{}' is already initialized",
                    place.display()
                ),
                span.clone(),
            );
        } else if slot.local && slot.tree.is_complete(&slot.schema) {
            // Completion transfers ownership to the local. A parameter
            // remains write-only until control returns to its caller.
            env.binding_mut(&place.root).unwrap().slot = None;
        }
        true
    }

    pub(super) fn out_return(&mut self, env: &Env, span: &Span) {
        if self.dead != 0 {
            return;
        }
        for (name, b) in env.bindings.iter() {
            if let Some(slot) = &b.slot
                && !slot.tree.is_complete(&slot.schema)
            {
                self.error(
                    OUT_ERROR,
                    format!("out destination '{name}' is not fully initialized at return"),
                    span.clone(),
                );
                self.related(b.span.clone(), "write-only destination declared here");
            }
        }
    }

    // A nominally linear record can consist solely of copy fields. Once
    // it is complete, the record itself also carries a linear obligation.
    fn owns_linear_record(&self, ty: &Type, tree: &OutInitTree, schema: &FieldSchema) -> bool {
        if matches!(tree, OutInitTree::Uninit) {
            return false;
        }
        if (tree.is_complete(schema) || matches!(tree, OutInitTree::MaybeInit))
            && self.mode(ty) == Mode::Linear
        {
            return true;
        }
        let FieldSchema::Struct(fields) = schema else {
            return false;
        };
        let Some(variant) = self
            .world
            .adts
            .get(ty.name())
            .and_then(|a| a.variants.first())
        else {
            return false;
        };
        fields.iter().any(|(id, branch)| {
            let child = match tree {
                OutInitTree::Fields(rows) => match rows.get(id) {
                    Some(child) => child,
                    None => return false,
                },
                _ => tree,
            };
            let field = &variant.fields[usize::from(id.0)];
            self.world
                .field(ty, std::slice::from_ref(&field.name))
                .is_some_and(|inner| self.owns_linear_record(&inner, child, branch))
        })
    }

    pub(super) fn out_unwind(&mut self, env: &Env, span: &Span, catcher: Option<usize>) {
        for (name, b) in env.bindings.iter() {
            if let Some(slot) = &b.slot
                && !catcher.is_some_and(|i| self.handler_frames[i].outer.get(name) == Some(&b.span))
                && (slot.tree.check_unwind_safety(&slot.schema).is_err()
                    || self.owns_linear_record(&b.ty, &slot.tree, &slot.schema))
            {
                self.error(
                    "E0402",
                    format!("unwinding would discard a linear field of '{name}'"),
                    span.clone(),
                );
            }
        }
    }
}

/// After checking, a destination uses the exclusive place ABI. The caller
/// supplies storage and each assignment lowers to a store into that place.
pub(super) fn lower_destinations(world: &mut World) {
    for f in world.functions.values_mut() {
        for param in &mut f.params {
            if param.pass == Pass::Out {
                param.pass = Pass::Inout;
            }
        }
    }
}
