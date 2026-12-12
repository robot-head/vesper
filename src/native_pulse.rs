//! Native fork/join for the standard Pulse scope. Each worker has its
//! own codegen frame. The caller holds both captures and both result
//! places until the worker pool's acquire join.
use super::*;
use crate::ir::Op;

use crate::atomics::{PULSE_CHILDREN, pulse_pair};
const POINTER_BYTES: i32 = 8;

fn has_callable(info: &NativeInfo) -> bool {
    !info.targets.is_empty() || info.fields.values().any(has_callable)
}

impl<M: Module> Codegen<'_, '_, M> {
    fn pulse_child(&self, value: ir::Value) -> Option<NativeClosure> {
        let info = self.info(value);
        let tag = info.targets.first()?.checked_sub(1)?;
        let closure = self.closures.get(tag)?;
        let ClosureTarget::Body {
            name,
            params,
            result,
        } = &closure.target
        else {
            return None;
        };
        let graph = self.program.functions.get(name)?;
        if info.targets.len() != 1
            || !params.is_empty()
            || !closure.capabilities.is_empty()
            || !graph.effects.instances.is_empty()
            || graph.effects.tail.is_some()
            || crate::source_analysis::contains_function(self.world, result)
            || crate::atomics::thread_affine(self.world, name, result)
        {
            return None;
        }
        // Function tags, continuations and per-thread allocation handles
        // cannot be reinterpreted in a worker's frame.
        for (_, ty, _, info) in &closure.captures {
            if crate::source_analysis::contains_function(self.world, ty)
                || has_callable(info)
                || crate::atomics::thread_affine(self.world, name, ty)
            {
                return None;
            }
        }
        for i in graph.blocks.iter().flat_map(|b| &b.instructions) {
            match &i.op {
                Op::Closure { .. } | Op::Handle { .. } | Op::Indirect { .. } => return None,
                Op::Call { callee, .. }
                    if crate::atomics::thread_affine(self.world, callee, &i.ty) =>
                {
                    return None;
                }
                _ => {}
            }
        }
        Some(closure.clone())
    }

    pub(super) fn pulse_scope(
        &mut self,
        f: &Function,
        values: &[ir::Value],
        layout: &Layout,
        into: Option<ir::Value>,
    ) -> Result<Option<ir::Value>, String> {
        if !pulse_pair(f) || self.session.is_some() {
            return Ok(None);
        }
        let [left, right] = values else {
            return Ok(None);
        };
        let (Some(left), Some(right)) = (self.pulse_child(*left), self.pulse_child(*right)) else {
            return Ok(None);
        };
        let children = [left, right];
        let LayoutKind::Product(fields) = &layout.kind else {
            return Err("Pulse result is not a pair".into());
        };
        let output = self.alloc(layout.size);
        // Each payload word points into the caller's frame. Scalars spill
        // once, including wide integers. Aggregate borrows keep their address.
        let mut pointers = vec![output];
        for child in &children {
            for (_, ty, home, _) in &child.captures {
                let pointer = match *home {
                    CaptureHome::Slot(slot) => self.control_stack_addr(slot, 0),
                    CaptureHome::Borrowed(address) => self.b.use_var(address),
                    CaptureHome::Word(var) => {
                        let value = self.b.use_var(var);
                        let capture = Layout::of(self.world, ty)?;
                        if capture.aggregate() {
                            value
                        } else {
                            let ptr = self.alloc(capture.size);
                            self.store(ptr, value, ty)?;
                            ptr
                        }
                    }
                };
                pointers.push(pointer);
            }
        }
        let bytes = i32::try_from(pointers.len())
            .ok()
            .and_then(|n| n.checked_mul(POINTER_BYTES))
            .ok_or("Pulse capture frame too large")?;
        let frame = self.alloc(bytes as u32);
        for (offset, ptr) in (0..bytes).step_by(POINTER_BYTES as usize).zip(pointers) {
            self.b.ins().store(ir::MemFlags::new(), ptr, frame, offset);
        }
        let word = AbiParam::new(types::I64);
        let mut ctx = self.m.make_context();
        ctx.func.signature = self.m.make_signature();
        ctx.func.signature.params.extend([word, word]);
        ctx.func.signature.returns.push(word);
        let id = self
            .m
            .declare_anonymous_function(&ctx.func.signature)
            .map_err(|e| e.to_string())?;
        let mut fb = FunctionBuilderContext::new();
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fb);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let data = b.block_params(entry)[0];
        let index = b.block_params(entry)[1];
        let dest = b.ins().load(types::I64, ir::MemFlags::new(), data, 0);
        let blocks = [b.create_block(), b.create_block()];
        b.ins().brif(index, blocks[1], &[], blocks[0], &[]);
        let mut worker = Codegen::new(
            b,
            self.m,
            self.world,
            self.ids,
            self.program,
            self.denorm,
            self.source_locations,
            self.operands_only,
            self.abi,
        );
        let mut offset = POINTER_BYTES;
        for ((block, mut child), field) in blocks.into_iter().zip(children).zip(fields) {
            worker.b.switch_to_block(block);
            for (_, ty, home, _) in &mut child.captures {
                let ptr = worker
                    .b
                    .ins()
                    .load(types::I64, ir::MemFlags::new(), data, offset);
                offset += POINTER_BYTES;
                if matches!(*home, CaptureHome::Borrowed(_)) {
                    let addr = worker.b.declare_var(worker.b.func.dfg.value_type(ptr));
                    worker.b.def_var(addr, ptr);
                    *home = CaptureHome::Borrowed(addr);
                    continue;
                }
                let value = worker.load(ptr, ty)?;
                let var = worker.b.declare_var(worker.b.func.dfg.value_type(value));
                worker.b.def_var(var, value);
                *home = CaptureHome::Word(var);
            }
            let ClosureTarget::Body { name, params, .. } = &child.target else {
                unreachable!()
            };
            let result = worker.invoke_closure_body(&child, name, params, &[])?;
            let slot = worker.b.ins().iadd_imm(dest, i64::from(field.offset));
            worker.store(slot, result, &field.ty)?;
            let done = worker.zero();
            worker.b.ins().return_(&[done]);
        }
        worker.b.seal_all_blocks();
        worker.b.finalize();
        self.m
            .define_function(id, &mut ctx)
            .map_err(|e| e.to_string())?;
        let fun = self.m.declare_func_in_func(id, self.b.func);
        let pointer = self.b.ins().func_addr(types::I64, fun);
        let count = self.b.ins().iconst(types::I64, PULSE_CHILDREN as i64);
        let mut sig = self.m.make_signature();
        sig.params.extend([word, word, word]);
        sig.returns.push(word);
        let runtime = self
            .m
            .declare_function("vesper_parallel_for", Linkage::Import, &sig)
            .map_err(|e| e.to_string())?;
        let runtime = self.m.declare_func_in_func(runtime, self.b.func);
        self.b.ins().call(runtime, &[pointer, frame, count]);
        if let Some(target) = into {
            self.copy_bytes(output, target, layout.size);
            Ok(Some(target))
        } else {
            Ok(Some(output))
        }
    }
}
