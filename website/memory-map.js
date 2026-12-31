// The virtual memory of a traced program: where each value sits, byte by byte,
// at each step. Sizes follow `vesper doc` (see layout-explorer.js) and pack
// `ChunkSeq` elements at their own widths. Addresses are a model: the compiled
// program keeps many values in registers and places the rest its own way.
import {
  CACHE_LINE_BYTES, PACKED_ELEMENT_BYTES, VIEW_BYTES, WIDE_BYTES, WIDE_SCALARS, WORD_BYTES,
  computeStructLayout, sentinelTypes, splitTopLevel, typeBytes,
} from './layout-explorer.js';

// The stack grows down from here; the heap and each arena grow up from theirs.
export const STACK_TOP = 0x7ffd_0000;
export const HEAP_BASE = 0x5000_0000;
export const ARENA_BASE = 0x6000_0000;
const ARENA_SPACING = 0x0100_0000;
// Frames and heap allocations start on these boundaries.
const ALLOC_ALIGN = 16;

// The type each kind of heap handle points at.
const HANDLE_NAMES = {
  box: 'Box', seq: 'ChunkSeq', append_buffer: 'AppendBuffer', atomic: 'Atomic', shared: 'Shared', hole: 'Hole', reuse_slot: 'ReuseSlot',
};

const alignUp = (value, to) => Math.ceil(value / to) * to;

export const hexAddress = address => `0x${address.toString(16).padStart(8, '0')}`;

export function layoutContext(declarations, source = '') {
  const decls = declarations || {};
  return {
    decls,
    source,
    structs: new Map((decls.structs || []).map(s => [s.name, s])),
    enums: new Map((decls.enums || []).map(e => [e.name, e])),
    sentinels: new Map(sentinelTypes(source).map(s => [s.name, s])),
  };
}

function one(size, kind, type, text, extra = {}) {
  return { size, parts: size ? [{ offset: 0, size, path: '', kind, type, text, ...extra }] : [] };
}

function shifted(layout, offset, name) {
  return layout.parts.map(part => ({ ...part, offset: part.offset + offset, path: `${name}${part.path}` }));
}

// The layouts one after another, without padding.
function sequence(named) {
  let size = 0;
  const parts = [];
  for (const [name, layout] of named) {
    parts.push(...shifted(layout, size, name));
    size += layout.size;
  }
  return { size, parts };
}

function padded(layout, size, why) {
  if (size === null || size <= layout.size) return layout;
  const unused = { offset: layout.size, size: size - layout.size, path: '', kind: 'unused', type: '', text: why };
  return { size, parts: [...layout.parts, unused] };
}

function declaredTypes(ty) {
  const named = /^(\w+)\s*\[(.*)\]$/.exec(ty);
  return named ? { name: named[1], args: splitTopLevel(named[2]) } : { name: ty, args: [] };
}

function elementTypes(ty, count) {
  const array = /^\[(.+);\s*\w+\s*\]$/.exec(ty);
  if (array) return Array(count).fill(array[1].trim());
  if (ty.startsWith('(') && ty.endsWith(')')) return splitTopLevel(ty.slice(1, -1));
  return [];
}

function scalarLayout(shape, ty) {
  const type = ty || shape.ty || shape.tag;
  return one(WIDE_SCALARS.has(type) ? WIDE_BYTES : WORD_BYTES, 'value', type, shape.text);
}

function structLayout(shape, ty, ctx) {
  const decl = ctx.structs.get(shape.name);
  const values = new Map(shape.fields);
  const layout = decl && computeStructLayout(decl, ctx.source, ctx.decls);
  if (!layout || layout.totalSize === null) {
    const types = new Map((decl?.fields || []).map(f => [f.name, f.ty]));
    return sequence(shape.fields.map(([name, value]) => [`.${name}`, layoutShape(value, types.get(name), ctx)]));
  }
  const parts = [];
  let end = 0;
  for (const field of layout.fields) {
    if (field.isGhost || !field.size) continue;
    const value = values.get(field.name);
    const inner = value && layoutShape(value, field.ty, ctx);
    // A `wire struct` packs a field narrower than the word its value takes.
    const sub = inner?.size === field.size
      ? inner
      : one(field.size, inner?.parts[0]?.kind || 'value', field.ty, inner?.parts[0]?.text ?? '', { target: inner?.parts[0]?.target });
    parts.push(...shifted(sub, field.offset, `.${field.name}`));
    end = field.offset + field.size;
  }
  return padded({ size: end, parts }, layout.totalSize, 'padding');
}

function enumSize(shape, ty, ctx) {
  const declared = typeBytes(shape.name, ctx.decls, ctx.source);
  if (declared !== null) return declared;
  const { name, args } = declaredTypes(ty);
  if ((name !== 'Option' && name !== 'Result') || !args.length) return null;
  const sizes = args.map(arg => typeBytes(arg, ctx.decls, ctx.source));
  return sizes.includes(null) ? null : WORD_BYTES + Math.max(...sizes);
}

function enumLayout(shape, ty, ctx) {
  const decl = ctx.enums.get(shape.name);
  const { name, args } = declaredTypes(ty);
  const sentinel = name === 'Option' ? ctx.sentinels.get(args[0]) : null;
  if (sentinel) {
    const payload = shape.fields[0]?.[1];
    return payload
      ? one(sentinel.bytes, 'value', ty, `Some(${payload.text ?? '\u2026'}), no tag`)
      : one(sentinel.bytes, 'tag', ty, 'None, a niche value');
  }
  const variant = decl?.variants.find(v => v.name === shape.variant);
  const payloadTypes = variant ? variant.fields.map(f => f.ty)
    : name === 'Option' ? args
      : name === 'Result' ? [args[shape.variant === 'Err' ? 1 : 0]] : [];
  const tag = one(WORD_BYTES, 'tag', shape.name, shape.variant);
  const fields = shape.fields.map(([field, value], i) => (
    [`.${shape.variant}.${field}`, layoutShape(value, payloadTypes[i], ctx)]
  ));
  return padded(sequence([['', tag], ...fields]), enumSize(shape, ty, ctx), `unused by ${shape.variant}`);
}

function listLayout(shape, ty, ctx) {
  const types = elementTypes(ty, shape.items.length);
  const layout = sequence(shape.items.map((item, i) => [`[${i}]`, layoutShape(item, types[i], ctx)]));
  const more = shape.length - shape.items.length;
  if (!more) return layout;
  const stride = layout.size / shape.items.length;
  return padded(layout, layout.size + more * stride, `${more} more elements`);
}

// The bytes of a value of declared type `ty`: its size and its parts.
export function layoutShape(shape, ty, ctx) {
  const type = (ty || '').replace(/^ghost\s+/, '').trim();
  switch (shape.tag) {
    case 'unit':
    case 'ghost':
      return { size: 0, parts: [] };
    case 'uninit':
      return one(typeBytes(type, ctx.decls, ctx.source) ?? WORD_BYTES, 'unused', type, 'not yet written');
    case 'struct': return structLayout(shape, type, ctx);
    case 'enum': return enumLayout(shape, type, ctx);
    case 'tuple':
    case 'array': return listLayout(shape, type, ctx);
    case 'int':
    case 'float':
    case 'bool':
    case 'char': return scalarLayout(shape, type);
    case 'str': return one(VIEW_BYTES, 'pointer', type || 'Str', shape.text);
    case 'slice':
      return one(VIEW_BYTES, 'pointer', type || 'Slice', `[${shape.start}..${shape.end}]`,
        shape.heapId === null ? {} : { target: { heapId: shape.heapId, element: shape.start } });
    case 'region_handle':
    case 'region_token':
      return one(WORD_BYTES, 'pointer', type || (shape.tag === 'region_token' ? 'Region' : 'arena reference'), 'into the arena',
        { target: { regionId: shape.regionId, offset: shape.offset ?? 0 } });
    default:
      if (shape.heapId !== undefined) {
        const name = HANDLE_NAMES[shape.tag] || shape.tag;
        return one(WORD_BYTES, 'pointer', type || name, `to ${name}#${shape.heapId}`, { target: { heapId: shape.heapId } });
      }
      return one(WORD_BYTES, shape.tag === 'deep' ? 'value' : 'pointer', type || shape.tag, shape.text ?? 'function');
  }
}

function isExclusive(mode) {
  return mode === 'inout' || mode === 'out';
}

function bindingLayout(binding, ctx) {
  if (binding.status === 'uninit') return layoutShape({ tag: 'uninit' }, binding.ty, ctx);
  // An `inout` or `out` parameter is a reference to the caller's place.
  if (binding.borrowed && isExclusive(binding.passMode)) {
    return one(WORD_BYTES, 'pointer', `${binding.passMode} ${binding.ty}`, `to the caller\u2019s ${binding.tree.display}`);
  }
  return layoutShape(binding.shape, binding.ty, ctx);
}

function elementStride(cell, ctx) {
  const first = cell.shapes?.[0];
  if (!first) return WORD_BYTES;
  const type = first.tag === 'bool' ? 'bool' : first.ty;
  return PACKED_ELEMENT_BYTES[type] ?? layoutShape(first, type, ctx).size;
}

function cellLayout(cell, ctx) {
  if (!cell.shapes) return layoutShape(cell.shape, '', ctx);
  const stride = elementStride(cell, ctx);
  const parts = [];
  cell.shapes.forEach((shape, i) => {
    const type = shape.tag === 'bool' ? 'bool' : shape.ty;
    const item = layoutShape(shape, type, ctx);
    const sub = item.size === stride ? item : one(stride, item.parts[0]?.kind || 'value', type || shape.tag, shape.text ?? '');
    parts.push(...shifted(sub, i * stride, `[${i}]`).map(part => ({ ...part, element: i })));
  });
  const drawn = cell.shapes.length * stride;
  const length = cell.len * stride;
  if (length > drawn) {
    parts.push({ offset: drawn, size: length - drawn, path: '', kind: 'unused', type: '', text: `${cell.len - cell.shapes.length} more elements` });
  }
  const size = Math.max(cell.len, cell.cap) * stride;
  if (size > length) {
    parts.push({ offset: length, size: size - length, path: '', kind: 'spare', type: '', text: 'spare capacity' });
  }
  return { size, parts, stride };
}

// Fixes where everything goes for the whole run, so that stepping never moves a
// value: each function has one frame layout, and each allocation one address.
export function planMemory(trace, source = '') {
  const ctx = layoutContext(trace.declarations, source);
  const slots = new Map();
  const heapSizes = new Map();
  for (const step of trace.steps) {
    for (const frame of step.frames) {
      const sizes = slots.get(frame.name) || new Map();
      slots.set(frame.name, sizes);
      for (const binding of frame.bindings) {
        const size = bindingLayout(binding, ctx).size;
        sizes.set(binding.name, Math.max(size, sizes.get(binding.name) ?? 0));
      }
    }
    for (const cell of step.heap) {
      heapSizes.set(cell.id, Math.max(cellLayout(cell, ctx).size, heapSizes.get(cell.id) ?? 0));
    }
  }

  const frames = new Map();
  for (const [name, sizes] of slots) {
    let end = 0;
    const offsets = new Map();
    for (const [binding, size] of sizes) {
      offsets.set(binding, end);
      end += alignUp(size, WORD_BYTES);
    }
    frames.set(name, { offsets, size: alignUp(end, ALLOC_ALIGN) });
  }

  const heap = new Map();
  let next = HEAP_BASE;
  for (const [id, size] of heapSizes) {
    heap.set(id, { address: next, size });
    next += alignUp(Math.max(size, 1), ALLOC_ALIGN);
  }
  return { trace, ctx, frames, heap };
}

function borrowOf(locks, path) {
  if (!locks) return null;
  const field = path.replace(/^\./, '');
  const held = Object.entries(locks).filter(([key]) => (
    key === '(self)' || field === key || field.startsWith(`${key}.`) || field.startsWith(`${key}[`)
  )).map(([, mode]) => mode);
  if (!held.length) return null;
  return held.some(isExclusive) ? 'write' : 'read';
}

function stackSegment(plan, step) {
  const objects = [];
  const frames = [];
  let base = STACK_TOP;
  step.frames.forEach((frame, depth) => {
    const layout = plan.frames.get(frame.name);
    base -= layout.size;
    frames.push({ name: frame.name, address: base, size: layout.size, line: frame.line });
    for (const binding of frame.bindings) {
      const bytes = bindingLayout(binding, plan.ctx);
      objects.push({
        key: `s${depth}:${frame.name}:${binding.name}`,
        address: base + layout.offsets.get(binding.name),
        size: bytes.size,
        name: binding.name,
        owner: `${frame.name}()`,
        type: binding.ty || bytes.parts[0]?.type || binding.shape.tag,
        status: binding.status === 'moved' ? 'moved' : 'live',
        value: binding.status === 'moved' ? 'consumed'
          : binding.shape.tag === 'region_token' ? 'the arena\u2019s capability' : binding.tree.display,
        note: binding.passMode && binding.passMode !== 'val' ? `passed ${binding.passMode}` : '',
        parts: bytes.parts.map(part => ({ ...part, borrow: borrowOf(binding.locks, part.path) })),
      });
    }
  });
  return { id: 'stack', kind: 'stack', title: 'Stack', frames, objects };
}

function heapSegment(plan, step) {
  const objects = step.heap.map(cell => {
    const bytes = cellLayout(cell, plan.ctx);
    const slices = cell.slices || [];
    return {
      key: `h${cell.id}`,
      address: plan.heap.get(cell.id).address,
      size: bytes.size,
      name: cell.label,
      owner: 'heap',
      type: cell.kind,
      status: cell.alive ? 'live' : 'freed',
      value: cell.value ?? `len ${cell.len}, capacity ${cell.cap}`,
      note: bytes.stride ? `${cell.note || ''}${cell.note ? ' \u00b7 ' : ''}${bytes.stride} B per element` : cell.note,
      parts: bytes.parts.map(part => {
        const held = slices.filter(s => part.element >= s.start && part.element < s.end).map(s => s.mode);
        const borrow = !held.length ? null : held.some(isExclusive) ? 'write' : 'read';
        return { ...part, borrow };
      }),
    };
  });
  return { id: 'heap', kind: 'heap', title: 'Heap', objects };
}

export const arenaAddress = regionId => ARENA_BASE + (regionId - 1) * ARENA_SPACING;

function arenaSegment(plan, region) {
  const base = arenaAddress(region.id);
  // After a rewind a later slot takes over the bytes of an earlier one.
  const overwritten = (slot, i) => region.slots.slice(i + 1).some(later => (
    later.offset < slot.offset + slot.size && slot.offset < later.offset + later.size
  ));
  const objects = region.slots.filter((slot, i) => !overwritten(slot, i)).map(slot => {
    const bytes = layoutShape(slot.shape, '', plan.ctx);
    // The arena reserves the slot's size, which is what the next one starts after.
    const parts = bytes.size === slot.size
      ? bytes.parts
      : one(slot.size, 'value', slot.kind, slot.value).parts;
    return {
      key: `a${region.id}:${slot.slotId}:${slot.offset}`,
      address: base + slot.offset,
      size: slot.size,
      name: `#${slot.slotId}`,
      owner: `region ${region.name}`,
      type: slot.kind,
      status: slot.status === 'live' ? 'live' : 'freed',
      value: slot.value,
      note: slot.status === 'live' ? '' : slot.status,
      parts,
    };
  });
  return {
    id: `arena${region.id}`, kind: 'arena', title: `Arena ${region.name}`, objects,
    address: base, capacity: region.capacity, used: region.used, peak: region.peak,
    checkpoints: region.checkpoints.map(c => ({ ...c, address: base + c.offset })),
  };
}

function segmentsAt(plan, index) {
  const step = plan.trace.steps[index];
  return [
    stackSegment(plan, step),
    heapSegment(plan, step),
    ...step.regions.map(region => arenaSegment(plan, region)),
  ];
}

const signature = part => `${part.offset}:${part.size}:${part.kind}:${part.text}`;

// The memory at step `index`, with the parts that the step wrote marked.
export function memoryAt(plan, index) {
  const segments = segmentsAt(plan, index);
  if (index === 0) return segments;
  const before = new Map();
  for (const segment of segmentsAt(plan, index - 1)) {
    for (const object of segment.objects) before.set(object.key, new Set(object.parts.map(signature)));
  }
  for (const segment of segments) {
    for (const object of segment.objects) {
      const seen = before.get(object.key);
      object.parts = object.parts.map(part => ({ ...part, changed: !seen?.has(signature(part)) }));
    }
  }
  return segments;
}

// The cache lines that hold the objects, each with the pieces of parts in it.
export function cacheLines(objects) {
  const lines = new Map();
  for (const object of objects) {
    for (const part of object.parts) {
      let address = object.address + part.offset;
      const end = address + part.size;
      while (address < end) {
        const line = address - (address % CACHE_LINE_BYTES);
        const length = Math.min(end, line + CACHE_LINE_BYTES) - address;
        if (!lines.has(line)) lines.set(line, []);
        lines.get(line).push({ object, part, column: address - line, length, first: address === object.address + part.offset });
        address += length;
      }
    }
  }
  return [...lines].sort(([a], [b]) => a - b).map(([address, pieces]) => ({ address, pieces }));
}

// The cache lines that the object's bytes touch.
export function linesTouched(object) {
  if (!object.size) return 0;
  const last = object.address + object.size - 1;
  return Math.floor(last / CACHE_LINE_BYTES) - Math.floor(object.address / CACHE_LINE_BYTES) + 1;
}
