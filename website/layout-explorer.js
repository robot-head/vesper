// Interactive Vesper Scoped Arena (Region) Byte-Slab & Static Memory Layout Explorer.

export function el(tag, className, text) {
  const node = document.createElement(tag);
  if (className) node.className = className;
  if (text !== undefined && text !== null) node.textContent = text;
  return node;
}

export function pill(text, tone = "neutral") {
  return el("span", `dbg-pill dbg-pill-${tone}`, text);
}

export function meta(text) {
  return el("span", "dbg-meta", text);
}

function modeTone(mode) {
  if (mode === "linear") return "linear";
  if (mode === "copy") return "copy";
  if (mode === "affine") return "affine";
  if (mode === "ghost") return "ghost";
  return "neutral";
}

function passTone(pm) {
  if (pm === "inout" || pm === "out") return "amber";
  if (pm === "sink") return "linear";
  if (pm === "in") return "copy";
  if (pm === "proj") return "accent";
  return "neutral";
}

// Sizes follow `vesper doc` (packages/vesper-doc-engine/src/types.ves). Fields
// are laid out without padding, every scalar takes a word, and only a `wire
// struct` packs fields at their own widths.
export const WORD_BYTES = 8;
export const WIDE_BYTES = 16;
export const VIEW_BYTES = 24;
export const CACHE_LINE_BYTES = 64;

const WORD_SCALARS = new Set(['bool', 'u8', 'u16', 'u32', 'u64', 'usize', 'i8', 'i16', 'i32', 'i64', 'isize', 'f32', 'f64']);
export const WIDE_SCALARS = new Set(['u128', 'i128']);
const VIEW_TYPES = new Set(['Str', 'String', 'Slice']);
const HANDLE_TYPES = new Set(['ChunkSeq', 'TiledSeq', 'Atomic']);
const WIRE_CARRIER_BYTES = { u8: 1, i8: 1, usize: 8, isize: 8, WireFlag8: 1, WireTag16: 2 };
// `u16` to `i128`, in the machine's byte order or an explicit one.
const WIRE_INTEGER = /^[iu](16|32|64|128)(be|le)?$/;
const WIRE_POINTER = /^[iu]size$/;
const BITS_PER_BYTE = 8;

// The parts of `a, b, c` that no bracket encloses.
export function splitTopLevel(text) {
  const parts = [];
  let depth = 0;
  let from = 0;
  for (let i = 0; i < text.length; i++) {
    const c = text[i];
    if (c === '(' || c === '[' || c === '{') depth++;
    else if (c === ')' || c === ']' || c === '}') depth--;
    else if (c === ',' && depth === 0) {
      parts.push(text.slice(from, i));
      from = i + 1;
    }
  }
  parts.push(text.slice(from));
  return parts.map(p => p.trim()).filter(Boolean);
}

export function scalarBytes(name) {
  if (WIDE_SCALARS.has(name)) return WIDE_BYTES;
  return WORD_SCALARS.has(name) ? WORD_BYTES : null;
}

// The bytes each element takes in a `ChunkSeq` buffer when narrower than a word.
export const PACKED_ELEMENT_BYTES = { bool: 1, u8: 1, i8: 1, u16: 2, i16: 2, u32: 4, i32: 4, f32: 4 };

// The `@sentinel_packed` aliases of a program: an `Option` of one takes no tag.
export function sentinelTypes(source) {
  const pattern = /@sentinel_packed\s+type\s+(\w+)\s*=\s*\{\s*\w+\s*:\s*(\w+)\s*\|([^}]+)\}/g;
  return [...source.matchAll(pattern)].map(([, name, base, predicate]) => (
    { name, base, predicate: predicate.trim(), bytes: scalarBytes(base) ?? WORD_BYTES }
  ));
}

// The sum of the sizes, or null when one of them is not known.
function sumBytes(sizes) {
  return sizes.some(n => n === null) ? null : sizes.reduce((a, b) => a + b, 0);
}

function atLeastWord(bytes) {
  return bytes === null ? null : Math.max(bytes, WORD_BYTES);
}

function isWireStruct(name, source) {
  return new RegExp(`\\bwire\\s+(?:copy\\s+|linear\\s+|affine\\s+)?struct\\s+${name}\\b`).test(source);
}

// The bytes a field of type `ty` takes, or null when `vesper doc` has no size
// for it. `walk` holds the types being sized, so a type that contains itself
// has none, and the sizes already found, so each type is sized once.
export function typeBytes(ty, decls = {}, source = '', walk = newWalk()) {
  const clean = (ty || '').trim();
  if (/^fn\s*\(/.test(clean)) return WORD_BYTES;
  if (clean.startsWith('(') && clean.endsWith(')')) {
    return atLeastWord(sumBytes(splitTopLevel(clean.slice(1, -1)).map(part => typeBytes(part, decls, source, walk))));
  }
  const array = /^\[(.+);\s*(\d+)\s*\]$/.exec(clean);
  if (array) {
    const inner = typeBytes(array[1], decls, source, walk);
    return atLeastWord(inner === null ? null : inner * Number(array[2]));
  }
  const named = /^([A-Za-z_]\w*)\s*(\[.*\])?$/.exec(clean);
  if (!named) return null;
  const [, name, args] = named;
  if (VIEW_TYPES.has(name)) return VIEW_BYTES;
  if (HANDLE_TYPES.has(name)) return WORD_BYTES;
  if (args) return null;
  return scalarBytes(name) ?? namedBytes(name, decls, source, walk);
}

function newWalk() {
  return { path: new Set(), sizes: new Map() };
}

// The bytes of the struct, enum or alias `name`.
function namedBytes(name, decls, source, walk) {
  if (walk.sizes.has(name)) return walk.sizes.get(name);
  if (walk.path.has(name)) return null;
  walk.path.add(name);
  const size = declaredBytes(name, decls, source, walk);
  walk.path.delete(name);
  walk.sizes.set(name, size);
  return size;
}

function declaredBytes(name, decls, source, walk) {
  const struct = decls.structs?.find(s => s.name === name);
  if (struct) return structBytes(struct, decls, source, walk);
  const enumeration = decls.enums?.find(e => e.name === name);
  if (enumeration) return enumBytes(enumeration, decls, source, walk);
  const alias = decls.aliases?.find(a => a.name === name && !a.generics);
  if (!alias) return null;
  // A refined scalar `{ v: u64 | ... }` is stored as its base.
  const refined = /^\{\s*\w+\s*:\s*(\w+)\s*\|/.exec(alias.target);
  return scalarBytes(refined ? refined[1] : alias.target.trim());
}

// The bytes of a field of a `wire struct`.
function wireBytes(ty, decls, source, walk) {
  const clean = (ty || '').trim();
  if (Object.hasOwn(WIRE_CARRIER_BYTES, clean)) return WIRE_CARRIER_BYTES[clean];
  const integer = WIRE_INTEGER.exec(clean);
  if (integer) return Number(integer[1]) / BITS_PER_BYTE;
  const bytes = /^(?:ByteArray|ZeroPad)\[\s*(\d+)\s*\]$/.exec(clean);
  if (bytes) return Number(bytes[1]);
  const nested = decls.structs?.some(s => s.name === clean) && isWireStruct(clean, source);
  return nested ? namedBytes(clean, decls, source, walk) : null;
}

// A wire struct is aligned to its widest field in the machine's byte order.
// Fields in an explicit byte order need no alignment.
function wireAlignment(st, decls, source, found = new Map()) {
  if (found.has(st.name)) return found.get(st.name);
  found.set(st.name, 1);
  const align = Math.max(1, ...st.fields.filter(f => !isGhostField(f)).map(f => {
    const ty = (f.ty || '').trim();
    if (WIRE_POINTER.test(ty)) return WIRE_CARRIER_BYTES[ty];
    const integer = WIRE_INTEGER.exec(ty);
    if (integer) return integer[2] ? 1 : Number(integer[1]) / BITS_PER_BYTE;
    const nested = decls.structs?.find(s => s.name === ty);
    return nested && isWireStruct(ty, source) ? wireAlignment(nested, decls, source, found) : 1;
  }));
  found.set(st.name, align);
  return align;
}

function isGhostField(f) {
  return f.isGhost || (f.ty || '').startsWith('ghost ');
}

function fieldBytes(f, isWire, decls, source, walk) {
  if (isGhostField(f)) return 0;
  return isWire ? wireBytes(f.ty, decls, source, walk) : typeBytes(f.ty, decls, source, walk);
}

function structBytes(st, decls, source, walk) {
  if (st.generics) return null;
  const isWire = isWireStruct(st.name, source);
  const total = sumBytes(st.fields.map(f => fieldBytes(f, isWire, decls, source, walk)));
  return isWire ? total : atLeastWord(total);
}

// A tag word, then the largest variant. A value enum is its representation.
function enumBytes(en, decls, source, walk) {
  if (en.generics) return null;
  if (en.reprType) return scalarBytes(en.reprType);
  const variants = en.variants.map(v => sumBytes(v.fields.map(f => typeBytes(f.ty, decls, source, walk))));
  return variants.some(n => n === null) ? null : WORD_BYTES + Math.max(0, ...variants);
}

export function computeStructLayout(st, source = "", decls = {}) {
  const isWire = isWireStruct(st.name, source);
  const walk = newWalk();
  walk.path.add(st.name);
  let offset = 0;
  const fields = [];

  for (const f of st.fields) {
    const isGhost = isGhostField(f);
    const size = fieldBytes(f, isWire, decls, source, walk);
    fields.push({ name: f.name, ty: f.ty, offset, size, isGhost, lane: f.lane });
    offset = offset === null || size === null ? null : offset + size;
  }

  const totalSize = st.generics ? null : (isWire ? offset : atLeastWord(offset));

  return {
    name: st.name,
    mode: st.mode,
    tiled: st.tiled,
    isWire,
    fields,
    totalSize,
    align: isWire ? wireAlignment(st, decls, source) : WORD_BYTES,
    perCacheLine: totalSize ? Math.floor(CACHE_LINE_BYTES / totalSize) : null,
  };
}

// The size line shown beside a struct.
export function describeLayout(layout) {
  if (layout.totalSize === null) return 'size not known';
  return `${layout.totalSize} B \u00b7 align ${layout.align} B \u00b7 ${layout.perCacheLine} / ${CACHE_LINE_BYTES} B L1`;
}

export function renderArenaByteSlab(region) {
  const wrap = el("div", "le-arena-slab-wrap");
  const cap = Math.max(1, region.capacity || 64);
  const used = region.used || 0;
  const peak = region.peak || used;

  const ruler = el("div", "le-arena-ruler");
  ruler.append(
    el("span", "", "0x00"),
    el("span", "", `+0x${used.toString(16).toUpperCase()} \u00b7 ${used} B`),
    el("span", "", `peak ${peak} / ${cap} B`),
  );
  wrap.append(ruler);

  const track = el("div", "le-arena-track");

  for (let cl = 64; cl < cap; cl += 64) {
    const tick = el("span", "le-cl-tick");
    tick.style.left = `${(cl / cap) * 100}%`;
    tick.title = `64 B L1 cache-line boundary (+0x${cl.toString(16).toUpperCase()})`;
    track.append(tick);
  }

  for (const s of (region.slots || [])) {
    const block = el("div", `le-arena-block is-${s.status}`);
    const leftPct = Math.min(99, (s.offset / cap) * 100);
    const widthPct = Math.max(2, Math.min(100 - leftPct, (s.size / cap) * 100));
    block.style.left = `${leftPct}%`;
    block.style.width = `${widthPct}%`;
    block.title = `Slot #${s.slotId} (${s.kind}): +0x${s.offset.toString(16).toUpperCase()}..${(s.offset + s.size).toString(16).toUpperCase()} (${s.size} B, ${s.status}) = ${s.value}`;
    if (widthPct >= 18) {
      block.append(el("span", "le-block-lbl", `#${s.slotId} \u00b7 ${s.size}B`));
    }
    track.append(block);
  }

  for (const cp of (region.checkpoints || [])) {
    const pin = el("span", `dbg-cp-pin is-${cp.status}`);
    pin.style.left = `${Math.min(99, (cp.offset / cap) * 100)}%`;
    pin.title = `Watermark #${cp.cpId} @ +0x${cp.offset.toString(16).toUpperCase()} (${cp.offset} B \u00b7 ${cp.status})`;
    track.append(pin);
  }

  const cursor = el("span", "le-bump-cursor");
  cursor.style.left = `${Math.min(100, (used / cap) * 100)}%`;
  cursor.title = `O(1) bump cursor @ ${used} B`;
  track.append(cursor);

  wrap.append(track);
  return wrap;
}

export function renderStructByteBar(layout) {
  const wrap = el("div", "le-byte-bar-wrap");
  if (layout.totalSize === null) return wrap;
  const total = Math.max(1, layout.totalSize);
  const bar = el("div", "le-byte-bar");
  const minVisualFlex = total * 0.085;
  let stepIdx = 0;

  for (const f of layout.fields) {
    if (f.isGhost) continue;
    const toneCls = f.lane === "hot" ? "tone-hot" : (stepIdx++ % 2 === 0 ? "tone-even" : "tone-odd");
    const seg = el("div", `le-byte-seg ${toneCls}`);
    seg.style.flex = String(Math.max(f.size, minVisualFlex));
    seg.title = `${f.name}: ${f.ty} @ +${f.offset} B (${f.size} B)`;
    seg.append(el("span", "le-seg-name", f.name));
    if (f.size / total >= 0.14) {
      seg.append(el("small", "le-seg-off", `+${f.offset} (${f.size}B)`));
    }
    bar.append(seg);
  }
  if (layout.totalSize === 0) {
    const zst = el("div", "le-byte-seg is-ghost", "0 B (zero-sized / erased)");
    zst.style.flex = "1";
    bar.append(zst);
  }

  wrap.append(bar);
  if (layout.tiled) {
    const hotCols = layout.fields.filter(f => f.lane === "hot").map(f => f.name);
    const coldCols = layout.fields.filter(f => f.lane === "cold").map(f => f.name);
    const note = el("div", "le-tiled-note",
      `tiled(${layout.tiled}) AoSoA: groups ${layout.tiled} contiguous [${hotCols.join(", ") || "hot"}] lanes per SIMD tile; cold [${coldCols.join(", ") || "meta"}] stored out-of-band`);
    wrap.append(note);
  }
  return wrap;
}

// One cache line of values of a type, each drawn by its parts, under `label`.
function renderTypeLine(label, size, parts) {
  const row = el("div", "le-pack-row");
  const count = Math.max(1, Math.floor(CACHE_LINE_BYTES / size));
  const left = CACHE_LINE_BYTES - count * size;
  const caption = el("div", "le-pack-label");
  caption.append(el("code", "dbg-field-name", label), meta(size > CACHE_LINE_BYTES
    ? `${size} B each \u00b7 spans ${Math.ceil(size / CACHE_LINE_BYTES)} cache lines`
    : `${size} B each \u00b7 ${count} per line${left ? `, ${left} B left over` : ""}`));
  const line = el("div", "le-pack-line");
  line.style.setProperty("--cache-line-bytes", CACHE_LINE_BYTES);
  line.setAttribute("role", "img");
  line.setAttribute("aria-label", `${label}: ${caption.lastChild.textContent}`);
  for (let i = 0; i < count; i++) {
    let room = CACHE_LINE_BYTES - i * size;
    for (const part of parts) {
      const span = Math.min(part.size, room);
      if (span <= 0) continue;
      room -= span;
      const cell = el("span", `le-pack-elem is-${part.kind} is-instance-${i % 2}`, part.name);
      cell.style.gridColumn = `span ${span}`;
      cell.title = `value ${i} \u00b7 ${part.name} (${part.size} B)`;
      line.append(cell);
    }
  }
  row.append(caption, line);
  return row;
}

function structLine(layout) {
  if (!layout.totalSize) return null;
  const parts = layout.fields.filter(f => !f.isGhost && f.size).map(f => ({ name: f.name, size: f.size, kind: "value" }));
  const end = parts.reduce((sum, p) => sum + p.size, 0);
  if (end < layout.totalSize) parts.push({ name: "pad", size: layout.totalSize - end, kind: "unused" });
  return renderTypeLine(layout.name, layout.totalSize, parts);
}

// A tag word, the variant's fields, and what the largest variant leaves unused.
function variantLines(en, decls, source) {
  const size = typeBytes(en.name, decls, source);
  if (size === null || en.reprType) return [];
  return en.variants.map(v => {
    const parts = [{ name: "tag", size: WORD_BYTES, kind: "tag" }];
    v.fields.forEach((f, i) => parts.push({ name: f.name ?? String(i), size: typeBytes(f.ty, decls, source), kind: "value" }));
    const end = parts.reduce((sum, p) => sum + p.size, 0);
    if (end < size) parts.push({ name: "unused", size: size - end, kind: "unused" });
    return renderTypeLine(`${en.name}::${v.name}`, size, parts);
  });
}

// The bytes each primitive element takes in a `ChunkSeq` buffer.
const SEQ_ELEMENT_WIDTHS = [
  { types: 'u8 \u00b7 i8 \u00b7 bool', bytes: 1 },
  { types: 'u16 \u00b7 i16', bytes: 2 },
  { types: 'u32 \u00b7 i32 \u00b7 f32', bytes: 4 },
  { types: 'u64 \u00b7 i64 \u00b7 f64', bytes: WORD_BYTES },
];
// Elements at least this wide have room for their index.
const INDEXED_ELEMENT_BYTES = 4;

// One cache line of a `ChunkSeq` for each element width.
function renderSeqPacking() {
  const card = el("div", "dbg-card");
  const head = el("div", "dbg-card-head");
  head.append(
    el("code", "dbg-fn-name", "ChunkSeq element packing"),
    el("span", "dbg-meta-right", `one ${CACHE_LINE_BYTES} B cache line per row`),
  );
  card.append(head);

  for (const { types, bytes } of SEQ_ELEMENT_WIDTHS) {
    const count = CACHE_LINE_BYTES / bytes;
    const row = el("div", "le-pack-row");
    const label = el("div", "le-pack-label");
    label.append(el("code", "dbg-field-name", types), meta(`${bytes} B each \u00b7 ${count} per line`));
    const line = el("div", "le-pack-line");
    line.style.setProperty("--cache-line-bytes", CACHE_LINE_BYTES);
    line.setAttribute("role", "img");
    line.setAttribute("aria-label", `${count} elements of ${bytes} B fill a ${CACHE_LINE_BYTES} B cache line`);
    for (let i = 0; i < count; i++) {
      const cell = el("span", `le-pack-elem ${i % 2 === 0 ? "tone-even" : "tone-odd"}`, bytes >= INDEXED_ELEMENT_BYTES ? i : "");
      cell.style.gridColumn = `span ${bytes}`;
      cell.title = `element ${i} @ +${i * bytes} B (${bytes} B)`;
      line.append(cell);
    }
    row.append(label, line);
    card.append(row);
  }
  return card;
}

const NO_DECLARATIONS = { structs: [], enums: [], quotients: [], functions: [], effects: [], sugars: [], verifyNotes: [] };

// How each declared type fills a cache line.
export function renderTypeLayouts({ trace, source = "" }) {
  const d = trace?.declarations || NO_DECLARATIONS;
  const left = el("div", "dbg-col");
  left.append(el("h4", "dbg-col-title", "Types in a cache line"));

  for (const st of d.structs) {
    const layout = computeStructLayout(st, source, d);
    const card = el("div", "dbg-card");
    const head = el("div", "dbg-card-head");
    head.append(
      el("code", "dbg-fn-name", `struct ${st.name}`),
      st.mode === "linear" ? pill("linear", "linear") : meta(st.mode),
    );
    if (layout.isWire) head.append(pill("wire \u00b7 0 pad", "copy"));
    if (st.tiled) head.append(pill(`tiled(${st.tiled})`, "accent"));
    head.append(el("span", "dbg-meta-right", describeLayout(layout)));
    card.append(head);
    const line = structLine(layout);
    if (line) card.append(line);

    const list = el("div", "dbg-fields");
    for (const f of layout.fields) {
      const r = el("div", "dbg-field-row");
      r.append(el("code", "dbg-field-name", f.name));
      if (f.isGhost) r.append(pill("ghost @0 (0 B)", "ghost"));
      else if (f.size === null) r.append(meta("size not known"));
      else r.append(meta(f.offset === null ? `${f.size} B` : `+${f.offset} B \u00b7 ${f.size} B`));
      if (f.lane) r.append(f.lane === "hot" ? pill("hot", "copy") : meta("cold"));
      r.append(el("code", "dbg-field-val", f.ty));
      list.append(r);
    }
    card.append(list);
    left.append(card);
  }

  for (const en of d.enums) {
    const card = el("div", "dbg-card");
    const head = el("div", "dbg-card-head");
    head.append(
      el("code", "dbg-fn-name", `enum ${en.name}`),
      en.mode === "linear" ? pill("linear", "linear") : meta(en.mode),
    );
    if (en.isRepr) {
      const rSz = scalarBytes(en.reprType) ?? WORD_BYTES;
      head.append(meta(`repr ${en.reprType} (${rSz} B)`));
    }
    card.append(head);
    const list = el("div", "dbg-fields");
    for (const v of en.variants) {
      const r = el("div", "dbg-field-row");
      r.append(el("code", "dbg-field-name", v.name));
      if (v.isLazy) r.append(pill("lazy WHNF", "amber"));
      const sig = v.shape === "unit" ? "" : `(${v.fields.map(f => f.ty).join(", ")})`;
      r.append(el("code", "dbg-field-val", sig || "unit"));
      list.append(r);
    }
    card.append(list, ...variantLines(en, d, source));
    left.append(card);
  }

  for (const { name, base, predicate, bytes } of sentinelTypes(source)) {
    const card = el("div", "dbg-card");
    const head = el("div", "dbg-card-head");
    head.append(el("code", "dbg-fn-name", `@sentinel_packed ${name}`), pill(`Option = ${bytes} B (saves ${WORD_BYTES} B)`, "copy"));
    card.append(head);
    card.append(el("code", "dbg-heap-val", `base ${base} (${bytes} B) \u00b7 niche witness (${predicate})`));
    card.append(renderTypeLine(`Option[${name}]`, bytes, [{ name: "value", size: bytes, kind: "value" }]));
    left.append(card);
  }

  for (const q of d.quotients) {
    const card = el("div", "dbg-card");
    const head = el("div", "dbg-card-head");
    head.append(
      el("code", "dbg-fn-name", `quotient ${q.name}`),
      q.mode === "linear" ? pill("linear", "linear") : meta(q.mode),
      meta(`modulo ${q.eqFn}`),
    );
    card.append(head);
    card.append(el("code", "dbg-heap-val", `repr ${q.reprType} \u00b7 @respects [${q.methods.join(", ")}]`));
    left.append(card);
  }

  if (!left.querySelector(".dbg-card") || /\bChunkSeq\b/.test(source)) {
    left.append(renderSeqPacking());
  }
  return left;
}

export function renderSignatures({ trace }) {
  const d = trace?.declarations || NO_DECLARATIONS;
  const right = el("div", "dbg-col");

  for (const fn of d.functions) {
    const card = el("div", "dbg-card");
    const head = el("div", "dbg-card-head");
    head.append(el("code", "dbg-fn-name", `fn ${fn.name}()`));
    if (fn.isFip) head.append(pill("@fip", "copy"));
    if (fn.isRealtime) head.append(pill("@realtime", "amber"));
    if (fn.isGhost) head.append(pill("ghost @0", "ghost"));
    if (fn.isGen) head.append(pill("gen fn", "accent"));
    if (fn.isTest) head.append(meta("@test"));
    if (fn.eff) head.append(meta(`eff [${fn.eff}]`));
    else head.append(meta("pure / ambient"));
    head.append(el("span", "dbg-meta-right", `-> ${fn.retType}`));
    card.append(head);
    if (fn.params.length) {
      const list = el("div", "dbg-fields");
      for (const p of fn.params) {
        const r = el("div", "dbg-field-row");
        r.append(el("code", "dbg-field-name", p.name));
        if (p.isGhost) r.append(pill("ghost @0", "ghost"));
        else if (p.passMode === "inout" || p.passMode === "out" || p.passMode === "sink") r.append(pill(p.passMode, passTone(p.passMode)));
        else r.append(meta(p.passMode));
        const projNote = p.projections ? `.{${p.projections.map(x => `${x.mode} ${x.field}`).join(", ")}} : ` : "";
        r.append(el("code", "dbg-field-val", projNote + (p.ty || "_")));
        list.append(r);
      }
      card.append(list);
    }
    right.append(card);
  }

  for (const ef of d.effects) {
    const card = el("div", "dbg-card");
    const head = el("div", "dbg-card-head");
    head.append(el("code", "dbg-fn-name", `effect ${ef.name}`), ef.mode === "linear" ? pill("linear", "linear") : meta(ef.mode));
    card.append(head);
    card.append(el("code", "dbg-heap-val", ef.alias ? `= ${ef.alias}` : ef.ops.join("; ")));
    right.append(card);
  }

  for (const sg of d.sugars) {
    const card = el("div", "dbg-card");
    const head = el("div", "dbg-card-head");
    head.append(el("code", "dbg-fn-name", `sugar ${sg.name}`), meta(sg.kind + (sg.infixOp ? ` ${sg.infixOp}` : "")));
    card.append(head);
    right.append(card);
  }

  return right;
}
