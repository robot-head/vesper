// website/aura-web-ui.js
// Browser runtime, real WebAssembly guest kernel compiler, AWB1 frame disassembler,
// and @vesper/aura-web-ui accessible component library built on @vesper/aura-web.

import {
  ALLOWED_ATTRS,
  ALLOWED_BOOL_PROPS,
  ALLOWED_TAGS,
  AuraWebHost,
  BATCH_HEADER_BYTES,
  BATCH_MAGIC,
  CMD_FLAG_BOOL_TRUE,
  CMD_FLAG_TEXT_INPUT_SYNC,
  CMD_OFF_AUX_WORD,
  CMD_OFF_CODE,
  CMD_OFF_FLAGS,
  CMD_OFF_OPCODE,
  CMD_OFF_TARGET_GEN,
  CMD_OFF_TARGET_SLOT,
  DISPATCH_FAULT,
  DISPATCH_HAS_BATCH,
  DISPATCH_OK,
  DISPATCH_PREVENT_DEFAULT,
  DISPATCH_STALE_HANDLE,
  EVENT_HEADER_BYTES,
  EVENT_MAGIC,
  EVT_CLICK,
  EVT_INPUT,
  EVT_KEYDOWN,
  EVT_OFF_DETAIL_A,
  EVT_OFF_KIND,
  EVT_OFF_MAGIC,
  EVT_OFF_PAYLOAD_LEN,
  EVT_OFF_TARGET_GEN,
  EVT_OFF_TARGET_SLOT,
  EVT_OFF_VERSION,
  HDR_OFF_CMD_COUNT,
  HDR_OFF_FLAGS,
  HDR_OFF_MAGIC,
  HDR_OFF_REVISION,
  HDR_OFF_STR_COUNT,
  HDR_OFF_UTF8_LEN,
  HDR_OFF_VERSION,
  INITIAL_GENERATION,
  LISTEN_CLICK_BIT,
  LISTEN_INPUT_BIT,
  LISTEN_KEYDOWN_BIT,
  MAX_EVENT_PAYLOAD_BYTES,
  NAV_FIRST_CHILD,
  NAV_NEXT_SIBLING,
  OP_APPEND_CHILD,
  OP_CLONE_TEMPLATE,
  OP_CREATE_ELEM,
  OP_CREATE_TEXT,
  OP_FOCUS_NODE,
  OP_MOVE_BEFORE,
  OP_NAV_CURSOR,
  OP_NOP,
  OP_REGISTER_TEMPLATE,
  OP_REMOVE_ATTR,
  OP_REMOVE_NODE,
  OP_SELECT_PARENT,
  OP_SET_ATTR,
  OP_SET_BOOL_PROP,
  OP_SET_EVENTS,
  OP_SET_TEXT,
  OP_SET_VALUE_PROP,
  PATCH_CMD_BYTES,
  PROTOCOL_VERSION,
  ROOT_SLOT,
  SLOT_NONE,
  STR_DESC_BYTES,
  STR_OFF_UTF8_LEN,
  STR_OFF_UTF8_OFFSET,
  isSafeUri,
} from "./aura-web-host.js";

// Tag codes matching packages/vesper-aura-web/src/codes.ves.
export const TAG_DIV = 1;
export const TAG_SPAN = 2;
export const TAG_BUTTON = 3;
export const TAG_INPUT = 4;
export const TAG_MAIN = 5;
export const TAG_NAV = 6;
export const TAG_SECTION = 7;
export const TAG_HEADER = 8;
export const TAG_FOOTER = 9;
export const TAG_UL = 10;
export const TAG_LI = 11;
export const TAG_P = 12;
export const TAG_H1 = 13;
export const TAG_H2 = 14;
export const TAG_LABEL = 15;
export const TAG_CODE = 16;
export const TAG_FORM = 17;
export const TAG_A = 18;
export const TAG_FORBIDDEN_SCRIPT = 254;

// Attribute codes matching packages/vesper-aura-web/src/codes.ves.
export const ATTR_CLASS = 1;
export const ATTR_ID = 2;
export const ATTR_ROLE = 3;
export const ATTR_ARIA_LABEL = 4;
export const ATTR_ARIA_LIVE = 5;
export const ATTR_ARIA_EXPANDED = 6;
export const ATTR_ARIA_SELECTED = 7;
export const ATTR_ARIA_CONTROLS = 8;
export const ATTR_ARIA_HIDDEN = 9;
export const ATTR_PLACEHOLDER = 10;
export const ATTR_TYPE = 11;
export const ATTR_NAME = 12;
export const ATTR_HREF = 13;
export const ATTR_FOR = 14;
export const ATTR_TITLE = 15;
export const ATTR_DATA_KEY = 16;
export const ATTR_STYLE_WIDTH_PX = 17;
export const ATTR_ARIA_CHECKED = 18;
export const ATTR_FORBIDDEN_ONCLICK = 99;

// Boolean property codes matching src/codes.ves.
export const PROP_DISABLED = 1;
export const PROP_CHECKED = 2;
export const PROP_READONLY = 3;
export const PROP_REQUIRED = 4;
export const PROP_HIDDEN = 5;

// Signal colors and phases matching src/signals.ves.
export const COLOR_CLEAN = 0;
export const COLOR_CHECK = 1;
export const COLOR_DIRTY = 2;

export const PHASE_IDLE = 0;
export const PHASE_PULLING_MEMO = 1;
export const PHASE_FROZEN_NOTIFY = 2;

export const ERR_NONE = 0;
export const ERR_BAD_MAGIC = 1;
export const ERR_BAD_VERSION = 2;
export const ERR_TRUNCATED_WIRE = 3;
export const ERR_BUDGET_EXCEEDED = 4;
export const ERR_FORBIDDEN_TAG = 5;
export const ERR_FORBIDDEN_ATTR = 6;
export const ERR_UNSAFE_URI = 7;
export const ERR_REENTRANT_SIGNAL = 8;
export const ERR_WCAG_MISSING_LABEL = 9;
export const ERR_WCAG_NESTED_INTERACTIVE = 10;

export const KEYED_OP_INSERT = 1;
export const KEYED_OP_MOVE = 2;
export const KEYED_OP_REMOVE = 3;

const EVENT_ARENA_PTR = 0x0400;
const EVENT_ARENA_CAP = EVENT_HEADER_BYTES + MAX_EVENT_PAYLOAD_BYTES;
// `DISPATCH_FAULT` as the signed i32 that `i32.const` encodes.
const DISPATCH_FAULT_I32 = DISPATCH_FAULT | 0;
const BATCH_ARENA_PTR = 0x2000;
const BATCH_ARENA_CAP = 48 * 1024;

const UTF8_ENC = new TextEncoder();
const UTF8_DEC = new TextDecoder("utf-8");

const OPCODE_NAMES = Object.freeze([
  "OP_NOP",
  "OP_CREATE_ELEM",
  "OP_CREATE_TEXT",
  "OP_SET_TEXT",
  "OP_SET_ATTR",
  "OP_REMOVE_ATTR",
  "OP_SET_VALUE_PROP",
  "OP_SET_BOOL_PROP",
  "OP_APPEND_CHILD",
  "OP_MOVE_BEFORE",
  "OP_SELECT_PARENT",
  "OP_REMOVE_NODE",
  "OP_REGISTER_TEMPLATE",
  "OP_CLONE_TEMPLATE",
  "OP_NAV_CURSOR",
  "OP_SET_EVENTS",
  "OP_FOCUS_NODE",
]);

// Design tokens matching packages/vesper-aura-web-ui/src/tokens.ves.
export const AURA_WEB_TOKENS = Object.freeze({
  gridUnitPx: 4,
  space: Object.freeze({
    s0: 0,
    half: 2,
    s1: 4,
    s2: 8,
    s3: 12,
    s4: 16,
    s5: 20,
    s6: 24,
    s8: 32,
    s10: 40,
    s12: 48,
  }),
  radii: Object.freeze({
    min: 4,
    control: 6,
    inner: 8,
    card: 12,
    panel: 16,
  }),
  minAaTextCenti: 450,
  minAaControlCenti: 300,
  palettes: Object.freeze({
    dawn: Object.freeze({
      mode: "dawn",
      inkContrastCenti: 1420,
      bodyContrastCenti: 890,
      mutedContrastCenti: 485,
      accentContrastCenti: 520,
      onAccentContrastCenti: 540,
      controlBorderContrastCenti: 325,
    }),
    dusk: Object.freeze({
      mode: "dusk",
      inkContrastCenti: 1380,
      bodyContrastCenti: 910,
      mutedContrastCenti: 495,
      accentContrastCenti: 560,
      onAccentContrastCenti: 610,
      controlBorderContrastCenti: 340,
    }),
  }),
});

export function nestedRadius(outerPx, paddingPx) {
  return Math.max(AURA_WEB_TOKENS.radii.min, outerPx - paddingPx);
}

export function paletteIsWcagAaCompliant(mode = "dawn") {
  const p = AURA_WEB_TOKENS.palettes[mode] || AURA_WEB_TOKENS.palettes.dawn;
  return (
    p.inkContrastCenti >= AURA_WEB_TOKENS.minAaTextCenti &&
    p.bodyContrastCenti >= AURA_WEB_TOKENS.minAaTextCenti &&
    p.mutedContrastCenti >= AURA_WEB_TOKENS.minAaTextCenti &&
    p.accentContrastCenti >= AURA_WEB_TOKENS.minAaTextCenti &&
    p.onAccentContrastCenti >= AURA_WEB_TOKENS.minAaTextCenti &&
    p.controlBorderContrastCenti >= AURA_WEB_TOKENS.minAaControlCenti
  );
}

// ---------------------------------------------------------------------------
// 1. 3-Color Push-Pull Reactive Signal Graph (matching src/signals.ves)
// ---------------------------------------------------------------------------
export class SignalGraphRuntime {
  constructor() {
    this.nodes = [];
    this.pendingEffects = [];
    this.phase = PHASE_IDLE;
    this.lastError = ERR_NONE;
  }

  createState(initialValue, label = "") {
    const id = this.nodes.length;
    this.nodes.push({
      id,
      kind: "state",
      label,
      color: COLOR_CLEAN,
      ownerDepth: 0,
      value: initialValue,
      deps: [],
      subs: [],
      computeFn: null,
      disposed: false,
      evalCount: 0,
    });
    return id;
  }

  createMemo(deps, computeFn, ownerDepth = 1, label = "") {
    const id = this.nodes.length;
    this.nodes.push({
      id,
      kind: "memo",
      label,
      color: COLOR_DIRTY,
      ownerDepth,
      value: undefined,
      deps: [...deps],
      subs: [],
      computeFn,
      disposed: false,
      evalCount: 0,
    });
    for (const depId of deps) {
      this.nodes[depId].subs.push(id);
    }
    return id;
  }

  createEffect(deps, effectFn, ownerDepth = 2, label = "") {
    const id = this.nodes.length;
    this.nodes.push({
      id,
      kind: "effect",
      label,
      color: COLOR_DIRTY,
      ownerDepth,
      value: undefined,
      deps: [...deps],
      subs: [],
      computeFn: effectFn,
      disposed: false,
      evalCount: 0,
    });
    for (const depId of deps) {
      this.nodes[depId].subs.push(id);
    }
    this.pendingEffects.push(id);
    return id;
  }

  disposeNode(id) {
    const node = this.nodes[id];
    if (!node || node.disposed) return;
    node.disposed = true;
    for (const depId of node.deps) {
      const dep = this.nodes[depId];
      if (dep) {
        dep.subs = dep.subs.filter((s) => s !== id);
      }
    }
    node.deps = [];
  }

  writeState(id, nextVal) {
    if (this.phase !== PHASE_IDLE) {
      this.lastError = ERR_REENTRANT_SIGNAL;
      return false;
    }
    const node = this.nodes[id];
    if (!node || node.kind !== "state" || node.disposed) return false;
    if (Object.is(node.value, nextVal)) return true;
    node.value = nextVal;
    node.evalCount += 1;
    this.#markDependents(id);
    return true;
  }

  #markDependents(rootId) {
    const root = this.nodes[rootId];
    const stack = [];
    for (const subId of root.subs) {
      stack.push({ id: subId, color: COLOR_DIRTY });
    }
    while (stack.length > 0) {
      const item = stack.pop();
      const target = this.nodes[item.id];
      if (!target || target.disposed) continue;
      if (target.color < item.color) {
        const wasClean = target.color === COLOR_CLEAN;
        target.color = item.color;
        if (target.kind === "effect" && wasClean) {
          this.pendingEffects.push(target.id);
        }
        for (const nextSub of target.subs) {
          stack.push({ id: nextSub, color: COLOR_CHECK });
        }
      }
    }
  }

  pullNode(id) {
    const node = this.nodes[id];
    if (!node || node.disposed) return undefined;
    if (node.kind === "state" || node.color === COLOR_CLEAN) {
      return node.value;
    }
    for (const depId of node.deps) {
      this.pullNode(depId);
    }
    if (node.color !== COLOR_DIRTY) {
      node.color = COLOR_CLEAN;
      return node.value;
    }
    const prevPhase = this.phase;
    this.phase = PHASE_PULLING_MEMO;
    const argVals = node.deps.map((depId) => this.nodes[depId].value);
    const nextVal = node.computeFn(...argVals);
    this.phase = prevPhase;

    const changed = !Object.is(nextVal, node.value) || node.evalCount === 0;
    node.value = nextVal;
    node.color = COLOR_CLEAN;
    node.evalCount += 1;

    if (changed) {
      for (const subId of node.subs) {
        const child = this.nodes[subId];
        if (child && !child.disposed && child.color === COLOR_CHECK) {
          child.color = COLOR_DIRTY;
        }
      }
    }
    return nextVal;
  }

  flushEffects() {
    let ran = 0;
    while (this.pendingEffects.length > 0) {
      this.pendingEffects.sort(
        (a, b) => this.nodes[a].ownerDepth - this.nodes[b].ownerDepth
      );
      const nextId = this.pendingEffects.shift();
      const node = this.nodes[nextId];
      if (node && !node.disposed && node.color !== COLOR_CLEAN) {
        this.pullNode(nextId);
        if (node.color === COLOR_CLEAN && node.evalCount > 0) {
          // Count actual effect executions when dirty
        }
        ran += 1;
      }
    }
    return ran;
  }
}

// ---------------------------------------------------------------------------
// 2. Patience Sorting O(N log N) Longest Increasing Subsequence (src/lis.ves)
// ---------------------------------------------------------------------------
export function computeLisMask(positions) {
  const n = positions.length;
  const keep = new Array(n).fill(false);
  if (n === 0) return keep;

  const tailsVal = [];
  const tailsIdx = [];
  const predecessors = new Array(n).fill(-1);

  for (let i = 0; i < n; i += 1) {
    const pos = positions[i];
    if (pos < 0) continue;

    let lo = 0;
    let hi = tailsVal.length;
    while (lo < hi) {
      const mid = (lo + hi) >>> 1;
      if (tailsVal[mid] < pos) lo = mid + 1;
      else hi = mid;
    }
    if (lo > 0) {
      predecessors[i] = tailsIdx[lo - 1];
    }
    if (lo === tailsVal.length) {
      tailsVal.push(pos);
      tailsIdx.push(i);
    } else {
      tailsVal[lo] = pos;
      tailsIdx[lo] = i;
    }
  }

  if (tailsIdx.length > 0) {
    let cur = tailsIdx[tailsIdx.length - 1];
    while (cur !== -1) {
      keep[cur] = true;
      cur = predecessors[cur];
    }
  }
  return keep;
}

export function planKeyedEdits(oldChildren, newChildren) {
  const edits = [];
  const newKeyMap = new Map();
  newChildren.forEach((item, idx) => newKeyMap.set(item.key, idx));

  const oldKeyMap = new Map();
  oldChildren.forEach((item, idx) => {
    oldKeyMap.set(item.key, idx);
    if (!newKeyMap.has(item.key)) {
      edits.push({
        kind: KEYED_OP_REMOVE,
        key: item.key,
        slot: item.slot,
        anchorSlot: SLOT_NONE,
      });
    }
  });

  const mappedPositions = newChildren.map((item) =>
    oldKeyMap.has(item.key) ? oldKeyMap.get(item.key) : -1
  );
  const stationaryMask = computeLisMask(mappedPositions);

  let nextAnchor = SLOT_NONE;
  for (let rev = newChildren.length - 1; rev >= 0; rev -= 1) {
    const item = newChildren[rev];
    const existed = mappedPositions[rev] >= 0;
    if (!existed) {
      edits.push({
        kind: KEYED_OP_INSERT,
        key: item.key,
        slot: item.slot,
        anchorSlot: nextAnchor,
      });
    } else if (!stationaryMask[rev]) {
      edits.push({
        kind: KEYED_OP_MOVE,
        key: item.key,
        slot: item.slot,
        anchorSlot: nextAnchor,
      });
    }
    nextAnchor = item.slot;
  }
  return { edits, stationaryMask };
}

// ---------------------------------------------------------------------------
// 3. Streaming O(K) Resumable SSR & WCAG 2.2 AA Gate (matching src/ssr.ves)
// ---------------------------------------------------------------------------
function escapeHtml(str) {
  return String(str)
    .replaceAll("&", "&amp;")
    .replaceAll("<", "&lt;")
    .replaceAll(">", "&gt;")
    .replaceAll('"', "&quot;")
    .replaceAll("'", "&#39;");
}

export function escapeSafeJsonString(str) {
  let out = '"';
  const s = String(str);
  for (let i = 0; i < s.length; i += 1) {
    const ch = s[i];
    if (ch === '"') out += '\\"';
    else if (ch === "\\") out += "\\\\";
    else if (ch === "<") out += "\\u003c";
    else if (ch === ">") out += "\\u003e";
    else if (ch === "&") out += "\\u0026";
    else if (ch === "\n") out += "\\n";
    else if (ch === "\r") out += "\\r";
    else if (ch === "\t") out += "\\t";
    else if (ch < " ") out += `\\u${ch.charCodeAt(0).toString(16).padStart(4, "0")}`;
    else out += ch;
  }
  out += '"';
  return out;
}

export function renderResumableSsr(rootSpec, { epoch = 1, label = "ssr" } = {}) {
  const bindings = [];
  let totalNodes = 0;

  function renderNode(spec, insideInteractive) {
    totalNodes += 1;
    const tagName = ALLOWED_TAGS[spec.tag];
    if (!tagName) {
      return { ok: false, fault: "ForbiddenTag", code: ERR_FORBIDDEN_TAG };
    }
    const isInteractive =
      spec.tag === TAG_BUTTON ||
      spec.tag === TAG_INPUT ||
      spec.tag === TAG_A ||
      (spec.eventMask ?? 0) !== 0;

    if (isInteractive) {
      if (insideInteractive) {
        return {
          ok: false,
          fault: "WcagNestedInteractive",
          code: ERR_WCAG_NESTED_INTERACTIVE,
        };
      }
      const hasText = Boolean(spec.text && String(spec.text).trim().length > 0);
      const hasChildText = Array.isArray(spec.children) && spec.children.some((c) => Boolean(c.text));
      const hasAriaLabel =
        Array.isArray(spec.attrs) &&
        spec.attrs.some(
          ([ac, av]) =>
            (ac === ATTR_ARIA_LABEL || ac === ATTR_TITLE) &&
            String(av ?? "").trim().length > 0
        );
      if (!hasText && !hasChildText && !hasAriaLabel) {
        return {
          ok: false,
          fault: "WcagMissingLabel",
          code: ERR_WCAG_MISSING_LABEL,
        };
      }
    }

    let html = `<${tagName}`;
    const needsMarker = (spec.eventMask ?? 0) !== 0 || Boolean(spec.dynamic);
    if (needsMarker) {
      const slot = spec.slot >>> 0;
      const gen = (spec.generation ?? INITIAL_GENERATION) >>> 0;
      html += ` data-v="${slot}:${gen}"`;
      bindings.push([slot, gen, spec.eventMask ?? 0, spec.preventMask ?? 0]);
    }

    for (const [attrCode, attrVal] of spec.attrs ?? []) {
      const attrName = ALLOWED_ATTRS[attrCode];
      if (!attrName) {
        return { ok: false, fault: "ForbiddenAttr", code: ERR_FORBIDDEN_ATTR };
      }
      if (attrName === "href" && !isSafeUri(attrVal)) {
        return { ok: false, fault: "UnsafeUri", code: ERR_UNSAFE_URI };
      }
      html += ` ${attrName}="${escapeHtml(attrVal)}"`;
    }
    html += ">";
    if (spec.tag === TAG_INPUT) {
      return { ok: true, html };
    }
    if (spec.text) {
      html += escapeHtml(spec.text);
    }
    for (const child of spec.children ?? []) {
      const res = renderNode(child, insideInteractive || isInteractive);
      if (!res.ok) return res;
      html += res.html;
    }
    html += `</${tagName}>`;
    return { ok: true, html };
  }

  const rootRes = renderNode(rootSpec, false);
  if (!rootRes.ok) return rootRes;

  const slotsJson = bindings.map((b) => `[${b[0]},${b[1]},${b[2]},${b[3]}]`).join(",");
  const resumeJson = `{"epoch":${Number(epoch) >>> 0},"label":${escapeSafeJsonString(label)},"slots":[${slotsJson}]}`;

  return {
    ok: true,
    html: rootRes.html,
    resumeJson,
    manifest: { epoch, label, slots: bindings },
    totalNodes,
    markedNodes: bindings.length,
  };
}

// ---------------------------------------------------------------------------
// 4. WebDomSessionRuntime & Binary AWB1 Frame Writer + Disassembler
// ---------------------------------------------------------------------------
export class WebDomSessionRuntime {
  constructor() {
    this.slots = [
      {
        generation: INITIAL_GENERATION,
        tagCode: TAG_DIV,
        listenMask: 0,
        preventMask: 0,
        live: true,
        editedByUser: false,
        lastValue: undefined,
        parent: null,
        children: new Set(),
      },
    ];
    this.freeSlots = [];
    this.handlers = new Map();
    this.revision = 0;
    this.batchFlags = 0;
    this.commands = [];
    this.strings = [];
    this.stringIndex = new Map();
    this.lastFault = ERR_NONE;
  }

  beginFrame(isResume = false) {
    this.revision = (this.revision + 1) >>> 0;
    this.batchFlags = isResume ? 1 : 0;
    this.commands.length = 0;
    this.strings.length = 0;
    this.stringIndex.clear();
  }

  internString(text) {
    const str = String(text ?? "");
    if (this.stringIndex.has(str)) {
      return this.stringIndex.get(str);
    }
    const idx = this.strings.length;
    this.strings.push(str);
    this.stringIndex.set(str, idx);
    return idx;
  }

  allocSlot(tagCode) {
    if (!ALLOWED_TAGS[tagCode]) {
      this.lastFault = ERR_FORBIDDEN_TAG;
      throw new Error(`WebFault::ForbiddenTag(${tagCode})`);
    }
    if (this.freeSlots.length > 0) {
      const slot = this.freeSlots.pop();
      const meta = this.slots[slot];
      meta.tagCode = tagCode;
      meta.listenMask = 0;
      meta.preventMask = 0;
      meta.live = true;
      meta.editedByUser = false;
      meta.lastValue = undefined;
      meta.parent = null;
      meta.children = new Set();
      return { slot, generation: meta.generation };
    }
    const slot = this.slots.length;
    this.slots.push({
      generation: INITIAL_GENERATION,
      tagCode,
      listenMask: 0,
      preventMask: 0,
      live: true,
      editedByUser: false,
      lastValue: undefined,
      parent: null,
      children: new Set(),
    });
    return { slot, generation: INITIAL_GENERATION };
  }

  linkSlot(parentSlot, childSlot) {
    const parent = this.slots[parentSlot];
    if (!parent) return;
    this.slots[childSlot].parent = parentSlot;
    parent.children.add(childSlot);
  }

  isLive(handle) {
    if (!handle) return false;
    const meta = this.slots[handle.slot];
    return Boolean(meta && meta.live && meta.generation === handle.generation);
  }

  pushCmd(opcode, cmdFlags, code, targetSlot, targetGen, auxWord) {
    this.commands.push({
      opcode: opcode & 0xff,
      cmdFlags: cmdFlags & 0xff,
      code: code & 0xffff,
      targetSlot: targetSlot >>> 0,
      targetGen: targetGen >>> 0,
      auxWord: auxWord >>> 0,
    });
  }

  mountElement(parent, tagCode) {
    const h = this.allocSlot(tagCode);
    this.pushCmd(OP_CREATE_ELEM, 0, tagCode, h.slot, h.generation, 0);
    this.pushCmd(OP_APPEND_CHILD, 0, 0, parent.slot, parent.generation, h.slot);
    this.linkSlot(parent.slot, h.slot);
    return h;
  }

  setText(handle, text) {
    if (!this.isLive(handle)) return;
    const idx = this.internString(text);
    this.pushCmd(OP_SET_TEXT, 0, 0, handle.slot, handle.generation, idx);
  }

  setAttr(handle, attrCode, value) {
    const attrName = ALLOWED_ATTRS[attrCode];
    if (!attrName) {
      this.lastFault = ERR_FORBIDDEN_ATTR;
      throw new Error(`WebFault::ForbiddenAttr(${attrCode})`);
    }
    if (attrCode === ATTR_HREF && !isSafeUri(value)) {
      this.lastFault = ERR_UNSAFE_URI;
      throw new Error("WebFault::UnsafeUri");
    }
    if (!this.isLive(handle)) return;
    const idx = this.internString(value);
    this.pushCmd(OP_SET_ATTR, 0, attrCode, handle.slot, handle.generation, idx);
  }

  removeAttr(handle, attrCode) {
    if (!ALLOWED_ATTRS[attrCode] || !this.isLive(handle)) return;
    this.pushCmd(OP_REMOVE_ATTR, 0, attrCode, handle.slot, handle.generation, 0);
  }

  setBoolProp(handle, propCode, enabled) {
    if (!ALLOWED_BOOL_PROPS[propCode] || !this.isLive(handle)) return;
    const flags = enabled ? CMD_FLAG_BOOL_TRUE : 0;
    this.pushCmd(OP_SET_BOOL_PROP, flags, propCode, handle.slot, handle.generation, 0);
  }

  syncControlledValue(handle, desiredValue) {
    if (!this.isLive(handle)) return false;
    const meta = this.slots[handle.slot];
    const str = String(desiredValue ?? "");
    if (!meta.editedByUser && meta.lastValue === str) {
      return false;
    }
    meta.editedByUser = false;
    meta.lastValue = str;
    const idx = this.internString(str);
    this.pushCmd(
      OP_SET_VALUE_PROP,
      CMD_FLAG_TEXT_INPUT_SYNC,
      0,
      handle.slot,
      handle.generation,
      idx
    );
    return true;
  }

  onEvent(handle, listenMask, callback, preventMask = 0) {
    if (!this.isLive(handle)) return;
    const meta = this.slots[handle.slot];
    meta.listenMask = listenMask;
    meta.preventMask = preventMask;
    this.handlers.set(`${handle.slot}:${handle.generation}`, callback);
    this.pushCmd(
      OP_SET_EVENTS,
      0,
      listenMask,
      handle.slot,
      handle.generation,
      preventMask
    );
  }

  focusNode(handle) {
    if (!this.isLive(handle)) return;
    this.batchFlags |= 2;
    this.pushCmd(OP_FOCUS_NODE, 0, 0, handle.slot, handle.generation, 0);
  }

  registerTemplate(templateId, specObj) {
    const idx = this.internString(JSON.stringify(specObj));
    this.pushCmd(OP_REGISTER_TEMPLATE, 0, templateId, ROOT_SLOT, INITIAL_GENERATION, idx);
  }

  cloneTemplateWithHoles(parent, templateId, rootTagCode, holeNavSteps) {
    const rootH = this.allocSlot(rootTagCode);
    this.pushCmd(OP_CLONE_TEMPLATE, 0, templateId, rootH.slot, rootH.generation, 0);
    const holeHandles = [];
    for (const step of holeNavSteps) {
      const holeH = this.allocSlot(step.tagCode ?? TAG_SPAN);
      this.pushCmd(
        OP_NAV_CURSOR,
        0,
        step.navCode ?? NAV_FIRST_CHILD,
        holeH.slot,
        holeH.generation,
        step.steps ?? 1
      );
      holeHandles.push(holeH);
    }
    this.pushCmd(OP_APPEND_CHILD, 0, 0, parent.slot, parent.generation, rootH.slot);
    this.linkSlot(parent.slot, rootH.slot);
    // A hole may sit deeper in the template; listing it under the root releases
    // its slot with the clone.
    for (const hole of holeHandles) this.linkSlot(rootH.slot, hole.slot);
    return { root: rootH, holes: holeHandles };
  }

  unmountElement(handle) {
    if (!this.isLive(handle) || handle.slot === ROOT_SLOT) return false;
    const meta = this.slots[handle.slot];
    for (const child of [...meta.children]) {
      this.unmountElement({ slot: child, generation: this.slots[child].generation });
    }
    this.slots[meta.parent]?.children.delete(handle.slot);
    meta.parent = null;
    this.pushCmd(OP_REMOVE_NODE, 0, 0, handle.slot, handle.generation, 0);
    this.handlers.delete(`${handle.slot}:${handle.generation}`);
    meta.live = false;
    meta.listenMask = 0;
    meta.preventMask = 0;
    meta.editedByUser = false;
    meta.generation = (meta.generation + 1) >>> 0;
    this.freeSlots.push(handle.slot);
    return true;
  }

  reconcileKeyedChildren(parent, oldItems, newItems) {
    if (!this.isLive(parent)) return { edits: [], stationaryMask: [] };
    const plan = planKeyedEdits(oldItems, newItems);
    if (plan.edits.length === 0) return plan;

    this.pushCmd(OP_SELECT_PARENT, 0, 0, parent.slot, parent.generation, 0);
    for (const ed of plan.edits) {
      const meta = this.slots[ed.slot];
      const gen = meta ? meta.generation : INITIAL_GENERATION;
      if (ed.kind === KEYED_OP_REMOVE) {
        this.unmountElement({ slot: ed.slot, generation: gen });
      } else {
        this.pushCmd(OP_MOVE_BEFORE, 0, 0, ed.slot, gen, ed.anchorSlot);
      }
    }
    return plan;
  }

  attachResumedSlot(slot, generation, listenMask, callback = null, tagCode = TAG_BUTTON) {
    while (this.slots.length <= slot) {
      this.slots.push({
        generation: INITIAL_GENERATION,
        tagCode: TAG_DIV,
        listenMask: 0,
        preventMask: 0,
        live: false,
        editedByUser: false,
        lastValue: undefined,
        parent: null,
        children: new Set(),
      });
    }
    this.slots[slot] = {
      generation: generation >>> 0,
      tagCode,
      listenMask,
      preventMask: 0,
      live: true,
      editedByUser: false,
      lastValue: undefined,
      parent: null,
      children: new Set(),
    };
    if (callback) {
      this.handlers.set(`${slot}:${generation}`, callback);
    }
    return { slot, generation };
  }

  // Serializes the active command frame directly into `wasmMemory` at `targetPtr`
  // using the non-malleable 24-byte AWB1 wire envelope.
  writeBatchToMemory(wasmMemory, targetPtr = BATCH_ARENA_PTR) {
    const encodedStrings = this.strings.map((s) => UTF8_ENC.encode(s));
    let utf8Len = 0;
    for (const bytes of encodedStrings) {
      utf8Len += bytes.byteLength;
    }
    const cmdCount = this.commands.length;
    const strCount = encodedStrings.length;
    const totalLen =
      BATCH_HEADER_BYTES +
      cmdCount * PATCH_CMD_BYTES +
      strCount * STR_DESC_BYTES +
      utf8Len;

    const neededEnd = targetPtr + totalLen;
    if (neededEnd > wasmMemory.buffer.byteLength) {
      const extraPages = Math.ceil((neededEnd - wasmMemory.buffer.byteLength) / 65536);
      wasmMemory.grow(Math.max(1, extraPages));
    }

    const u8 = new Uint8Array(wasmMemory.buffer);
    const dv = new DataView(wasmMemory.buffer);

    dv.setUint32(targetPtr + HDR_OFF_MAGIC, BATCH_MAGIC, true);
    dv.setUint16(targetPtr + HDR_OFF_VERSION, PROTOCOL_VERSION, true);
    dv.setUint16(targetPtr + HDR_OFF_FLAGS, this.batchFlags & 0xffff, true);
    dv.setUint32(targetPtr + HDR_OFF_CMD_COUNT, cmdCount >>> 0, true);
    dv.setUint32(targetPtr + HDR_OFF_STR_COUNT, strCount >>> 0, true);
    dv.setUint32(targetPtr + HDR_OFF_UTF8_LEN, utf8Len >>> 0, true);
    dv.setUint32(targetPtr + HDR_OFF_REVISION, this.revision >>> 0, true);

    let off = targetPtr + BATCH_HEADER_BYTES;
    for (const cmd of this.commands) {
      u8[off + CMD_OFF_OPCODE] = cmd.opcode;
      u8[off + CMD_OFF_FLAGS] = cmd.cmdFlags;
      dv.setUint16(off + CMD_OFF_CODE, cmd.code, true);
      dv.setUint32(off + CMD_OFF_TARGET_SLOT, cmd.targetSlot, true);
      dv.setUint32(off + CMD_OFF_TARGET_GEN, cmd.targetGen, true);
      dv.setUint32(off + CMD_OFF_AUX_WORD, cmd.auxWord, true);
      off += PATCH_CMD_BYTES;
    }

    const descStart = off;
    const utf8Start = descStart + strCount * STR_DESC_BYTES;
    let relUtf8 = 0;
    for (let i = 0; i < strCount; i += 1) {
      const bytes = encodedStrings[i];
      const desc = descStart + i * STR_DESC_BYTES;
      dv.setUint32(desc + STR_OFF_UTF8_OFFSET, relUtf8 >>> 0, true);
      dv.setUint32(desc + STR_OFF_UTF8_LEN, bytes.byteLength >>> 0, true);
      u8.set(bytes, utf8Start + relUtf8);
      relUtf8 += bytes.byteLength;
    }

    return { batchPtr: targetPtr, batchLen: totalLen };
  }

  dispatchDecodedEvent(kindCode, targetSlot, targetGen, detailA, payloadText) {
    const meta = this.slots[targetSlot];
    if (!meta || !meta.live || meta.generation !== targetGen) {
      return { flags: DISPATCH_STALE_HANDLE, batchLen: 0 };
    }
    if (kindCode === EVT_INPUT) {
      meta.editedByUser = true;
    }
    const cb = this.handlers.get(`${targetSlot}:${targetGen}`);
    this.beginFrame(false);
    let extraFlags = DISPATCH_OK;
    if (typeof cb === "function") {
      const res = cb({
        kindCode,
        targetSlot,
        targetGen,
        detailA,
        payloadText,
      });
      if (typeof res === "number") {
        extraFlags |= res;
      }
    }
    const hasBatch = this.commands.length > 0;
    return {
      flags: extraFlags | (hasBatch ? DISPATCH_HAS_BATCH : 0),
      hasBatch,
    };
  }
}

// Disassembles an AWB1 binary frame directly from WebAssembly.Memory for the live inspector.
export function inspectAwb1Frame(memoryBuffer, batchPtr, batchLen) {
  if (!memoryBuffer || batchLen < BATCH_HEADER_BYTES) {
    return null;
  }
  const u8 = new Uint8Array(memoryBuffer);
  const dv = new DataView(memoryBuffer);
  const magic = dv.getUint32(batchPtr + HDR_OFF_MAGIC, true);
  const version = dv.getUint16(batchPtr + HDR_OFF_VERSION, true);
  const flags = dv.getUint16(batchPtr + HDR_OFF_FLAGS, true);
  const cmdCount = dv.getUint32(batchPtr + HDR_OFF_CMD_COUNT, true);
  const strCount = dv.getUint32(batchPtr + HDR_OFF_STR_COUNT, true);
  const utf8Len = dv.getUint32(batchPtr + HDR_OFF_UTF8_LEN, true);
  const revision = dv.getUint32(batchPtr + HDR_OFF_REVISION, true);

  const cmdBytes = cmdCount * PATCH_CMD_BYTES;
  const descBytes = strCount * STR_DESC_BYTES;
  const cmdStart = batchPtr + BATCH_HEADER_BYTES;
  const descStart = cmdStart + cmdBytes;
  const utf8Start = descStart + descBytes;

  const strings = [];
  for (let i = 0; i < strCount; i += 1) {
    const base = descStart + i * STR_DESC_BYTES;
    const relOff = dv.getUint32(base + STR_OFF_UTF8_OFFSET, true);
    const len = dv.getUint32(base + STR_OFF_UTF8_LEN, true);
    const text = UTF8_DEC.decode(u8.subarray(utf8Start + relOff, utf8Start + relOff + len));
    strings.push({ index: i, relOff, len, text });
  }

  const decodedCommands = [];
  for (let i = 0; i < Math.min(cmdCount, 32); i += 1) {
    const off = cmdStart + i * PATCH_CMD_BYTES;
    const opcode = u8[off + CMD_OFF_OPCODE];
    const cmdFlags = u8[off + CMD_OFF_FLAGS];
    const code = dv.getUint16(off + CMD_OFF_CODE, true);
    const slot = dv.getUint32(off + CMD_OFF_TARGET_SLOT, true);
    const gen = dv.getUint32(off + CMD_OFF_TARGET_GEN, true);
    const aux = dv.getUint32(off + CMD_OFF_AUX_WORD, true);

    let detail = `aux=${aux}`;
    if (opcode === OP_CREATE_ELEM) {
      detail = `<${ALLOWED_TAGS[code] ?? "?"}>`;
    } else if (opcode === OP_SET_TEXT || opcode === OP_CREATE_TEXT || opcode === OP_SET_VALUE_PROP) {
      const s = strings[aux]?.text ?? "";
      detail = JSON.stringify(s.length > 26 ? `${s.slice(0, 26)}…` : s);
    } else if (opcode === OP_SET_ATTR) {
      const s = strings[aux]?.text ?? "";
      detail = `${ALLOWED_ATTRS[code] ?? code}=${JSON.stringify(s.length > 22 ? `${s.slice(0, 22)}…` : s)}`;
    } else if (opcode === OP_APPEND_CHILD) {
      detail = `child=#${aux}`;
    } else if (opcode === OP_MOVE_BEFORE) {
      detail = aux === SLOT_NONE ? "before=end" : `before=#${aux}`;
    } else if (opcode === OP_SET_EVENTS) {
      detail = `mask=0x${code.toString(16)}`;
    } else if (opcode === OP_SET_BOOL_PROP) {
      detail = `${ALLOWED_BOOL_PROPS[code] ?? code}=${(cmdFlags & CMD_FLAG_BOOL_TRUE) !== 0}`;
    }

    decodedCommands.push({
      index: i,
      opcode,
      opcodeName: OPCODE_NAMES[opcode] ?? `OP_${opcode}`,
      cmdFlags,
      code,
      handle: `${slot}:${gen}`,
      detail,
    });
  }

  const hexSliceLen = Math.min(batchLen, 64);
  const hexLines = [];
  for (let row = 0; row < hexSliceLen; row += 16) {
    const end = Math.min(row + 16, hexSliceLen);
    const bytesHex = [];
    let ascii = "";
    for (let col = row; col < end; col += 1) {
      const b = u8[batchPtr + col];
      bytesHex.push(b.toString(16).padStart(2, "0"));
      ascii += b >= 0x20 && b <= 0x7e ? String.fromCharCode(b) : ".";
    }
    hexLines.push(
      `0x${(batchPtr + row).toString(16).padStart(4, "0")}  ${bytesHex.join(" ").padEnd(47, " ")}  ${ascii}`
    );
  }

  return {
    magicHex: `0x${magic.toString(16).toUpperCase()}`,
    version,
    flags,
    revision,
    totalBytes: batchLen,
    headerBytes: BATCH_HEADER_BYTES,
    cmdBytes,
    descBytes,
    utf8Bytes: utf8Len,
    cmdCount,
    strCount,
    decodedCommands,
    strings: strings.slice(0, 16),
    hexLines,
  };
}

// ---------------------------------------------------------------------------
// 5. Real Binary WebAssembly Guest Compiler (`@vesper/aura-web` Wasm ABI)
// ---------------------------------------------------------------------------
function uleb128(value) {
  const out = [];
  let v = value >>> 0;
  do {
    let byte = v & 0x7f;
    v >>>= 7;
    if (v !== 0) byte |= 0x80;
    out.push(byte);
  } while (v !== 0);
  return out;
}

function sleb128(value) {
  const out = [];
  let v = value | 0;
  let more = true;
  while (more) {
    let byte = v & 0x7f;
    v >>= 7;
    if ((v === 0 && (byte & 0x40) === 0) || (v === -1 && (byte & 0x40) !== 0)) {
      more = false;
    } else {
      byte |= 0x80;
    }
    out.push(byte);
  }
  return out;
}

function encStr(s) {
  const bytes = UTF8_ENC.encode(s);
  return [...uleb128(bytes.length), ...bytes];
}

function section(id, payload) {
  return [id, ...uleb128(payload.length), ...payload];
}

// Assembles a valid binary `.wasm` guest module implementing the @vesper/aura-web
// guest ABI (`memory`, `aura_web_alloc_event`, `aura_web_dispatch_event`,
// `aura_web_batch_ptr`, `aura_web_batch_len`, `aura_web_resume_slot`, `aura_web_error`,
// and `aura_web_grow_pages`). Validates `AWE1` event magic & protocol version directly
// inside WebAssembly instructions before invoking the session bridge!
function compileAuraWebKernelWasmBytes() {
  // Type 0: (i32, i32) -> i32   [on_event, aura_web_dispatch_event]
  // Type 1: (i32, i32, i32) -> () [on_resume, aura_web_resume_slot]
  // Type 2: () -> i32           [batch_ptr, batch_len, error]
  // Type 3: (i32) -> i32        [alloc_event, grow_pages]
  const typeSec = section(1, [
    4,
    0x60, 2, 0x7f, 0x7f, 1, 0x7f,
    0x60, 3, 0x7f, 0x7f, 0x7f, 0,
    0x60, 0, 1, 0x7f,
    0x60, 1, 0x7f, 1, 0x7f,
  ]);

  // Imports:
  // func 0: env.on_event (type 0)
  // func 1: env.on_resume (type 1)
  // func 2: env.get_batch_ptr (type 2)
  // func 3: env.get_batch_len (type 2)
  const importSec = section(2, [
    4,
    ...encStr("env"), ...encStr("on_event"), 0x00, 0,
    ...encStr("env"), ...encStr("on_resume"), 0x00, 1,
    ...encStr("env"), ...encStr("get_batch_ptr"), 0x00, 2,
    ...encStr("env"), ...encStr("get_batch_len"), 0x00, 2,
  ]);

  // Defined functions (indices 4..9):
  // func 4: aura_web_alloc_event (type 3)
  // func 5: aura_web_dispatch_event (type 0)
  // func 6: aura_web_batch_ptr (type 2)
  // func 7: aura_web_batch_len (type 2)
  // func 8: aura_web_resume_slot (type 1)
  // func 9: aura_web_error (type 2)
  // func 10: aura_web_grow_pages (type 3)
  const funcSec = section(3, [7, 3, 0, 2, 2, 1, 2, 3]);

  // Memory: min 2 pages (128 KiB), max 16 pages (1 MiB)
  const memSec = section(5, [1, 0x01, 2, 16]);

  // Global 0: mut i32 last_error = 0
  const globalSec = section(6, [1, 0x7f, 0x01, 0x41, 0x00, 0x0b]);

  const exportSec = section(7, [
    8,
    ...encStr("memory"), 0x02, 0,
    ...encStr("aura_web_alloc_event"), 0x00, 4,
    ...encStr("aura_web_dispatch_event"), 0x00, 5,
    ...encStr("aura_web_batch_ptr"), 0x00, 6,
    ...encStr("aura_web_batch_len"), 0x00, 7,
    ...encStr("aura_web_resume_slot"), 0x00, 8,
    ...encStr("aura_web_error"), 0x00, 9,
    ...encStr("aura_web_grow_pages"), 0x00, 10,
  ]);

  function fnBody(locals, instrs) {
    const body = [...locals, ...instrs, 0x0b];
    return [...uleb128(body.length), ...body];
  }

  // func 4: aura_web_alloc_event(len) -> if len > EVENT_ARENA_CAP return 0 else EVENT_ARENA_PTR
  const f4 = fnBody([0], [
    0x20, 0, // local.get 0
    0x41, ...sleb128(EVENT_ARENA_CAP),
    0x4b, // i32.gt_u
    0x04, 0x7f, // if -> i32
      0x41, ...sleb128(ERR_BUDGET_EXCEEDED),
      0x24, 0, // global.set 0
      0x41, 0,
    0x05, // else
      0x41, ...sleb128(EVENT_ARENA_PTR),
    0x0b,
  ]);

  // func 5: aura_web_dispatch_event(ptr, len) -> validates len >= EVENT_HEADER_BYTES, magic == 0x41574531, ver == 1 in Wasm!
  const f5 = fnBody([0], [
    // if len < EVENT_HEADER_BYTES -> set err=3, return DISPATCH_FAULT
    0x20, 1,
    0x41, ...sleb128(EVENT_HEADER_BYTES),
    0x49, // i32.lt_u
    0x04, 0x40,
      0x41, ...sleb128(ERR_TRUNCATED_WIRE),
      0x24, 0,
      0x41, ...sleb128(DISPATCH_FAULT_I32),
      0x0f, // return
    0x0b,
    // if i32.load(ptr) != EVENT_MAGIC -> set err=1, return DISPATCH_FAULT
    0x20, 0,
    0x28, 2, ...uleb128(EVT_OFF_MAGIC), // i32.load align=4
    0x41, ...sleb128(EVENT_MAGIC),
    0x47, // i32.ne
    0x04, 0x40,
      0x41, ...sleb128(ERR_BAD_MAGIC),
      0x24, 0,
      0x41, ...sleb128(DISPATCH_FAULT_I32),
      0x0f,
    0x0b,
    // if i32.load16_u(ptr + 4) != 1 -> set err=2, return DISPATCH_FAULT
    0x20, 0,
    0x2f, 1, ...uleb128(EVT_OFF_VERSION), // i32.load16_u align=2
    0x41, ...sleb128(PROTOCOL_VERSION),
    0x47,
    0x04, 0x40,
      0x41, ...sleb128(ERR_BAD_VERSION),
      0x24, 0,
      0x41, ...sleb128(DISPATCH_FAULT_I32),
      0x0f,
    0x0b,
    // if the payload length is over budget -> set ERR_BUDGET_EXCEEDED, return DISPATCH_FAULT
    0x20, 0,
    0x28, 2, ...uleb128(EVT_OFF_PAYLOAD_LEN),
    0x41, ...sleb128(MAX_EVENT_PAYLOAD_BYTES),
    0x4b, // i32.gt_u
    0x04, 0x40,
      0x41, ...sleb128(ERR_BUDGET_EXCEEDED),
      0x24, 0,
      0x41, ...sleb128(DISPATCH_FAULT_I32),
      0x0f,
    0x0b,
    // if header + payload length != len -> set ERR_TRUNCATED_WIRE, return DISPATCH_FAULT
    0x20, 0,
    0x28, 2, ...uleb128(EVT_OFF_PAYLOAD_LEN),
    0x41, ...sleb128(EVENT_HEADER_BYTES),
    0x6a, // i32.add
    0x20, 1,
    0x47, // i32.ne
    0x04, 0x40,
      0x41, ...sleb128(ERR_TRUNCATED_WIRE),
      0x24, 0,
      0x41, ...sleb128(DISPATCH_FAULT_I32),
      0x0f,
    0x0b,
    // Clear error and call env.on_event(ptr, len)
    0x41, 0,
    0x24, 0,
    0x20, 0,
    0x20, 1,
    0x10, 0, // call 0
  ]);

  const f6 = fnBody([0], [0x10, 2]); // call get_batch_ptr
  const f7 = fnBody([0], [0x10, 3]); // call get_batch_len
  const f8 = fnBody([0], [0x20, 0, 0x20, 1, 0x20, 2, 0x10, 1]); // call on_resume
  const f9 = fnBody([0], [0x23, 0]); // global.get 0
  const f10 = fnBody([0], [0x20, 0, 0x40, 0x00]); // memory.grow 0

  const codeSec = section(10, [
    7,
    ...f4,
    ...f5,
    ...f6,
    ...f7,
    ...f8,
    ...f9,
    ...f10,
  ]);

  return new Uint8Array([
    0x00, 0x61, 0x73, 0x6d,
    0x01, 0x00, 0x00, 0x00,
    ...typeSec,
    ...importSec,
    ...funcSec,
    ...memSec,
    ...globalSec,
    ...exportSec,
    ...codeSec,
  ]);
}

let cachedWasmModule = null;

export function instantiateAuraWebSession({
  documentRef,
  rootElement,
  session = new WebDomSessionRuntime(),
  onFrameInspected = null,
}) {
  if (!cachedWasmModule) {
    cachedWasmModule = new WebAssembly.Module(compileAuraWebKernelWasmBytes());
  }

  let activeBatchPtr = BATCH_ARENA_PTR;
  let activeBatchLen = 0;
  let instance = null;

  const imports = {
    env: {
      on_event(ptr, _len) {
        const mem = instance.exports.memory;
        const u8 = new Uint8Array(mem.buffer);
        const dv = new DataView(mem.buffer);
        const kindCode = dv.getUint16(ptr + EVT_OFF_KIND, true);
        const targetSlot = dv.getUint32(ptr + EVT_OFF_TARGET_SLOT, true);
        const targetGen = dv.getUint32(ptr + EVT_OFF_TARGET_GEN, true);
        const detailA = dv.getUint32(ptr + EVT_OFF_DETAIL_A, true);
        const payloadLen = dv.getUint32(ptr + EVT_OFF_PAYLOAD_LEN, true);
        const payloadText =
          payloadLen > 0
            ? UTF8_DEC.decode(
                u8.subarray(
                  ptr + EVENT_HEADER_BYTES,
                  ptr + EVENT_HEADER_BYTES + payloadLen
                )
              )
            : "";

        const res = session.dispatchDecodedEvent(
          kindCode,
          targetSlot,
          targetGen,
          detailA,
          payloadText
        );
        if (res.hasBatch) {
          const written = session.writeBatchToMemory(mem, BATCH_ARENA_PTR);
          activeBatchPtr = written.batchPtr;
          activeBatchLen = written.batchLen;
        } else {
          activeBatchLen = 0;
        }
        return res.flags >>> 0;
      },
      on_resume(slot, gen, mask) {
        session.attachResumedSlot(slot >>> 0, gen >>> 0, mask >>> 0);
      },
      get_batch_ptr() {
        return activeBatchPtr >>> 0;
      },
      get_batch_len() {
        return activeBatchLen >>> 0;
      },
    },
  };

  instance = new WebAssembly.Instance(cachedWasmModule, imports);

  const host = new AuraWebHost({
    documentRef,
    rootElement,
    wasmExports: instance.exports,
    onBatchApplied(meta) {
      if (typeof onFrameInspected === "function") {
        const decoded = inspectAwb1Frame(
          instance.exports.memory.buffer,
          meta.batchPtr,
          meta.batchByteLen
        );
        onFrameInspected(decoded, meta);
      }
    },
  });

  function commitToHost() {
    const written = session.writeBatchToMemory(instance.exports.memory, BATCH_ARENA_PTR);
    activeBatchPtr = written.batchPtr;
    activeBatchLen = written.batchLen;
    return host.applyBatchFromMemory(written.batchPtr, written.batchLen);
  }

  return {
    session,
    host,
    wasmInstance: instance,
    wasmExports: instance.exports,
    commitToHost,
    growMemory(deltaPages = 1) {
      const prevPages = instance.exports.aura_web_grow_pages(deltaPages);
      host.refreshMemoryViews();
      return {
        prevPages,
        currentPages: instance.exports.memory.buffer.byteLength / 65536,
        byteLength: instance.exports.memory.buffer.byteLength,
      };
    },
  };
}

// ---------------------------------------------------------------------------
// 6. @vesper/aura-web-ui Component Library Primitives & Widgets
// ---------------------------------------------------------------------------
export const AuraWebUi = Object.freeze({
  mountBox(sess, parent, { tag = TAG_DIV, className = "", id = "", role = "", ariaLabel = "", text = "" } = {}) {
    const h = sess.mountElement(parent, tag);
    if (className) sess.setAttr(h, ATTR_CLASS, className);
    if (id) sess.setAttr(h, ATTR_ID, id);
    if (role) sess.setAttr(h, ATTR_ROLE, role);
    if (ariaLabel) sess.setAttr(h, ATTR_ARIA_LABEL, ariaLabel);
    if (text) sess.setText(h, text);
    return h;
  },

  mountAppShell(sess, parent, { theme = "dusk", brandTitle = "Vesper Observatory", clusterBadge = "", navLabel = "Primary navigation" } = {}) {
    const root = AuraWebUi.mountBox(sess, parent, {
      tag: TAG_DIV,
      className: `aw-shell aw-theme-${theme}`,
    });
    const topbar = AuraWebUi.mountBox(sess, root, {
      tag: TAG_HEADER,
      className: "aw-topbar",
    });
    const brandGroup = AuraWebUi.mountBox(sess, topbar, {
      tag: TAG_DIV,
      className: "aw-brand-group",
    });
    const brandMark = AuraWebUi.mountBox(sess, brandGroup, {
      tag: TAG_SPAN,
      className: "aw-brand-mark",
      ariaLabel: "",
    });
    sess.setAttr(brandMark, ATTR_ARIA_HIDDEN, "true");
    const brand = AuraWebUi.mountBox(sess, brandGroup, {
      tag: TAG_SPAN,
      className: "aw-brand",
      text: brandTitle,
    });
    let badgeHandle = null;
    if (clusterBadge) {
      badgeHandle = AuraWebUi.mountBadge(sess, brandGroup, {
        tone: "positive",
        label: clusterBadge,
      });
    }
    const topActions = AuraWebUi.mountBox(sess, topbar, {
      tag: TAG_DIV,
      className: "aw-topbar-actions",
    });

    const bodyGrid = AuraWebUi.mountBox(sess, root, {
      tag: TAG_DIV,
      className: "aw-shell-body",
    });
    const sidebar = AuraWebUi.mountBox(sess, bodyGrid, {
      tag: TAG_NAV,
      className: "aw-sidebar",
      ariaLabel: navLabel,
    });
    const mainArea = AuraWebUi.mountBox(sess, bodyGrid, {
      tag: TAG_MAIN,
      className: "aw-main",
    });

    return { root, topbar, brand, badgeHandle, topActions, sidebar, mainArea };
  },

  mountSidebarNav(sess, sidebar, { heading = "", items = [], onSelect = null } = {}) {
    if (heading) {
      AuraWebUi.mountBox(sess, sidebar, {
        tag: TAG_P,
        className: "aw-nav-heading",
        text: heading,
      });
    }
    const list = AuraWebUi.mountBox(sess, sidebar, {
      tag: TAG_UL,
      className: "aw-nav-list",
    });
    const buttons = [];
    items.forEach((item, index) => {
      if (!item.label || !String(item.label).trim()) {
        throw new Error("WebFault::WcagMissingLabel: sidebar item requires label");
      }
      const li = AuraWebUi.mountBox(sess, list, {
        tag: TAG_LI,
        className: "aw-nav-item",
      });
      const btn = AuraWebUi.mountBox(sess, li, {
        tag: TAG_BUTTON,
        className: item.active ? "aw-nav-btn aw-nav-active" : "aw-nav-btn",
        ariaLabel: item.label,
      });
      sess.setAttr(btn, ATTR_TYPE, "button");
      sess.setAttr(btn, ATTR_ARIA_SELECTED, item.active ? "true" : "false");

      const lbl = AuraWebUi.mountBox(sess, btn, {
        tag: TAG_SPAN,
        className: "aw-nav-label",
        text: item.label,
      });
      let countEl = null;
      if (item.count !== undefined && item.count !== "") {
        countEl = AuraWebUi.mountBox(sess, btn, {
          tag: TAG_SPAN,
          className: "aw-nav-count",
          text: String(item.count),
        });
      }
      sess.onEvent(btn, LISTEN_CLICK_BIT, () => {
        buttons.forEach((entry, idx) => {
          const active = idx === index;
          sess.setAttr(
            entry.btn,
            ATTR_CLASS,
            active ? "aw-nav-btn aw-nav-active" : "aw-nav-btn"
          );
          sess.setAttr(entry.btn, ATTR_ARIA_SELECTED, active ? "true" : "false");
        });
        if (onSelect) onSelect(item.id, index);
      });
      buttons.push({ id: item.id, btn, lbl, countEl });
    });
    return { list, buttons };
  },

  mountSurfaceCard(sess, parent, { id = "", title = "", subtitle = "", className = "" } = {}) {
    const card = AuraWebUi.mountBox(sess, parent, {
      tag: TAG_SECTION,
      id,
      className: className ? `aw-card ${className}` : "aw-card",
    });
    let head = null;
    let titleEl = null;
    let actions = null;
    if (title) {
      head = AuraWebUi.mountBox(sess, card, {
        tag: TAG_DIV,
        className: "aw-card-head",
      });
      const titleWrap = AuraWebUi.mountBox(sess, head, {
        tag: TAG_DIV,
        className: "aw-card-titles",
      });
      titleEl = AuraWebUi.mountBox(sess, titleWrap, {
        tag: TAG_H2,
        className: "aw-card-title",
        text: title,
      });
      if (subtitle) {
        AuraWebUi.mountBox(sess, titleWrap, {
          tag: TAG_P,
          className: "aw-card-subtitle",
          text: subtitle,
        });
      }
      actions = AuraWebUi.mountBox(sess, head, {
        tag: TAG_DIV,
        className: "aw-card-actions",
      });
    }
    const body = AuraWebUi.mountBox(sess, card, {
      tag: TAG_DIV,
      className: "aw-card-body",
    });
    return { card, head, titleEl, actions, body };
  },

  mountButton(sess, parent, { label = "", ariaLabel = "", variant = "secondary", disabled = false, onClick = null } = {}) {
    if (!String(label).trim() && !String(ariaLabel).trim()) {
      sess.lastFault = ERR_WCAG_MISSING_LABEL;
      throw new Error("WebFault::WcagMissingLabel: button requires visible text or aria-label");
    }
    const btn = AuraWebUi.mountBox(sess, parent, {
      tag: TAG_BUTTON,
      className: `aw-btn aw-btn-${variant}`,
      ariaLabel,
      text: label,
    });
    sess.setAttr(btn, ATTR_TYPE, "button");
    if (disabled) {
      sess.setBoolProp(btn, PROP_DISABLED, true);
    }
    sess.onEvent(btn, LISTEN_CLICK_BIT, (ev) => {
      if (onClick) return onClick(ev, btn);
      return DISPATCH_OK;
    });
    return btn;
  },

  mountTextField(sess, parent, { id, type = "text", label, placeholder = "", value = "", hint = "", onInput = null } = {}) {
    if (!id || !String(label ?? "").trim()) {
      sess.lastFault = ERR_WCAG_MISSING_LABEL;
      throw new Error("WebFault::WcagMissingLabel: text field requires id and label");
    }
    const wrapper = AuraWebUi.mountBox(sess, parent, {
      tag: TAG_DIV,
      className: "aw-field",
    });
    const labelEl = AuraWebUi.mountBox(sess, wrapper, {
      tag: TAG_LABEL,
      className: "aw-field-label",
      text: label,
    });
    sess.setAttr(labelEl, ATTR_FOR, id);

    const inputEl = AuraWebUi.mountBox(sess, wrapper, {
      tag: TAG_INPUT,
      id,
      className: "aw-input",
      ariaLabel: label,
    });
    sess.setAttr(inputEl, ATTR_NAME, id);
    sess.setAttr(inputEl, ATTR_TYPE, type);
    if (placeholder) {
      sess.setAttr(inputEl, ATTR_PLACEHOLDER, placeholder);
    }
    sess.syncControlledValue(inputEl, value);

    const hintEl = AuraWebUi.mountBox(sess, wrapper, {
      tag: TAG_SPAN,
      className: "aw-field-hint",
      text: hint,
    });

    sess.onEvent(inputEl, LISTEN_INPUT_BIT, (ev) => {
      if (onInput) {
        onInput(ev.payloadText, { wrapper, labelEl, inputEl, hintEl });
      }
    });

    return {
      wrapper,
      labelEl,
      inputEl,
      hintEl,
      setValue(nextVal) {
        return sess.syncControlledValue(inputEl, nextVal);
      },
      setHint(nextHint, isError = false) {
        sess.setAttr(
          hintEl,
          ATTR_CLASS,
          isError ? "aw-field-hint aw-tone-critical" : "aw-field-hint"
        );
        sess.setText(hintEl, nextHint);
      },
    };
  },

  mountSwitch(sess, parent, { label, checked = false, onToggle = null } = {}) {
    if (!String(label ?? "").trim()) {
      sess.lastFault = ERR_WCAG_MISSING_LABEL;
      throw new Error("WebFault::WcagMissingLabel: switch requires label");
    }
    let state = Boolean(checked);
    const btn = AuraWebUi.mountBox(sess, parent, {
      tag: TAG_BUTTON,
      role: "switch",
      ariaLabel: label,
      className: state ? "aw-switch aw-switch-on" : "aw-switch",
    });
    sess.setAttr(btn, ATTR_TYPE, "button");
    sess.setAttr(btn, ATTR_ARIA_CHECKED, state ? "true" : "false");
    sess.setBoolProp(btn, PROP_CHECKED, state);

    const track = AuraWebUi.mountBox(sess, btn, {
      tag: TAG_SPAN,
      className: "aw-switch-track",
    });
    const thumb = AuraWebUi.mountBox(sess, track, {
      tag: TAG_SPAN,
      className: "aw-switch-thumb",
    });
    const labelEl = AuraWebUi.mountBox(sess, btn, {
      tag: TAG_SPAN,
      className: "aw-switch-label",
      text: label,
    });

    function setChecked(next) {
      state = Boolean(next);
      sess.setAttr(btn, ATTR_CLASS, state ? "aw-switch aw-switch-on" : "aw-switch");
      sess.setAttr(btn, ATTR_ARIA_CHECKED, state ? "true" : "false");
      sess.setBoolProp(btn, PROP_CHECKED, state);
    }

    sess.onEvent(btn, LISTEN_CLICK_BIT, () => {
      setChecked(!state);
      if (onToggle) onToggle(state);
    });

    return { btn, thumb, labelEl, setChecked, isChecked: () => state };
  },

  mountSegmented(sess, parent, { ariaLabel, options, activeId, onChange = null } = {}) {
    if (!String(ariaLabel ?? "").trim() || !Array.isArray(options) || options.length === 0) {
      sess.lastFault = ERR_WCAG_MISSING_LABEL;
      throw new Error("WebFault::WcagMissingLabel: segmented control requires ariaLabel and options");
    }
    let current = activeId ?? options[0].id;
    const group = AuraWebUi.mountBox(sess, parent, {
      tag: TAG_DIV,
      role: "group",
      ariaLabel,
      className: "aw-segmented",
    });
    const buttons = options.map((opt) => {
      const active = opt.id === current;
      const btn = AuraWebUi.mountBox(sess, group, {
        tag: TAG_BUTTON,
        className: active ? "aw-seg-btn aw-seg-active" : "aw-seg-btn",
        text: opt.label,
      });
      sess.setAttr(btn, ATTR_TYPE, "button");
      sess.setAttr(btn, ATTR_ARIA_SELECTED, active ? "true" : "false");
      return { id: opt.id, btn };
    });

    function select(nextId) {
      current = nextId;
      for (const entry of buttons) {
        const active = entry.id === current;
        sess.setAttr(
          entry.btn,
          ATTR_CLASS,
          active ? "aw-seg-btn aw-seg-active" : "aw-seg-btn"
        );
        sess.setAttr(entry.btn, ATTR_ARIA_SELECTED, active ? "true" : "false");
      }
    }

    for (const entry of buttons) {
      sess.onEvent(entry.btn, LISTEN_CLICK_BIT, () => {
        if (entry.id !== current) {
          select(entry.id);
          if (onChange) onChange(entry.id);
        }
      });
    }

    return { group, buttons, select, getSelected: () => current };
  },

  mountTabs(sess, parent, { ariaLabel, tabs, activeId, onChange = null } = {}) {
    if (!String(ariaLabel ?? "").trim() || !Array.isArray(tabs) || tabs.length === 0) {
      sess.lastFault = ERR_WCAG_MISSING_LABEL;
      throw new Error("WebFault::WcagMissingLabel: tabs require ariaLabel and items");
    }
    let current = activeId ?? tabs[0].id;
    const bar = AuraWebUi.mountBox(sess, parent, {
      tag: TAG_DIV,
      role: "tablist",
      ariaLabel,
      className: "aw-tablist",
    });
    const items = tabs.map((tab, index) => {
      if (!tab.label || !tab.panelId) {
        sess.lastFault = ERR_WCAG_MISSING_LABEL;
        throw new Error("WebFault::WcagMissingLabel: each tab requires label and panelId");
      }
      const selected = tab.id === current;
      const btn = AuraWebUi.mountBox(sess, bar, {
        tag: TAG_BUTTON,
        id: tab.tabId || `tab-${tab.id}`,
        role: "tab",
        className: selected ? "aw-tab aw-tab-active" : "aw-tab",
        text: tab.label,
      });
      sess.setAttr(btn, ATTR_TYPE, "button");
      sess.setAttr(btn, ATTR_ARIA_CONTROLS, tab.panelId);
      sess.setAttr(btn, ATTR_ARIA_SELECTED, selected ? "true" : "false");
      return { ...tab, index, btn };
    });

    function activate(nextId, focusTab = false) {
      current = nextId;
      for (const item of items) {
        const selected = item.id === current;
        sess.setAttr(
          item.btn,
          ATTR_CLASS,
          selected ? "aw-tab aw-tab-active" : "aw-tab"
        );
        sess.setAttr(item.btn, ATTR_ARIA_SELECTED, selected ? "true" : "false");
        if (selected && focusTab) {
          sess.focusNode(item.btn);
        }
      }
      if (onChange) onChange(current);
    }

    for (const item of items) {
      sess.onEvent(item.btn, LISTEN_CLICK_BIT | LISTEN_KEYDOWN_BIT, (ev) => {
        if (ev.kindCode === EVT_CLICK) {
          if (item.id !== current) activate(item.id, false);
        } else if (ev.kindCode === EVT_KEYDOWN) {
          if (ev.detailA === 39) {
            const next = items[(item.index + 1) % items.length];
            activate(next.id, true);
            return DISPATCH_PREVENT_DEFAULT;
          }
          if (ev.detailA === 37) {
            const prev = items[(item.index - 1 + items.length) % items.length];
            activate(prev.id, true);
            return DISPATCH_PREVENT_DEFAULT;
          }
        }
        return DISPATCH_OK;
      });
    }

    return { bar, items, activate, getActive: () => current };
  },

  mountBadge(sess, parent, { tone = "neutral", label } = {}) {
    const badge = AuraWebUi.mountBox(sess, parent, {
      tag: TAG_SPAN,
      className: `aw-badge aw-tone-${tone}`,
    });
    const dot = AuraWebUi.mountBox(sess, badge, {
      tag: TAG_SPAN,
      className: "aw-status-dot",
    });
    sess.setAttr(dot, ATTR_ARIA_HIDDEN, "true");
    const textEl = AuraWebUi.mountBox(sess, badge, {
      tag: TAG_SPAN,
      text: label,
    });
    return {
      badge,
      textEl,
      update(nextTone, nextLabel) {
        sess.setAttr(badge, ATTR_CLASS, `aw-badge aw-tone-${nextTone}`);
        sess.setText(textEl, nextLabel);
      },
    };
  },

  mountKpiStat(sess, parent, { label, value, delta, tone = "neutral" } = {}) {
    const card = AuraWebUi.mountBox(sess, parent, {
      tag: TAG_DIV,
      className: "aw-stat-card",
    });
    const labelEl = AuraWebUi.mountBox(sess, card, {
      tag: TAG_P,
      className: "aw-stat-label",
      text: label,
    });
    const valueEl = AuraWebUi.mountBox(sess, card, {
      tag: TAG_DIV,
      className: "aw-stat-value",
      text: value,
    });
    const deltaEl = AuraWebUi.mountBox(sess, card, {
      tag: TAG_P,
      className: `aw-stat-delta aw-tone-${tone}`,
      text: delta,
    });
    return {
      card,
      labelEl,
      valueEl,
      deltaEl,
      update({ value: nextValue, delta: nextDelta, tone: nextTone }) {
        if (nextValue !== undefined) sess.setText(valueEl, nextValue);
        if (nextDelta !== undefined) sess.setText(deltaEl, nextDelta);
        if (nextTone !== undefined) {
          sess.setAttr(deltaEl, ATTR_CLASS, `aw-stat-delta aw-tone-${nextTone}`);
        }
      },
    };
  },

  mountMeterBar(sess, parent, { ariaLabel, percent = 0, trackPx = 220, caption = "" } = {}) {
    if (!String(ariaLabel ?? "").trim()) {
      sess.lastFault = ERR_WCAG_MISSING_LABEL;
      throw new Error("WebFault::WcagMissingLabel: meter bar requires ariaLabel");
    }
    const wrap = AuraWebUi.mountBox(sess, parent, {
      tag: TAG_DIV,
      className: "aw-meter",
    });
    let capEl = null;
    if (caption) {
      capEl = AuraWebUi.mountBox(sess, wrap, {
        tag: TAG_DIV,
        className: "aw-meter-caption",
        text: caption,
      });
    }
    const track = AuraWebUi.mountBox(sess, wrap, {
      tag: TAG_DIV,
      role: "progressbar",
      ariaLabel,
      className: "aw-meter-track",
    });
    sess.setAttr(track, ATTR_STYLE_WIDTH_PX, String(trackPx));
    const fill = AuraWebUi.mountBox(sess, track, {
      tag: TAG_DIV,
      className: "aw-meter-fill",
    });

    function setPercent(pct, nextCaption) {
      const clamped = Math.max(0, Math.min(100, Math.round(pct)));
      const px = Math.round((clamped * trackPx) / 100);
      sess.setAttr(fill, ATTR_STYLE_WIDTH_PX, String(px));
      if (capEl && nextCaption !== undefined) {
        sess.setText(capEl, nextCaption);
      }
    }
    setPercent(percent);
    return { wrap, track, fill, setPercent };
  },

  mountAlertBanner(sess, parent, { tone = "neutral", assertive = false, title, detail } = {}) {
    const banner = AuraWebUi.mountBox(sess, parent, {
      tag: TAG_DIV,
      role: assertive ? "alert" : "status",
      className: `aw-alert aw-tone-${tone}`,
    });
    sess.setAttr(banner, ATTR_ARIA_LIVE, assertive ? "assertive" : "polite");
    const titleEl = AuraWebUi.mountBox(sess, banner, {
      tag: TAG_SPAN,
      className: "aw-alert-title",
      text: title,
    });
    const detailEl = AuraWebUi.mountBox(sess, banner, {
      tag: TAG_SPAN,
      className: "aw-alert-detail",
      text: detail,
    });
    return {
      banner,
      titleEl,
      detailEl,
      update({ tone: nextTone, title: nextTitle, detail: nextDetail }) {
        if (nextTone) sess.setAttr(banner, ATTR_CLASS, `aw-alert aw-tone-${nextTone}`);
        if (nextTitle !== undefined) sess.setText(titleEl, nextTitle);
        if (nextDetail !== undefined) sess.setText(detailEl, nextDetail);
      },
    };
  },

  mountDataTable(sess, parent, { ariaLabel, columns, rows, selectedKey = null, onSort = null, onRowSelect = null } = {}) {
    if (!String(ariaLabel ?? "").trim() || !Array.isArray(columns) || columns.length === 0) {
      sess.lastFault = ERR_WCAG_MISSING_LABEL;
      throw new Error("WebFault::WcagMissingLabel: data table requires ariaLabel and columns");
    }
    const container = AuraWebUi.mountBox(sess, parent, {
      tag: TAG_DIV,
      role: "table",
      ariaLabel,
      className: "aw-table",
    });
    const headRow = AuraWebUi.mountBox(sess, container, {
      tag: TAG_DIV,
      role: "row",
      className: "aw-table-head",
    });
    const headerButtons = columns.map((col) => {
      const btn = AuraWebUi.mountBox(sess, headRow, {
        tag: TAG_BUTTON,
        role: "columnheader",
        className: col.numeric ? "aw-th-btn aw-th-num" : "aw-th-btn",
        text: col.label,
      });
      sess.setAttr(btn, ATTR_TYPE, "button");
      sess.onEvent(btn, LISTEN_CLICK_BIT, () => {
        if (onSort) onSort(col.id);
      });
      return { id: col.id, baseLabel: col.label, numeric: Boolean(col.numeric), btn };
    });

    const body = AuraWebUi.mountBox(sess, container, {
      tag: TAG_DIV,
      className: "aw-table-body",
    });

    const rowMap = new Map();
    let activeOrder = [];
    let activeSelectedKey = selectedKey;

    function mountRowRecord(rowSpec) {
      const selected = rowSpec.key === activeSelectedKey;
      const rowEl = AuraWebUi.mountBox(sess, body, {
        tag: TAG_BUTTON,
        role: "row",
        ariaLabel: `${rowSpec.cells[0]} row`,
        className: selected ? "aw-table-row aw-row-selected" : "aw-table-row",
      });
      sess.setAttr(rowEl, ATTR_TYPE, "button");
      sess.setAttr(rowEl, ATTR_DATA_KEY, String(rowSpec.key));
      sess.setAttr(rowEl, ATTR_ARIA_SELECTED, selected ? "true" : "false");

      const cellHandles = rowSpec.cells.map((cellVal, idx) => {
        const col = columns[idx] || {};
        if (col.isBadge && typeof cellVal === "object") {
          const wrap = AuraWebUi.mountBox(sess, rowEl, {
            tag: TAG_SPAN,
            role: "cell",
            className: "aw-cell aw-cell-status",
          });
          const badge = AuraWebUi.mountBadge(sess, wrap, cellVal);
          return { wrap, badge };
        }
        const cls = col.numeric
          ? "aw-cell aw-cell-num"
          : idx === 0
            ? "aw-cell aw-cell-primary"
            : "aw-cell aw-cell-secondary";
        const span = AuraWebUi.mountBox(sess, rowEl, {
          tag: TAG_SPAN,
          role: "cell",
          className: cls,
          text: String(cellVal),
        });
        return { span };
      });

      sess.onEvent(rowEl, LISTEN_CLICK_BIT, () => {
        setSelectedKey(rec.key);
        if (onRowSelect) onRowSelect(rec.spec);
      });

      const rec = { key: rowSpec.key, handle: rowEl, slot: rowEl.slot, cellHandles, spec: rowSpec };
      rowMap.set(rowSpec.key, rec);
      return rec;
    }

    function setSelectedKey(nextKey) {
      activeSelectedKey = nextKey;
      for (const [k, rec] of rowMap.entries()) {
        const sel = k === activeSelectedKey;
        sess.setAttr(
          rec.handle,
          ATTR_CLASS,
          sel ? "aw-table-row aw-row-selected" : "aw-table-row"
        );
        sess.setAttr(rec.handle, ATTR_ARIA_SELECTED, sel ? "true" : "false");
      }
    }

    for (const r of rows ?? []) {
      const rec = mountRowRecord(r);
      activeOrder.push({ key: rec.key, slot: rec.slot });
    }

    function updateRows(nextRows, sortMeta = null) {
      if (sortMeta) {
        for (const h of headerButtons) {
          const arrow =
            h.id === sortMeta.colId ? (sortMeta.desc ? " ↓" : " ↑") : "";
          sess.setText(h.btn, `${h.baseLabel}${arrow}`);
        }
      }
      const nextKeyed = [];
      for (const r of nextRows) {
        let rec = rowMap.get(r.key);
        if (!rec || !sess.isLive(rec.handle)) {
          rec = mountRowRecord(r);
        } else {
          rec.spec = r;
          r.cells.forEach((cellVal, idx) => {
            const ch = rec.cellHandles[idx];
            if (ch?.badge && typeof cellVal === "object") {
              ch.badge.update(cellVal.tone, cellVal.label);
            } else if (ch?.span) {
              sess.setText(ch.span, String(cellVal));
            }
          });
        }
        nextKeyed.push({ key: rec.key, slot: rec.slot });
      }
      const plan = sess.reconcileKeyedChildren(body, activeOrder, nextKeyed);
      for (const ed of plan.edits) {
        if (ed.kind === KEYED_OP_REMOVE) {
          rowMap.delete(ed.key);
        }
      }
      activeOrder = nextKeyed;
      return plan;
    }

    return {
      container,
      headRow,
      body,
      headerButtons,
      updateRows,
      setSelectedKey,
      getActiveOrder: () => [...activeOrder],
    };
  },

  mountModalDialog(sess, parent, { id = "aw-dialog", title, description, confirmLabel = "Confirm", returnFocusHandle = null, open = false, onConfirm = null, onClose = null } = {}) {
    if (!String(title ?? "").trim() || !String(confirmLabel ?? "").trim()) {
      sess.lastFault = ERR_WCAG_MISSING_LABEL;
      throw new Error("WebFault::WcagMissingLabel: modal dialog requires title and confirmLabel");
    }
    let isOpen = Boolean(open);
    let opener = returnFocusHandle;

    const backdrop = AuraWebUi.mountBox(sess, parent, {
      tag: TAG_DIV,
      className: "aw-modal-backdrop",
    });
    sess.setBoolProp(backdrop, PROP_HIDDEN, !isOpen);

    const dialog = AuraWebUi.mountBox(sess, backdrop, {
      tag: TAG_SECTION,
      id,
      role: "dialog",
      ariaLabel: title,
      className: "aw-modal",
    });
    sess.setAttr(dialog, ATTR_ARIA_EXPANDED, isOpen ? "true" : "false");

    const titleEl = AuraWebUi.mountBox(sess, dialog, {
      tag: TAG_H2,
      className: "aw-modal-title",
      text: title,
    });
    const descEl = AuraWebUi.mountBox(sess, dialog, {
      tag: TAG_P,
      className: "aw-modal-desc",
      text: description,
    });
    const actions = AuraWebUi.mountBox(sess, dialog, {
      tag: TAG_DIV,
      className: "aw-modal-actions",
    });

    function setOpen(nextOpen, triggerHandle = null) {
      if (triggerHandle) opener = triggerHandle;
      isOpen = Boolean(nextOpen);
      sess.setBoolProp(backdrop, PROP_HIDDEN, !isOpen);
      sess.setAttr(dialog, ATTR_ARIA_EXPANDED, isOpen ? "true" : "false");
      if (isOpen) {
        sess.focusNode(confirmBtn);
      } else if (opener && sess.isLive(opener)) {
        sess.focusNode(opener);
      }
    }

    const cancelBtn = AuraWebUi.mountButton(sess, actions, {
      label: "Cancel",
      ariaLabel: "Close dialog",
      variant: "secondary",
      onClick() {
        setOpen(false);
        if (onClose) onClose();
      },
    });
    const confirmBtn = AuraWebUi.mountButton(sess, actions, {
      label: confirmLabel,
      variant: "primary",
      onClick() {
        setOpen(false);
        if (onConfirm) onConfirm();
      },
    });

    sess.onEvent(dialog, LISTEN_KEYDOWN_BIT, (ev) => {
      if (ev.detailA === 27 && isOpen) {
        setOpen(false);
        if (onClose) onClose();
        return DISPATCH_PREVENT_DEFAULT;
      }
      return DISPATCH_OK;
    });

    if (isOpen) {
      sess.focusNode(confirmBtn);
    }

    return {
      backdrop,
      dialog,
      titleEl,
      descEl,
      cancelBtn,
      confirmBtn,
      setOpen,
      isOpen: () => isOpen,
    };
  },
});
