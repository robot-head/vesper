// website/tests/aura-web-host.test.mjs
// End-to-end integration tests for @vesper/aura-web over a real WebAssembly.Instance,
// verifying binary batch decoding, WebAssembly.Memory.prototype.grow buffer-detachment
// refresh, generational (slot, gen) ABA rejection, controlled-input caret preservation,
// template hole cloning, LIS keyed moves, XSS/URI capability confinement, and O(K) SSR resume.

import test from "node:test";
import assert from "node:assert/strict";
import {
  AuraWebHost,
  BATCH_HEADER_BYTES,
  BATCH_MAGIC,
  CMD_FLAG_KEEP_BINDING,
  CMD_FLAG_TEXT_INPUT_SYNC,
  DISPATCH_HAS_BATCH,
  DISPATCH_PREVENT_DEFAULT,
  DISPATCH_STALE_HANDLE,
  EVENT_MAGIC,
  EVT_CLICK,
  EVT_INPUT,
  INITIAL_GENERATION,
  LISTEN_CLICK_BIT,
  LISTEN_INPUT_BIT,
  NAV_FIRST_CHILD,
  NAV_NEXT_SIBLING,
  OP_APPEND_CHILD,
  OP_CLONE_TEMPLATE,
  OP_CREATE_ELEM,
  OP_MOVE_BEFORE,
  OP_NAV_CURSOR,
  OP_REGISTER_TEMPLATE,
  OP_REMOVE_ATTR,
  OP_REMOVE_NODE,
  OP_SELECT_PARENT,
  OP_SET_ATTR,
  OP_SET_EVENTS,
  OP_SET_TEXT,
  OP_SET_VALUE_PROP,
  PATCH_CMD_BYTES,
  PROTOCOL_VERSION,
  ROOT_SLOT,
  SLOT_NONE,
  STR_DESC_BYTES,
  createEarlyEventBuffer,
} from "../aura-web-host.js";

// Minimal deterministic DOM implementation for headless Node verification.
class MockNode {
  constructor(nodeType, tagName = null) {
    this.nodeType = nodeType;
    this.tagName = tagName ? tagName.toUpperCase() : null;
    this.parentNode = null;
    this.children = [];
    this.attributes = new Map();
    this._textContent = "";
    this.listeners = new Map();
    this.value = "";
    this.type = "text";
    this.selectionStart = 0;
    this.selectionEnd = 0;
    this.selectionDirection = "forward";
    this.focused = false;
  }

  get firstChild() {
    return this.children[0] ?? null;
  }

  get nextSibling() {
    if (!this.parentNode) return null;
    const idx = this.parentNode.children.indexOf(this);
    return idx >= 0 && idx + 1 < this.parentNode.children.length
      ? this.parentNode.children[idx + 1]
      : null;
  }

  get textContent() {
    if (this.nodeType === 3) return this._textContent;
    if (this.children.length === 0) return this._textContent;
    return this.children.map((c) => c.textContent).join("");
  }

  set textContent(v) {
    this.children = [];
    this._textContent = String(v);
  }

  setAttribute(k, v) {
    this.attributes.set(k, String(v));
    if (k === "type") {
      this.type = String(v);
    }
  }

  getAttribute(k) {
    return this.attributes.has(k) ? this.attributes.get(k) : null;
  }

  removeAttribute(k) {
    this.attributes.delete(k);
  }

  appendChild(child) {
    if (child.parentNode) {
      child.parentNode.removeChild(child);
    }
    child.parentNode = this;
    this.children.push(child);
    return child;
  }

  insertBefore(child, anchor) {
    if (!anchor) {
      return this.appendChild(child);
    }
    if (child === anchor) {
      return child;
    }
    if (child.parentNode) {
      child.parentNode.removeChild(child);
    }
    const anchorIdx = this.children.indexOf(anchor);
    if (anchorIdx < 0) {
      throw new Error("MockDOM: anchor is not a child of parent");
    }
    child.parentNode = this;
    this.children.splice(anchorIdx, 0, child);
    return child;
  }

  removeChild(child) {
    const idx = this.children.indexOf(child);
    if (idx >= 0) {
      this.children.splice(idx, 1);
      child.parentNode = null;
    }
    return child;
  }

  cloneNode(deep) {
    const copy = new MockNode(this.nodeType, this.tagName ? this.tagName.toLowerCase() : null);
    copy._textContent = this._textContent;
    for (const [k, v] of this.attributes.entries()) {
      copy.setAttribute(k, v);
    }
    if (deep) {
      for (const ch of this.children) {
        copy.appendChild(ch.cloneNode(true));
      }
    }
    return copy;
  }

  setSelectionRange(start, end, dir = "none") {
    if (!["text", "search", "url", "tel", "password"].includes(this.type)) {
      throw new Error("InvalidStateError: setSelectionRange unsupported on input type");
    }
    this.selectionStart = start;
    this.selectionEnd = end;
    this.selectionDirection = dir;
  }

  focus() {
    this.focused = true;
  }

  addEventListener(type, fn, capture = false) {
    const key = `${type}:${Boolean(capture)}`;
    if (!this.listeners.has(key)) {
      this.listeners.set(key, []);
    }
    this.listeners.get(key).push(fn);
  }

  removeEventListener(type, fn, capture = false) {
    const key = `${type}:${Boolean(capture)}`;
    const arr = this.listeners.get(key);
    if (arr) {
      const idx = arr.indexOf(fn);
      if (idx >= 0) arr.splice(idx, 1);
    }
  }

  querySelectorAll(selector) {
    const found = [];
    const visit = (node) => {
      if (selector === "[data-v]" && node.attributes && node.attributes.has("data-v")) {
        found.push(node);
      }
      for (const ch of node.children) {
        visit(ch);
      }
    };
    visit(this);
    return found;
  }
}

function createMockDom() {
  const root = new MockNode(1, "div");
  const doc = {
    createElement(tag) {
      return new MockNode(1, tag);
    },
    createTextNode(txt) {
      const n = new MockNode(3, null);
      n._textContent = String(txt);
      return n;
    },
  };
  return { doc, root };
}

function fireBubblingEvent(root, target, type, extra = {}) {
  let defaultPrevented = false;
  let propagationStopped = false;
  const ev = {
    type,
    target,
    ...extra,
    preventDefault() {
      defaultPrevented = true;
    },
    stopPropagation() {
      propagationStopped = true;
    },
  };
  const handlers = root.listeners.get(`${type}:false`) ?? [];
  for (const h of [...handlers]) {
    h(ev);
    if (propagationStopped) break;
  }
  return { defaultPrevented, propagationStopped };
}

// Encodes an AWB1 binary command batch identical to packages/vesper-aura-web/src/wire.ves.
function encodeBatch({ revision = 1, flags = 0, commands = [], strings = [] }) {
  const encoder = new TextEncoder();
  const utf8Chunks = strings.map((s) => encoder.encode(s));
  const utf8Len = utf8Chunks.reduce((acc, c) => acc + c.byteLength, 0);
  const totalBytes =
    BATCH_HEADER_BYTES +
    commands.length * PATCH_CMD_BYTES +
    strings.length * STR_DESC_BYTES +
    utf8Len;

  const buf = new ArrayBuffer(totalBytes);
  const u8 = new Uint8Array(buf);
  const dv = new DataView(buf);

  dv.setUint32(0, BATCH_MAGIC, true);
  dv.setUint16(4, PROTOCOL_VERSION, true);
  dv.setUint16(6, flags, true);
  dv.setUint32(8, commands.length, true);
  dv.setUint32(12, strings.length, true);
  dv.setUint32(16, utf8Len, true);
  dv.setUint32(20, revision, true);

  let off = BATCH_HEADER_BYTES;
  for (const cmd of commands) {
    u8[off] = cmd.opcode;
    u8[off + 1] = cmd.cmdFlags ?? 0;
    dv.setUint16(off + 2, cmd.code ?? 0, true);
    dv.setUint32(off + 4, cmd.targetSlot >>> 0, true);
    dv.setUint32(off + 8, cmd.targetGen >>> 0, true);
    dv.setUint32(off + 12, (cmd.auxWord ?? 0) >>> 0, true);
    off += PATCH_CMD_BYTES;
  }

  let rel = 0;
  for (const chunk of utf8Chunks) {
    dv.setUint32(off, rel, true);
    dv.setUint32(off + 4, chunk.byteLength, true);
    rel += chunk.byteLength;
    off += STR_DESC_BYTES;
  }

  for (const chunk of utf8Chunks) {
    u8.set(chunk, off);
    off += chunk.byteLength;
  }

  return u8;
}

// Compiles a real core WebAssembly module (binary Wasm MVP bytecode, zero external deps)
// exporting `memory`, `grow_one_page()`, `aura_web_alloc_event(len)`, `aura_web_batch_ptr()`,
// `aura_web_batch_len()`, and `aura_web_dispatch_event(ptr, len)` via an imported callback
// or pure Wasm linear-memory inspection so tests exercise genuine WebAssembly.Memory & exports.
function uleb128(n) {
  const out = [];
  let v = n >>> 0;
  do {
    let b = v & 0x7f;
    v >>>= 7;
    if (v !== 0) b |= 0x80;
    out.push(b);
  } while (v !== 0);
  return out;
}

function wasmStr(s) {
  const bytes = Array.from(new TextEncoder().encode(s));
  return [...uleb128(bytes.length), ...bytes];
}

function wasmSec(id, payload) {
  return [id, ...uleb128(payload.length), ...payload];
}

async function instantiateRealWasmGuest(onDispatchInGuest, onResumeInGuest = () => {}) {
  const typeSec = wasmSec(1, [
    4,
    0x60, 2, 0x7f, 0x7f, 1, 0x7f,       // type 0: (i32, i32) -> i32
    0x60, 1, 0x7f, 1, 0x7f,             // type 1: (i32) -> i32
    0x60, 0, 1, 0x7f,                   // type 2: () -> i32
    0x60, 3, 0x7f, 0x7f, 0x7f, 0,       // type 3: (i32, i32, i32) -> ()
  ]);
  const importSec = wasmSec(2, [
    2,
    ...wasmStr("env"), ...wasmStr("host_on_event"), 0x00, 0x00,
    ...wasmStr("env"), ...wasmStr("host_on_resume"), 0x00, 0x03,
  ]);
  const funcSec = wasmSec(3, [6, 1, 2, 2, 0, 1, 3]);
  const memSec = wasmSec(5, [1, 0x00, 1]);
  const exportSec = wasmSec(7, [
    7,
    ...wasmStr("memory"), 0x02, 0,
    ...wasmStr("aura_web_alloc_event"), 0x00, 2,
    ...wasmStr("aura_web_batch_ptr"), 0x00, 3,
    ...wasmStr("aura_web_batch_len"), 0x00, 4,
    ...wasmStr("aura_web_dispatch_event"), 0x00, 5,
    ...wasmStr("grow_pages"), 0x00, 6,
    ...wasmStr("aura_web_resume_slot"), 0x00, 7,
  ]);
  const bodies = [
    [0x00, 0x41, 0x80, 0x20, 0x0b],                         // alloc_event -> 4096
    [0x00, 0x41, 0x00, 0x28, 0x02, 0x00, 0x0b],             // batch_ptr
    [0x00, 0x41, 0x04, 0x28, 0x02, 0x00, 0x0b],             // batch_len
    [0x00, 0x20, 0x00, 0x20, 0x01, 0x10, 0x00, 0x0b],       // dispatch_event -> import 0
    [0x00, 0x20, 0x00, 0x40, 0x00, 0x0b],                   // grow_pages
    [0x00, 0x20, 0x00, 0x20, 0x01, 0x20, 0x02, 0x10, 0x01, 0x0b], // resume_slot -> import 1
  ];
  const codePayload = [bodies.length];
  for (const b of bodies) {
    codePayload.push(...uleb128(b.length), ...b);
  }
  const codeSec = wasmSec(10, codePayload);

  const wasmBytes = new Uint8Array([
    0x00, 0x61, 0x73, 0x6d,
    0x01, 0x00, 0x00, 0x00,
    ...typeSec,
    ...importSec,
    ...funcSec,
    ...memSec,
    ...exportSec,
    ...codeSec,
  ]);

  let exportsRef = null;
  const { instance } = await WebAssembly.instantiate(wasmBytes, {
    env: {
      host_on_event(ptr, len) {
        return onDispatchInGuest(exportsRef, ptr >>> 0, len >>> 0);
      },
      host_on_resume(slot, gen, mask) {
        onResumeInGuest(slot >>> 0, gen >>> 0, mask >>> 0);
      },
    },
  });
  exportsRef = instance.exports;
  return instance.exports;
}

function stageBatchInGuest(wasmExports, batchBytes, targetAddr = 8192) {
  const u8 = new Uint8Array(wasmExports.memory.buffer);
  const dv = new DataView(wasmExports.memory.buffer);
  u8.set(batchBytes, targetAddr);
  dv.setUint32(0, targetAddr, true);
  dv.setUint32(4, batchBytes.byteLength, true);
}

test("mounts binary batch, survives memory.grow detachment, and decodes ASCII + Unicode strings", async () => {
  const { doc, root } = createMockDom();
  let count = 0;

  const wasmExports = await instantiateRealWasmGuest((exp, ptr, len) => {
    const dv = new DataView(exp.memory.buffer);
    assert.equal(dv.getUint32(ptr, true), EVENT_MAGIC);
    const slot = dv.getUint32(ptr + 8, true);
    const gen = dv.getUint32(ptr + 12, true);
    if (slot !== 3 || gen !== 1) {
      return DISPATCH_STALE_HANDLE;
    }
    // Grow Wasm memory by 2 pages mid-dispatch to detach previous ArrayBuffer views!
    exp.grow_pages(2);
    count += 1;
    const patch = encodeBatch({
      revision: 2,
      commands: [
        { opcode: OP_SET_TEXT, targetSlot: 2, targetGen: 1, auxWord: 0 },
      ],
      strings: [`Count: ${count} — λ Vesper`],
    });
    stageBatchInGuest(exp, patch, 70000); // Placed in newly grown 2nd page!
    return DISPATCH_PREVENT_DEFAULT | DISPATCH_HAS_BATCH;
  });

  const host = new AuraWebHost({ documentRef: doc, rootElement: root, wasmExports });
  host.installEventDelegation();

  const initBatch = encodeBatch({
    revision: 1,
    commands: [
      { opcode: OP_CREATE_ELEM, code: 5, targetSlot: 1, targetGen: 1 }, // <main>
      { opcode: OP_SET_ATTR, code: 1, targetSlot: 1, targetGen: 1, auxWord: 0 }, // class
      { opcode: OP_APPEND_CHILD, targetSlot: ROOT_SLOT, targetGen: 1, auxWord: 1 },
      { opcode: OP_CREATE_ELEM, code: 2, targetSlot: 2, targetGen: 1 }, // <span>
      { opcode: OP_SET_TEXT, targetSlot: 2, targetGen: 1, auxWord: 1 },
      { opcode: OP_APPEND_CHILD, targetSlot: 1, targetGen: 1, auxWord: 2 },
      { opcode: OP_CREATE_ELEM, code: 3, targetSlot: 3, targetGen: 1 }, // <button>
      { opcode: OP_SET_ATTR, code: 4, targetSlot: 3, targetGen: 1, auxWord: 2 }, // aria-label
      { opcode: OP_SET_EVENTS, code: LISTEN_CLICK_BIT, targetSlot: 3, targetGen: 1, auxWord: LISTEN_CLICK_BIT },
      { opcode: OP_APPEND_CHILD, targetSlot: 1, targetGen: 1, auxWord: 3 },
    ],
    strings: ["vesper-shell", "Count: 0", "Increment counter"],
  });

  stageBatchInGuest(wasmExports, initBatch);
  host.applyBatchFromMemory(wasmExports.aura_web_batch_ptr(), wasmExports.aura_web_batch_len());

  const mainEl = root.children[0];
  assert.equal(mainEl.tagName, "MAIN");
  assert.equal(mainEl.getAttribute("class"), "vesper-shell");
  assert.equal(mainEl.children[0].textContent, "Count: 0");

  const btnEl = mainEl.children[1];
  const clickRes = fireBubblingEvent(root, btnEl, "click");
  assert.equal(clickRes.defaultPrevented, true);
  assert.equal(mainEl.children[0].textContent, "Count: 1 — λ Vesper");
});

test("rejects stale generational ABA events and preserves controlled input selection range", async () => {
  const { doc, root } = createMockDom();
  const receivedEvents = [];

  const wasmExports = await instantiateRealWasmGuest((exp, ptr, len) => {
    const dv = new DataView(exp.memory.buffer);
    const u8 = new Uint8Array(exp.memory.buffer);
    const kind = dv.getUint16(ptr + 6, true);
    const slot = dv.getUint32(ptr + 8, true);
    const gen = dv.getUint32(ptr + 12, true);
    const payloadLen = dv.getUint32(ptr + 20, true);
    const text = new TextDecoder().decode(u8.subarray(ptr + 24, ptr + 24 + payloadLen));
    receivedEvents.push({ kind, slot, gen, text });

    if (slot === 1 && gen !== 2) {
      return DISPATCH_STALE_HANDLE;
    }
    if (kind === EVT_INPUT && slot === 2) {
      // Canonicalize input text to uppercase while preserving user's caret in the middle!
      const normalized = encodeBatch({
        revision: 4,
        commands: [
          {
            opcode: OP_SET_VALUE_PROP,
            cmdFlags: CMD_FLAG_TEXT_INPUT_SYNC,
            targetSlot: 2,
            targetGen: 1,
            auxWord: 0,
          },
        ],
        strings: [text.toUpperCase()],
      });
      stageBatchInGuest(exp, normalized);
      return DISPATCH_HAS_BATCH;
    }
    return 0;
  });

  const host = new AuraWebHost({ documentRef: doc, rootElement: root, wasmExports });
  host.installEventDelegation();

  // Mount button at (slot 1, gen 1), unmount it, then remount a new button at (slot 1, gen 2) + input at (slot 2, gen 1).
  const b1 = encodeBatch({
    revision: 1,
    commands: [
      { opcode: OP_CREATE_ELEM, code: 3, targetSlot: 1, targetGen: 1 },
      { opcode: OP_SET_EVENTS, code: LISTEN_CLICK_BIT, targetSlot: 1, targetGen: 1, auxWord: 0 },
      { opcode: OP_APPEND_CHILD, targetSlot: ROOT_SLOT, targetGen: 1, auxWord: 1 },
    ],
    strings: [],
  });
  stageBatchInGuest(wasmExports, b1);
  host.applyBatchFromMemory(wasmExports.aura_web_batch_ptr(), wasmExports.aura_web_batch_len());

  const b2 = encodeBatch({
    revision: 2,
    commands: [
      { opcode: OP_REMOVE_NODE, targetSlot: 1, targetGen: 1 },
      { opcode: OP_CREATE_ELEM, code: 3, targetSlot: 1, targetGen: 2 },
      { opcode: OP_SET_EVENTS, code: LISTEN_CLICK_BIT, targetSlot: 1, targetGen: 2, auxWord: 0 },
      { opcode: OP_APPEND_CHILD, targetSlot: ROOT_SLOT, targetGen: 1, auxWord: 1 },
      { opcode: OP_CREATE_ELEM, code: 4, targetSlot: 2, targetGen: 1 }, // <input>
      { opcode: OP_SET_EVENTS, code: LISTEN_INPUT_BIT, targetSlot: 2, targetGen: 1, auxWord: 0 },
      { opcode: OP_APPEND_CHILD, targetSlot: ROOT_SLOT, targetGen: 1, auxWord: 2 },
    ],
    strings: [],
  });
  stageBatchInGuest(wasmExports, b2);
  host.applyBatchFromMemory(wasmExports.aura_web_batch_ptr(), wasmExports.aura_web_batch_len());

  // Stale manual dispatch for (slot 1, gen 1) returns DISPATCH_STALE_HANDLE.
  const staleStatus = host.dispatchEventToWasm(EVT_CLICK, 1, 1);
  assert.equal(staleStatus, DISPATCH_STALE_HANDLE);

  // Controlled input typing at caret offset 3 ("ves|per") keeps caret at 3 after uppercase normalization ("VES|PER")!
  const inputNode = root.children[1];
  inputNode.value = "vesper";
  inputNode.setSelectionRange(3, 3, "forward");
  fireBubblingEvent(root, inputNode, "input");

  assert.equal(inputNode.value, "VESPER");
  assert.equal(inputNode.selectionStart, 3);
  assert.equal(inputNode.selectionEnd, 3);
});

test("clones static templates with cursor hole binding, preserves node identity on LIS moves, and blocks XSS sinks", async () => {
  const { doc, root } = createMockDom();
  const wasmExports = await instantiateRealWasmGuest(() => 0);
  const host = new AuraWebHost({ documentRef: doc, rootElement: root, wasmExports });

  const tplJson = JSON.stringify({
    tag: 7, // <section>
    attrs: [[1, "card"]],
    children: [
      { tag: 14, children: ["Topic"] }, // <h2>Topic</h2>
      { tag: 2, children: ["0"] },      // <span>0</span> (dynamic hole: firstChild -> nextSibling)
    ],
  });

  const batch = encodeBatch({
    revision: 1,
    commands: [
      { opcode: OP_REGISTER_TEMPLATE, code: 1, targetSlot: 0, targetGen: 0, auxWord: 0 },
      { opcode: OP_CLONE_TEMPLATE, code: 1, targetSlot: 10, targetGen: 1 },
      { opcode: OP_NAV_CURSOR, code: NAV_FIRST_CHILD, targetSlot: 11, targetGen: 1, auxWord: 1 },
      { opcode: OP_NAV_CURSOR, code: NAV_NEXT_SIBLING, targetSlot: 12, targetGen: 1, auxWord: 1 },
      { opcode: OP_SET_TEXT, targetSlot: 12, targetGen: 1, auxWord: 1 },
      { opcode: OP_APPEND_CHILD, targetSlot: ROOT_SLOT, targetGen: 1, auxWord: 10 },
      // Keyed list container <ul> at slot 20 with three <li> children (21, 22, 23).
      { opcode: OP_CREATE_ELEM, code: 10, targetSlot: 20, targetGen: 1 },
      { opcode: OP_APPEND_CHILD, targetSlot: ROOT_SLOT, targetGen: 1, auxWord: 20 },
      { opcode: OP_CREATE_ELEM, code: 11, targetSlot: 21, targetGen: 1 },
      { opcode: OP_CREATE_ELEM, code: 11, targetSlot: 22, targetGen: 1 },
      { opcode: OP_CREATE_ELEM, code: 11, targetSlot: 23, targetGen: 1 },
      { opcode: OP_APPEND_CHILD, targetSlot: 20, targetGen: 1, auxWord: 21 },
      { opcode: OP_APPEND_CHILD, targetSlot: 20, targetGen: 1, auxWord: 22 },
      { opcode: OP_APPEND_CHILD, targetSlot: 20, targetGen: 1, auxWord: 23 },
    ],
    strings: [tplJson, "42 partitions"],
  });
  stageBatchInGuest(wasmExports, batch);
  host.applyBatchFromMemory(wasmExports.aura_web_batch_ptr(), wasmExports.aura_web_batch_len());

  assert.equal(root.children[0].children[1].textContent, "42 partitions");
  const ul = root.children[1];
  const origLi23 = ul.children[2];
  origLi23.focus();

  // Rotate slot 23 before slot 21 in 1 LIS move: node identity & focus stay intact!
  const moveBatch = encodeBatch({
    revision: 2,
    commands: [
      { opcode: OP_SELECT_PARENT, targetSlot: 20, targetGen: 1 },
      { opcode: OP_MOVE_BEFORE, targetSlot: 23, targetGen: 1, auxWord: 21 },
    ],
    strings: [],
  });
  stageBatchInGuest(wasmExports, moveBatch);
  host.applyBatchFromMemory(wasmExports.aura_web_batch_ptr(), wasmExports.aura_web_batch_len());

  assert.equal(ul.children[0], origLi23);
  assert.equal(ul.children[0].focused, true);

  // Defense-in-depth XSS checks: forbidden <script> tag code 254 and javascript: href throw SecurityFault.
  const xssTagBatch = encodeBatch({
    revision: 3,
    commands: [{ opcode: OP_CREATE_ELEM, code: 254, targetSlot: 30, targetGen: 1 }],
    strings: [],
  });
  stageBatchInGuest(wasmExports, xssTagBatch);
  assert.throws(
    () => host.applyBatchFromMemory(wasmExports.aura_web_batch_ptr(), wasmExports.aura_web_batch_len()),
    /SecurityFault/
  );

  const xssUriBatch = encodeBatch({
    revision: 4,
    commands: [
      { opcode: OP_CREATE_ELEM, code: 18, targetSlot: 31, targetGen: 1 }, // <a>
      { opcode: OP_SET_ATTR, code: 13, targetSlot: 31, targetGen: 1, auxWord: 0 }, // href
    ],
    strings: ["  javascript:alert(document.cookie)"],
  });
  stageBatchInGuest(wasmExports, xssUriBatch);
  assert.throws(
    () => host.applyBatchFromMemory(wasmExports.aura_web_batch_ptr(), wasmExports.aura_web_batch_len()),
    /SecurityFault/
  );
});

test("attaches in O(K) to SSR data-v markers and deterministically replays early pre-Wasm events", async () => {
  const { doc, root } = createMockDom();
  // Simulate server-rendered DOM with 2 static unmarked nodes and 1 interactive marked button (K = 1, N = 3).
  const staticMain = doc.createElement("main");
  const staticSpan = doc.createElement("span");
  staticSpan.textContent = "Server Count: 10";
  const interactiveBtn = doc.createElement("button");
  interactiveBtn.setAttribute("data-v", "5:1");
  interactiveBtn.textContent = "+1";
  staticMain.appendChild(staticSpan);
  staticMain.appendChild(interactiveBtn);
  root.appendChild(staticMain);

  // User clicks twice BEFORE Wasm finishes streaming instantiation!
  const earlyBuf = createEarlyEventBuffer(root);
  fireBubblingEvent(root, interactiveBtn, "click");
  fireBubblingEvent(root, interactiveBtn, "click");
  assert.equal(earlyBuf.size(), 2);

  let serverCount = 10;
  const resumedSlots = [];
  const wasmExports = await instantiateRealWasmGuest((exp, ptr) => {
    const dv = new DataView(exp.memory.buffer);
    const slot = dv.getUint32(ptr + 8, true);
    const gen = dv.getUint32(ptr + 12, true);
    if (slot === 5 && gen === 1) {
      serverCount += 1;
      const patch = encodeBatch({
        revision: serverCount,
        commands: [{ opcode: OP_SET_TEXT, targetSlot: 4, targetGen: 1, auxWord: 0 }],
        strings: [`Server Count: ${serverCount}`],
      });
      stageBatchInGuest(exp, patch);
      return DISPATCH_HAS_BATCH;
    }
    return DISPATCH_STALE_HANDLE;
  }, (slot, gen, mask) => {
    resumedSlots.push([slot, gen, mask]);
  });

  // Mark dynamic text span as slot 4:1 too (so K = 2 dynamic bindings, staticMain untouched).
  staticSpan.setAttribute("data-v", "4:1");

  const host = new AuraWebHost({ documentRef: doc, rootElement: root, wasmExports });
  const resumeResult = host.attachResumable(
    {
      epoch: 99,
      slots: [
        [4, INITIAL_GENERATION, 0, 0],
        [5, INITIAL_GENERATION, LISTEN_CLICK_BIT, LISTEN_CLICK_BIT],
      ],
    },
    earlyBuf
  );

  assert.equal(resumeResult.attachedCount, 2);
  assert.equal(resumedSlots.length, 2);
  assert.equal(resumeResult.replayedCount, 2);
  assert.equal(staticSpan.textContent, "Server Count: 12");
  assert.equal(root.children[0], staticMain); // Static <main> was never re-created!
});

test("replays an early event on an SSR-marked child to the ancestor that subscribes to it", async () => {
  const { doc, root } = createMockDom();
  const button = doc.createElement("button");
  button.setAttribute("data-v", "5:1");
  const label = doc.createElement("span");
  label.setAttribute("data-v", "6:1");
  button.appendChild(label);
  root.appendChild(button);

  const earlyBuf = createEarlyEventBuffer(root);
  fireBubblingEvent(root, label, "click");

  const dispatched = [];
  const wasmExports = await instantiateRealWasmGuest((exp, ptr) => {
    const dv = new DataView(exp.memory.buffer);
    dispatched.push([dv.getUint32(ptr + 8, true), dv.getUint32(ptr + 12, true)]);
    return 0;
  });
  const host = new AuraWebHost({ documentRef: doc, rootElement: root, wasmExports });
  const result = host.attachResumable(
    {
      slots: [
        [5, INITIAL_GENERATION, LISTEN_CLICK_BIT, 0],
        [6, INITIAL_GENERATION, 0, 0],
      ],
    },
    earlyBuf
  );

  assert.equal(result.replayedCount, 1);
  assert.deepEqual(dispatched, [[5, INITIAL_GENERATION]]);
});

test("moves a detached keyed child under another parent and clears a removed width", async () => {
  const { doc, root } = createMockDom();
  const wasmExports = await instantiateRealWasmGuest(() => 0);
  const host = new AuraWebHost({ documentRef: doc, rootElement: root, wasmExports });
  const apply = (commands, strings = []) => {
    stageBatchInGuest(wasmExports, encodeBatch({ commands, strings }));
    host.applyBatchFromMemory(wasmExports.aura_web_batch_ptr(), wasmExports.aura_web_batch_len());
  };
  const at = (opcode, targetSlot, extra = {}) => ({ opcode, targetSlot, targetGen: 1, ...extra });

  apply([
    at(OP_CREATE_ELEM, 1, { code: 1 }),
    at(OP_CREATE_ELEM, 2, { code: 1 }),
    at(OP_CREATE_ELEM, 3, { code: 3 }),
    { opcode: OP_APPEND_CHILD, targetSlot: ROOT_SLOT, targetGen: 1, auxWord: 1 },
    { opcode: OP_APPEND_CHILD, targetSlot: ROOT_SLOT, targetGen: 1, auxWord: 2 },
    at(OP_APPEND_CHILD, 1, { auxWord: 3 }),
    at(OP_SET_ATTR, 3, { code: 17, auxWord: 0 }),
  ], ["80"]);
  const [left, right] = root.children;
  const button = left.children[0];
  button.style = { width: "80px" };

  apply([at(OP_REMOVE_NODE, 3, { cmdFlags: CMD_FLAG_KEEP_BINDING })]);
  assert.equal(left.children.length, 0);
  apply([
    at(OP_SELECT_PARENT, 2),
    at(OP_MOVE_BEFORE, 3, { auxWord: SLOT_NONE }),
    at(OP_REMOVE_ATTR, 3, { code: 17 }),
  ]);
  assert.equal(right.children[0], button);
  assert.equal(button.style.width, "");
});
