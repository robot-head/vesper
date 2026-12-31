// website/tests/aura-web-ui.test.mjs
// End-to-end Node test suite verifying:
//   1. Real WebAssembly guest kernel + AuraWebHost binary AWB1/AWE1 execution & memory.grow recovery
//   2. 3-color push-pull SignalGraphRuntime, Patience LIS diffing, and O(K) resumable SSR
//   3. All @vesper/aura-web-ui accessible components (WCAG AA contrast, labels, tabs, LIS table, modal focus return)
//   4. Interactive Kitchen Sink workbench, Component Gallery, and Vesper Observatory example website
//   5. Website build invariants on website/pages/aura-web.html (zero unlinked <code>, zero duplicate IDs, zero banned status words)

import test from "node:test";
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { resolve } from "node:path";
import { fileURLToPath } from "node:url";

import {
  DISPATCH_FAULT,
  DISPATCH_HAS_BATCH,
  DISPATCH_PREVENT_DEFAULT,
  DISPATCH_STALE_HANDLE,
  EVT_CLICK,
  EVT_INPUT,
  EVENT_HEADER_BYTES,
  EVENT_MAGIC,
  EVT_KEYDOWN,
  EVT_OFF_MAGIC,
  EVT_OFF_PAYLOAD_LEN,
  EVT_OFF_VERSION,
  INITIAL_GENERATION,
  LISTEN_CLICK_BIT,
  MAX_EVENT_PAYLOAD_BYTES,
  PROTOCOL_VERSION,
  ROOT_SLOT,
  createEarlyEventBuffer,
  isSafeUri,
} from "../aura-web-host.js";
import {
  ATTR_FORBIDDEN_ONCLICK,
  ATTR_HREF,
  AURA_WEB_TOKENS,
  AuraWebUi,
  ERR_BAD_MAGIC,
  ERR_BUDGET_EXCEEDED,
  ERR_FORBIDDEN_ATTR,
  ERR_FORBIDDEN_TAG,
  ERR_REENTRANT_SIGNAL,
  ERR_TRUNCATED_WIRE,
  ERR_UNSAFE_URI,
  ERR_WCAG_MISSING_LABEL,
  ERR_WCAG_NESTED_INTERACTIVE,
  escapeSafeJsonString,
  KEYED_OP_MOVE,
  PHASE_FROZEN_NOTIFY,
  PHASE_IDLE,
  SignalGraphRuntime,
  TAG_A,
  TAG_BUTTON,
  TAG_DIV,
  TAG_FORBIDDEN_SCRIPT,
  TAG_MAIN,
  TAG_SPAN,
  computeLisMask,
  instantiateAuraWebSession,
  nestedRadius,
  paletteIsWcagAaCompliant,
  planKeyedEdits,
  renderResumableSsr,
} from "../aura-web-ui.js";
import {
  mountAuraWebShowcase,
  mountComponentGallery,
  mountKitchenSinkWorkbench,
  mountObservatoryExampleApp,
} from "../aura-web-showcase.js";

// Minimal deterministic W3C DOM mock for headless Node verification (zero innerHTML sinks).
class MockNode {
  constructor(nodeType, tagName, ownerDocument) {
    this.nodeType = nodeType;
    this.tagName = tagName ? tagName.toUpperCase() : "";
    this.ownerDocument = ownerDocument;
    this.parentNode = null;
    this.childNodes = [];
    this.attributes = new Map();
    this.listeners = new Map();
    this.style = {};
    this._text = "";
    this.value = "";
    this.type = "text";
    this.disabled = false;
    this.checked = false;
    this.readOnly = false;
    this.required = false;
    this.hidden = false;
    this.selectionStart = 0;
    this.selectionEnd = 0;
    this.selectionDirection = "none";
  }

  get firstChild() {
    return this.childNodes[0] ?? null;
  }

  get nextSibling() {
    if (!this.parentNode) return null;
    const idx = this.parentNode.childNodes.indexOf(this);
    return idx >= 0 && idx + 1 < this.parentNode.childNodes.length
      ? this.parentNode.childNodes[idx + 1]
      : null;
  }

  set className(val) {
    this.setAttribute("class", String(val));
  }

  get className() {
    return this.getAttribute("class") ?? "";
  }

  set id(val) {
    this.setAttribute("id", String(val));
  }

  get id() {
    return this.getAttribute("id") ?? "";
  }

  get textContent() {
    if (this.nodeType === 3) return this._text;
    return this.childNodes.map((c) => c.textContent).join("");
  }

  set textContent(val) {
    const s = String(val ?? "");
    if (this.nodeType === 3) {
      this._text = s;
      return;
    }
    this.replaceChildren();
    if (s.length > 0) {
      this.appendChild(this.ownerDocument.createTextNode(s));
    }
  }

  setAttribute(name, val) {
    if (/^on/i.test(name)) {
      throw new Error(`Security violation: inline event handler attribute ${name}`);
    }
    const str = String(val);
    this.attributes.set(name, str);
    if (name === "type") this.type = str;
  }

  getAttribute(name) {
    return this.attributes.has(name) ? this.attributes.get(name) : null;
  }

  removeAttribute(name) {
    this.attributes.delete(name);
  }

  appendChild(child) {
    if (child.parentNode) {
      child.parentNode.removeChild(child);
    }
    child.parentNode = this;
    this.childNodes.push(child);
    return child;
  }

  append(...nodes) {
    for (const n of nodes) {
      if (typeof n === "string") {
        this.appendChild(this.ownerDocument.createTextNode(n));
      } else if (n) {
        this.appendChild(n);
      }
    }
  }

  replaceChildren(...nodes) {
    for (const c of this.childNodes) {
      c.parentNode = null;
    }
    this.childNodes = [];
    this.append(...nodes);
  }

  removeChild(child) {
    const idx = this.childNodes.indexOf(child);
    if (idx >= 0) {
      this.childNodes.splice(idx, 1);
      child.parentNode = null;
    }
    return child;
  }

  insertBefore(child, anchor) {
    if (anchor === null || anchor === undefined) {
      return this.appendChild(child);
    }
    if (child === anchor) return child;
    if (child.parentNode) {
      child.parentNode.removeChild(child);
    }
    const idx = this.childNodes.indexOf(anchor);
    if (idx < 0) return this.appendChild(child);
    child.parentNode = this;
    this.childNodes.splice(idx, 0, child);
    return child;
  }

  cloneNode(deep = false) {
    if (this.nodeType === 3) {
      return this.ownerDocument.createTextNode(this._text);
    }
    const copy = this.ownerDocument.createElement(this.tagName.toLowerCase());
    for (const [k, v] of this.attributes.entries()) {
      copy.setAttribute(k, v);
    }
    if (deep) {
      for (const c of this.childNodes) {
        copy.appendChild(c.cloneNode(true));
      }
    }
    return copy;
  }

  setSelectionRange(start, end, dir = "none") {
    this.selectionStart = start;
    this.selectionEnd = end;
    this.selectionDirection = dir;
  }

  focus() {
    this.ownerDocument.activeElement = this;
  }

  click() {
    this.dispatchBubbling("click", {});
  }

  addEventListener(type, fn, useCapture = false) {
    const key = `${type}:${Boolean(useCapture)}`;
    if (!this.listeners.has(key)) this.listeners.set(key, []);
    this.listeners.get(key).push(fn);
  }

  removeEventListener(type, fn, useCapture = false) {
    const key = `${type}:${Boolean(useCapture)}`;
    const arr = this.listeners.get(key);
    if (!arr) return;
    const idx = arr.indexOf(fn);
    if (idx >= 0) arr.splice(idx, 1);
  }

  dispatchBubbling(type, extra = {}) {
    let prevented = false;
    let stopped = false;
    const ev = {
      type,
      target: this,
      ...extra,
      preventDefault() {
        prevented = true;
      },
      stopPropagation() {
        stopped = true;
      },
    };
    const path = [];
    let cur = this;
    while (cur) {
      path.push(cur);
      cur = cur.parentNode;
    }
    for (let i = path.length - 1; i >= 0 && !stopped; i -= 1) {
      for (const fn of path[i].listeners.get(`${type}:true`) ?? []) fn(ev);
    }
    for (let i = 0; i < path.length && !stopped; i += 1) {
      for (const fn of path[i].listeners.get(`${type}:false`) ?? []) fn(ev);
    }
    return { prevented, stopped };
  }

  matchesSelector(sel) {
    if (this.nodeType !== 1) return false;
    if (sel === "[data-v]") return this.attributes.has("data-v");
    if (sel.startsWith("[") && sel.endsWith("]")) {
      const attr = sel.slice(1, -1);
      if (attr.includes("=")) {
        const [k, rawV] = attr.split("=");
        return this.getAttribute(k) === rawV.replaceAll('"', "");
      }
      return this.attributes.has(attr);
    }
    if (sel.startsWith(".")) {
      const classes = (this.getAttribute("class") ?? "").split(/\s+/);
      return classes.includes(sel.slice(1));
    }
    if (sel.startsWith("#")) {
      return this.getAttribute("id") === sel.slice(1);
    }
    return this.tagName.toLowerCase() === sel.toLowerCase();
  }

  querySelectorAll(sel) {
    const out = [];
    const visit = (node) => {
      for (const child of node.childNodes) {
        if (child.nodeType === 1) {
          if (child.matchesSelector(sel)) out.push(child);
          visit(child);
        }
      }
    };
    visit(this);
    return out;
  }

  querySelector(sel) {
    return this.querySelectorAll(sel)[0] ?? null;
  }
}

function createMockDocument(theme = "dusk") {
  const doc = {
    activeElement: null,
    documentElement: { dataset: { vesperTheme: theme } },
    createElement(tag) {
      if (tag.toLowerCase() === "script" || tag.toLowerCase() === "iframe") {
        throw new Error(`Security violation: forbidden tag ${tag}`);
      }
      return new MockNode(1, tag, doc);
    },
    createElementNS(_ns, tag) {
      return new MockNode(1, tag, doc);
    },
    createTextNode(text) {
      const n = new MockNode(3, "#text", doc);
      n._text = String(text);
      return n;
    },
  };
  doc.body = doc.createElement("body");
  doc.querySelector = (sel) => doc.body.querySelector(sel);
  doc.querySelectorAll = (sel) => doc.body.querySelectorAll(sel);
  return doc;
}

test("3-color push-pull SignalGraphRuntime enforces diamond early cutoff and frozen re-entrancy trap", () => {
  const g = new SignalGraphRuntime();
  const src = g.createState(10, "epoch");
  const left = g.createMemo([src], (v) => v & 1, 1);
  const right = g.createMemo([src], (v) => v & 1, 1);
  const sink = g.createMemo([left, right], (a, b) => a + b, 2);
  let effectRuns = 0;
  const eff = g.createEffect([sink], () => {
    effectRuns += 1;
  }, 3);

  g.flushEffects();
  assert.equal(g.pullNode(sink), 0);
  assert.equal(g.nodes[sink].evalCount, 1);
  assert.equal(effectRuns, 1);

  // Even -> even update preserves parity (0 == 0): early cutoff skips sink recomputation!
  assert.equal(g.writeState(src, 12), true);
  g.flushEffects();
  assert.equal(g.pullNode(sink), 0);
  assert.equal(g.nodes[sink].evalCount, 1);

  // Even -> odd update flips parity: sink evaluates exactly once to 2 (zero diamond glitch).
  assert.equal(g.writeState(src, 13), true);
  g.flushEffects();
  assert.equal(g.pullNode(sink), 2);
  assert.equal(g.nodes[sink].evalCount, 2);

  // Frozen notification phase blocks re-entrant state mutation.
  g.phase = PHASE_FROZEN_NOTIFY;
  assert.equal(g.writeState(src, 99), false);
  assert.equal(g.lastError, ERR_REENTRANT_SIGNAL);
  g.phase = PHASE_IDLE;

  // Scope disposal unsubscribes effect cleanly.
  g.disposeNode(eff);
  const prevRuns = effectRuns;
  g.writeState(src, 14);
  g.flushEffects();
  assert.equal(effectRuns, prevRuns);
});

test("Patience LIS minimal-move planner and O(K) resumable SSR security/WCAG gates", () => {
  assert.deepEqual(computeLisMask([3, 0, 1, 2]), [false, true, true, true]);
  const plan = planKeyedEdits(
    [
      { key: 10, slot: 1 },
      { key: 20, slot: 2 },
      { key: 30, slot: 3 },
      { key: 40, slot: 4 },
    ],
    [
      { key: 40, slot: 4 },
      { key: 10, slot: 1 },
      { key: 20, slot: 2 },
      { key: 30, slot: 3 },
    ]
  );
  assert.equal(plan.edits.filter((e) => e.kind === KEYED_OP_MOVE).length, 1);
  assert.equal(plan.edits[0].slot, 4);

  const ssr = renderResumableSsr(
    {
      slot: 1,
      tag: TAG_MAIN,
      children: [
        { slot: 2, tag: TAG_SPAN, text: "Static heading" },
        { slot: 3, tag: TAG_BUTTON, eventMask: LISTEN_CLICK_BIT, text: "Commit" },
      ],
    },
    { epoch: 42, label: "danger</script><script>alert(1)" }
  );
  assert.equal(ssr.ok, true);
  assert.equal(ssr.totalNodes, 3);
  assert.equal(ssr.markedNodes, 1);
  assert(ssr.html.includes('data-v="3:1"'));
  assert(!ssr.html.includes('data-v="1:1"'));
  assert(!ssr.resumeJson.includes("</script>"));
  assert(ssr.resumeJson.includes("\\u003c/script\\u003e"));

  // Security & WCAG 2.2 AA structural rejections
  assert.equal(
    renderResumableSsr({ slot: 1, tag: TAG_FORBIDDEN_SCRIPT }).code,
    ERR_FORBIDDEN_TAG
  );
  assert.equal(
    renderResumableSsr({ slot: 1, tag: TAG_DIV, attrs: [[ATTR_FORBIDDEN_ONCLICK, "x()"]] }).code,
    ERR_FORBIDDEN_ATTR
  );
  assert.equal(
    renderResumableSsr({
      slot: 1,
      tag: TAG_A,
      text: "Bad",
      attrs: [[ATTR_HREF, "  javascript:alert(1)"]],
    }).code,
    ERR_UNSAFE_URI
  );
  // The URL parser drops tabs and line breaks, so the scheme gate has to as well.
  assert.equal(isSafeUri("java\tscr\nipt\r:alert(1)"), false);
  assert.equal(escapeSafeJsonString("a\u0001b\u001f"), '"a\\u0001b\\u001f"');
  const guarded = renderResumableSsr({
    slot: 1,
    tag: TAG_BUTTON,
    eventMask: LISTEN_CLICK_BIT,
    preventMask: LISTEN_CLICK_BIT,
    text: "Send",
  });
  assert.deepEqual(JSON.parse(guarded.resumeJson).slots, [
    [1, INITIAL_GENERATION, LISTEN_CLICK_BIT, LISTEN_CLICK_BIT],
  ]);
  assert.equal(
    renderResumableSsr({ slot: 1, tag: TAG_BUTTON, eventMask: LISTEN_CLICK_BIT, text: "" }).code,
    ERR_WCAG_MISSING_LABEL
  );
  assert.equal(
    renderResumableSsr({
      slot: 1,
      tag: TAG_BUTTON,
      eventMask: LISTEN_CLICK_BIT,
      text: "Outer",
      children: [{ slot: 2, tag: TAG_BUTTON, eventMask: LISTEN_CLICK_BIT, text: "Inner" }],
    }).code,
    ERR_WCAG_NESTED_INTERACTIVE
  );
});

test("compiled WebAssembly guest kernel validates AWE1 wire headers and survives memory.grow", () => {
  const doc = createMockDocument();
  const rootEl = doc.createElement("div");
  const frames = [];
  const rt = instantiateAuraWebSession({
    documentRef: doc,
    rootElement: rootEl,
    onFrameInspected(decoded) {
      frames.push(decoded);
    },
  });

  rt.session.beginFrame(false);
  let clicks = 0;
  const btn = AuraWebUi.mountButton(rt.session, { slot: ROOT_SLOT, generation: INITIAL_GENERATION }, {
    label: "Count: 0",
    variant: "primary",
    onClick() {
      clicks += 1;
      rt.session.setText(btn, `Count: ${clicks}`);
    },
  });
  rt.commitToHost();
  rt.host.installEventDelegation();
  assert.equal(frames.length, 1);
  assert.equal(frames[0].magicHex, "0x41574231");

  // Grow WebAssembly linear memory (+128 KiB), detaching prior ArrayBuffer, then click button!
  const memInfo = rt.growMemory(2);
  assert(memInfo.currentPages >= 4);
  const btnNode = rt.host.resolveLiveNode(btn.slot, btn.generation);
  btnNode.click();
  assert.equal(clicks, 1);
  assert.equal(btnNode.textContent, "Count: 1");

  // Corrupt AWE1 magic directly in Wasm linear memory and verify pure-Wasm wire gate traps with ERR_BAD_MAGIC!
  const ptr = rt.wasmExports.aura_web_alloc_event(24);
  const dv = new DataView(rt.wasmExports.memory.buffer);
  dv.setUint32(ptr, 0xdeadbeef, true);
  const faultRes = rt.wasmExports.aura_web_dispatch_event(ptr, 24) >>> 0;
  assert.equal(faultRes, DISPATCH_FAULT);
  assert.equal(rt.wasmExports.aura_web_error(), ERR_BAD_MAGIC);

  // Truncated packet (< 24 bytes) rejected in Wasm with ERR_TRUNCATED_WIRE!
  const truncRes = rt.wasmExports.aura_web_dispatch_event(ptr, 12) >>> 0;
  assert.equal(truncRes, DISPATCH_FAULT);
  assert.equal(rt.wasmExports.aura_web_error(), ERR_TRUNCATED_WIRE);

  // A payload length that disagrees with the packet length, or exceeds the budget.
  dv.setUint32(ptr + EVT_OFF_MAGIC, EVENT_MAGIC, true);
  dv.setUint16(ptr + EVT_OFF_VERSION, PROTOCOL_VERSION, true);
  dv.setUint32(ptr + EVT_OFF_PAYLOAD_LEN, 8, true);
  assert.equal(rt.wasmExports.aura_web_dispatch_event(ptr, EVENT_HEADER_BYTES) >>> 0, DISPATCH_FAULT);
  assert.equal(rt.wasmExports.aura_web_error(), ERR_TRUNCATED_WIRE);
  dv.setUint32(ptr + EVT_OFF_PAYLOAD_LEN, MAX_EVENT_PAYLOAD_BYTES + 1, true);
  assert.equal(rt.wasmExports.aura_web_dispatch_event(ptr, EVENT_HEADER_BYTES) >>> 0, DISPATCH_FAULT);
  assert.equal(rt.wasmExports.aura_web_error(), ERR_BUDGET_EXCEEDED);
  assert.notEqual(
    rt.wasmExports.aura_web_alloc_event(EVENT_HEADER_BYTES + MAX_EVENT_PAYLOAD_BYTES),
    0
  );

  // Unmounting a parent releases every slot under it.
  const session = rt.session;
  const root = { slot: ROOT_SLOT, generation: INITIAL_GENERATION };
  session.beginFrame(false);
  const row = session.mountElement(root, TAG_DIV);
  const cell = session.mountElement(row, TAG_SPAN);
  const dot = session.mountElement(cell, TAG_SPAN);
  session.unmountElement(row);
  assert.equal(session.isLive(cell), false);
  assert.equal(session.isLive(dot), false);
});

test("@vesper/aura-web-ui components enforce WCAG gates, keyboard roving tabs, LIS table diffing, and modal focus return", () => {
  assert.equal(paletteIsWcagAaCompliant("dawn"), true);
  assert.equal(paletteIsWcagAaCompliant("dusk"), true);
  assert.equal(nestedRadius(16, 8), 8);
  assert.equal(nestedRadius(12, 16), AURA_WEB_TOKENS.radii.min);

  const doc = createMockDocument();
  const rootEl = doc.createElement("div");
  const rt = instantiateAuraWebSession({ documentRef: doc, rootElement: rootEl });
  const { session: sess, host } = rt;

  sess.beginFrame(false);
  const root = { slot: ROOT_SLOT, generation: INITIAL_GENERATION };

  // Unlabeled button must throw WebFault::WcagMissingLabel
  assert.throws(
    () => AuraWebUi.mountButton(sess, root, { label: "   ", ariaLabel: "" }),
    /WcagMissingLabel/
  );

  // Tabs with ArrowRight keyboard navigation
  let activeTab = "a";
  const tabs = AuraWebUi.mountTabs(sess, root, {
    ariaLabel: "Sections",
    activeId: "a",
    tabs: [
      { id: "a", panelId: "p-a", label: "Alpha" },
      { id: "b", panelId: "p-b", label: "Beta" },
    ],
    onChange(id) {
      activeTab = id;
    },
  });

  // Trigger button + Modal dialog focus restoration
  let modal = null;
  const openerBtn = AuraWebUi.mountButton(sess, root, {
    label: "Open dialog",
    variant: "primary",
    onClick() {
      modal.setOpen(true, openerBtn);
    },
  });
  modal = AuraWebUi.mountModalDialog(sess, root, {
    id: "test-dialog",
    title: "Confirm action",
    description: "Verifies OP_FOCUS_NODE focus return.",
    confirmLabel: "Apply",
    returnFocusHandle: openerBtn,
    open: false,
  });

  rt.commitToHost();
  host.installEventDelegation();

  // Press ArrowRight (keyCode 39) on tab A -> activates & focuses tab B
  const tabANode = host.resolveLiveNode(tabs.items[0].btn.slot, tabs.items[0].btn.generation);
  const tabBNode = host.resolveLiveNode(tabs.items[1].btn.slot, tabs.items[1].btn.generation);
  const flagRight = host.dispatchEventToWasm(
    EVT_KEYDOWN,
    tabs.items[0].btn.slot,
    tabs.items[0].btn.generation,
    39,
    ""
  );
  assert((flagRight & DISPATCH_PREVENT_DEFAULT) !== 0);
  assert.equal(activeTab, "b");
  assert.equal(tabBNode.getAttribute("aria-selected"), "true");
  assert.equal(tabANode.getAttribute("aria-selected"), "false");
  assert.equal(doc.activeElement, tabBNode);

  // Open modal -> focus moves to confirmBtn; press Escape (27) on dialog -> modal closes & focus returns to openerBtn!
  const openerNode = host.resolveLiveNode(openerBtn.slot, openerBtn.generation);
  const confirmNode = host.resolveLiveNode(modal.confirmBtn.slot, modal.confirmBtn.generation);
  openerNode.click();
  assert.equal(modal.isOpen(), true);
  assert.equal(doc.activeElement, confirmNode);

  host.dispatchEventToWasm(
    EVT_KEYDOWN,
    modal.dialog.slot,
    modal.dialog.generation,
    27,
    ""
  );
  assert.equal(modal.isOpen(), false);
  assert.equal(doc.activeElement, openerNode);
});

test("Kitchen Sink, Component Gallery, and Vesper Observatory example website mount and interact end-to-end", () => {
  const doc = createMockDocument("dusk");
  const pageWrap = doc.createElement("div");
  const ksBox = doc.createElement("div");
  ksBox.setAttribute("data-aura-kitchen-sink", "");
  const galBox = doc.createElement("div");
  galBox.setAttribute("data-aura-component-gallery", "");
  const obsBox = doc.createElement("div");
  obsBox.setAttribute("data-aura-observatory-app", "");
  pageWrap.append(ksBox, galBox, obsBox);
  doc.body.appendChild(pageWrap);

  const mounted = mountAuraWebShowcase(doc);
  assert(mounted.kitchenSink && mounted.gallery && mounted.observatory);

  // 1. Kitchen sink has decoded AWB1 frame telemetry + controlled input caret preservation
  const frame0 = mounted.kitchenSink.getLatestFrame();
  assert(frame0 && frame0.totalBytes > 24 && frame0.cmdCount > 10);
  const slugHandle = mounted.kitchenSink.slugField.inputEl;
  const slugNode = mounted.kitchenSink.runtime.host.resolveLiveNode(
    slugHandle.slot,
    slugHandle.generation
  );
  slugNode.value = "US West 99";
  slugNode.setSelectionRange(7, 7);
  mounted.kitchenSink.runtime.host.dispatchEventToWasm(
    EVT_INPUT,
    slugHandle.slot,
    slugHandle.generation,
    0,
    "US West 99"
  );
  assert.equal(slugNode.value, "us-west-99");
  assert.equal(slugNode.selectionStart, 7);

  // 2. Vesper Observatory steps telemetry epochs, reorders partitions via LIS, and seals checkpoints
  const obs = mounted.observatory;
  assert.equal(obs.getEpoch(), 1408);
  obs.advanceTelemetryTick(false);
  // Commit pending direct tick frame if needed or trigger via topbar button click
  const buttons = obsBox.querySelectorAll("button");
  const stepBtn = buttons.find((b) => b.textContent === "Step telemetry");
  assert(stepBtn, "Expected Step telemetry button in Vesper Observatory");
  stepBtn.click();
  assert.equal(obs.getEpoch(), 1410);

  // Sort partition table by Commit p99 column header
  const p99Header = buttons.find((b) => b.textContent.startsWith("Commit p99"));
  assert(p99Header, "Expected Commit p99 columnheader in Observatory DataTable");
  p99Header.click();
  assert(p99Header.textContent.includes("↓") || p99Header.textContent.includes("↑"));

  // Open & confirm Seal checkpoint modal dialog -> advances epoch & restores focus to Seal checkpoint trigger!
  const sealTrigger = buttons.find((b) => b.textContent === "Seal checkpoint");
  assert(sealTrigger, "Expected Seal checkpoint button");
  sealTrigger.click();
  const confirmSeal = obsBox
    .querySelectorAll("button")
    .find((b) => b.textContent === "Seal & advance epoch");
  assert(confirmSeal, "Expected modal confirm button");
  confirmSeal.click();
  assert.equal(obs.getEpoch(), 1411);
  assert.equal(doc.activeElement, sealTrigger);
});

test("website/pages/aura-web.html satisfies link, glossary-code, ID, status-language, and runnable listing invariants", async () => {
  const here = fileURLToPath(new URL(".", import.meta.url));
  const pagePath = resolve(here, "../pages/aura-web.html");
  const html = await readFile(pagePath, "utf8");

  // 1. Required <h1> and <p class="lead">
  assert(html.includes("<h1>") && html.includes("</h1>"), "Missing <h1>");
  assert(html.includes('<p class="lead">'), "Missing <p class=\"lead\">");

  // 2. Zero duplicate IDs (including template shell IDs)
  const shellIds = new Set(["topics", "main", "search", "copy-status"]);
  for (const [, id] of html.matchAll(/\bid="([^"]+)"/g)) {
    assert(!shellIds.has(id), `Duplicate ID ${id} in aura-web.html`);
    shellIds.add(id);
  }

  // 3. Zero banned status words
  const banned = /\b(?:proposed|proposes|proposals?|unimplemented|future work|not yet implemented|design draft)\b/i;
  const proseText = html.replace(/<[^>]*>/g, " ");
  const bannedMatch = banned.exec(proseText);
  assert(!bannedMatch, `Unexpected banned status word: ${bannedMatch?.[0]}`);

  // 4. Zero unlinked <code> identifiers and zero nested <a> tags outside <pre>
  const proseNoPre = html.replace(/<pre\b[^>]*>[\s\S]*?<\/pre>/g, "");
  let activeLink = null;
  for (const [tag, codeText] of proseNoPre.matchAll(/<\/?a\b[^>]*>|<code\b[^>]*>(.*?)<\/code>/gs)) {
    if (tag === "</a>") {
      assert(activeLink, "Unexpected closing </a>");
      activeLink = null;
    } else if (codeText !== undefined) {
      assert(
        activeLink || /^-?\d+$/.test(codeText),
        `Unlinked <code>${codeText}</code> in aura-web.html`
      );
    } else {
      assert(!activeLink, `Nested <a> tags: ${activeLink} and ${tag}`);
      activeLink = tag.match(/href="([^"]+)"/)?.[1];
      assert(activeLink, `<a> tag missing href: ${tag}`);
    }
  }
  assert(!activeLink, `Unclosed <a> tag: ${activeLink}`);
});
