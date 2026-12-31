// website/aura-web-showcase.js
// Interactive browser workbenches for website/pages/aura-web.html:
//   1. @vesper/aura-web Kitchen Sink + Live Binary AWB1 Linear-Memory Frame Inspector
//   2. @vesper/aura-web-ui Accessible Component Library Gallery
//   3. Vesper Observatory — Complete Multi-View Example Application built on @vesper/aura-web-ui

import {
  DISPATCH_STALE_HANDLE,
  EVT_CLICK,
  INITIAL_GENERATION,
  LISTEN_CLICK_BIT,
  LISTEN_INPUT_BIT,
  NAV_FIRST_CHILD,
  NAV_NEXT_SIBLING,
  ROOT_SLOT,
  createEarlyEventBuffer,
} from "./aura-web-host.js";
import {
  ATTR_ARIA_LABEL,
  ATTR_CLASS,
  ATTR_DATA_KEY,
  ATTR_HREF,
  ATTR_PLACEHOLDER,
  ATTR_TYPE,
  AURA_WEB_TOKENS,
  AuraWebUi,
  COLOR_CHECK,
  COLOR_CLEAN,
  COLOR_DIRTY,
  ERR_REENTRANT_SIGNAL,
  KEYED_OP_MOVE,
  PHASE_FROZEN_NOTIFY,
  PHASE_IDLE,
  SignalGraphRuntime,
  TAG_BUTTON,
  TAG_CODE,
  TAG_DIV,
  TAG_FORBIDDEN_SCRIPT,
  TAG_INPUT,
  TAG_LI,
  TAG_MAIN,
  TAG_P,
  TAG_SECTION,
  TAG_SPAN,
  TAG_UL,
  ATTR_FORBIDDEN_ONCLICK,
  instantiateAuraWebSession,
  nestedRadius,
  paletteIsWcagAaCompliant,
  renderResumableSsr,
} from "./aura-web-ui.js";

const COLOR_NAMES = Object.freeze(["Clean", "Check", "Dirty"]);
const COLOR_TONES = Object.freeze(["positive", "warning", "accent"]);

function createDom(doc, tag, className = "", text = "") {
  const el = doc.createElement(tag);
  if (className) el.className = className;
  if (text !== "") el.textContent = text;
  return el;
}

function canonicalSlug(raw) {
  return String(raw ?? "")
    .toLowerCase()
    .replace(/[^a-z0-9-]+/g, "-")
    .replace(/-+/g, "-")
    .slice(0, 28);
}

// Builds a clean, single-accent SVG horizon line chart for p50/p99 tail latency (zero innerHTML).
function buildLatencyChartSvg(doc, samples) {
  const ns = "http://www.w3.org/2000/svg";
  const width = 640;
  const height = 176;
  const padLeft = 44;
  const padRight = 16;
  const padTop = 16;
  const padBottom = 28;
  const plotW = width - padLeft - padRight;
  const plotH = height - padTop - padBottom;
  const maxY = 5.0;

  const svg = doc.createElementNS(ns, "svg");
  svg.setAttribute("viewBox", `0 0 ${width} ${height}`);
  svg.setAttribute("class", "aw-chart-svg");
  svg.setAttribute("role", "img");
  svg.setAttribute(
    "aria-label",
    "Quorum commit tail latency p99 and median p50 across the last twelve epochs"
  );

  const xAt = (i) =>
    padLeft + (samples.length <= 1 ? 0 : (i / (samples.length - 1)) * plotW);
  const yAt = (ms) => padTop + plotH - Math.min(1, Math.max(0, ms / maxY)) * plotH;

  // Horizontal muted grid lines at 0, 2.5, and 5.0 ms
  for (const tickMs of [0, 2.5, 5.0]) {
    const y = yAt(tickMs);
    const line = doc.createElementNS(ns, "line");
    line.setAttribute("x1", String(padLeft));
    line.setAttribute("x2", String(width - padRight));
    line.setAttribute("y1", y.toFixed(1));
    line.setAttribute("y2", y.toFixed(1));
    line.setAttribute("class", tickMs === 5.0 ? "aw-chart-sla" : "aw-chart-grid");
    svg.appendChild(line);

    const lbl = doc.createElementNS(ns, "text");
    lbl.setAttribute("x", String(padLeft - 8));
    lbl.setAttribute("y", (y + 4).toFixed(1));
    lbl.setAttribute("text-anchor", "end");
    lbl.setAttribute("class", "aw-chart-axis");
    lbl.textContent = `${tickMs.toFixed(1)}ms`;
    svg.appendChild(lbl);
  }

  // X-axis epoch labels
  for (let i = 0; i < samples.length; i += 3) {
    const lbl = doc.createElementNS(ns, "text");
    lbl.setAttribute("x", xAt(i).toFixed(1));
    lbl.setAttribute("y", String(height - 8));
    lbl.setAttribute("text-anchor", "middle");
    lbl.setAttribute("class", "aw-chart-axis");
    lbl.textContent = `e${samples[i].epoch}`;
    svg.appendChild(lbl);
  }

  const p99Pts = samples.map((s, i) => `${xAt(i).toFixed(1)},${yAt(s.p99).toFixed(1)}`);
  const p50Pts = samples.map((s, i) => `${xAt(i).toFixed(1)},${yAt(s.p50).toFixed(1)}`);

  // Subtle fill under p99 line
  const area = doc.createElementNS(ns, "polygon");
  area.setAttribute(
    "points",
    `${xAt(0).toFixed(1)},${yAt(0).toFixed(1)} ${p99Pts.join(" ")} ${xAt(samples.length - 1).toFixed(1)},${yAt(0).toFixed(1)}`
  );
  area.setAttribute("class", "aw-chart-area");
  svg.appendChild(area);

  // Neutral p50 median line
  const p50Poly = doc.createElementNS(ns, "polyline");
  p50Poly.setAttribute("fill", "none");
  p50Poly.setAttribute("points", p50Pts.join(" "));
  p50Poly.setAttribute("class", "aw-chart-line-muted");
  svg.appendChild(p50Poly);

  // Single-accent p99 tail line
  const p99Poly = doc.createElementNS(ns, "polyline");
  p99Poly.setAttribute("fill", "none");
  p99Poly.setAttribute("points", p99Pts.join(" "));
  p99Poly.setAttribute("class", "aw-chart-line-accent");
  svg.appendChild(p99Poly);

  // Latest sample point marker
  const lastIdx = samples.length - 1;
  const dot = doc.createElementNS(ns, "circle");
  dot.setAttribute("cx", xAt(lastIdx).toFixed(1));
  dot.setAttribute("cy", yAt(samples[lastIdx].p99).toFixed(1));
  dot.setAttribute("r", "3.5");
  dot.setAttribute("class", "aw-chart-dot");
  svg.appendChild(dot);

  return svg;
}

// ---------------------------------------------------------------------------
// Section 1: @vesper/aura-web Kitchen Sink Workbench + Live AWB1 Inspector
// ---------------------------------------------------------------------------
export function mountKitchenSinkWorkbench(doc, hostContainer) {
  hostContainer.replaceChildren();
  const layout = createDom(doc, "div", "aw-ks-workbench");
  const stageMount = createDom(doc, "div", "aw-ks-stage");
  const inspectorMount = createDom(doc, "aside", "aw-ks-inspector");
  inspectorMount.setAttribute("aria-label", "AWB1 binary frame inspector");
  layout.append(stageMount, inspectorMount);
  hostContainer.appendChild(layout);

  // Inspector DOM (rendered cleanly without innerHTML)
  const inspHeader = createDom(doc, "div", "aw-insp-head");
  const inspTitle = createDom(doc, "div", "aw-insp-title", "AWB1 linear-memory batch");
  const inspMeta = createDom(doc, "div", "aw-insp-meta", "Revision 0 · 0 B");
  inspHeader.append(inspTitle, inspMeta);

  const byteBar = createDom(doc, "div", "aw-byte-bar");
  const segHdr = createDom(doc, "span", "aw-byte-seg aw-seg-hdr", "Hdr 24B");
  const segCmd = createDom(doc, "span", "aw-byte-seg aw-seg-cmd", "Cmd");
  const segStr = createDom(doc, "span", "aw-byte-seg aw-seg-str", "Pool");
  byteBar.append(segHdr, segCmd, segStr);

  const memActions = createDom(doc, "div", "aw-insp-actions");
  const memBadge = createDom(doc, "span", "aw-mono-note", "Wasm heap: 128 KiB (2 pages)");
  const growBtn = createDom(doc, "button", "aw-btn aw-btn-secondary aw-btn-sm", "Grow memory (+64 KiB)");
  growBtn.type = "button";
  memActions.append(memBadge, growBtn);

  const cmdHeading = createDom(doc, "p", "aw-insp-label", "Decoded 16-byte WebPatchCmd stream");
  const cmdList = createDom(doc, "div", "aw-cmd-list");
  const hexHeading = createDom(doc, "p", "aw-insp-label", "Wasm linear-memory hex slice (0x2000)");
  const hexPre = createDom(doc, "pre", "aw-hex-dump");
  inspectorMount.append(inspHeader, byteBar, memActions, cmdHeading, cmdList, hexHeading, hexPre);

  let latestFrame = null;
  function renderInspector(frame) {
    if (!frame) return;
    latestFrame = frame;
    inspMeta.textContent = `Rev ${frame.revision} · ${frame.totalBytes} B · ${frame.cmdCount} cmds · ${frame.strCount} strs`;
    const total = Math.max(1, frame.totalBytes);
    segHdr.style.flexGrow = String(Math.max(1, Math.round((frame.headerBytes / total) * 12)));
    segCmd.style.flexGrow = String(Math.max(1, Math.round((frame.cmdBytes / total) * 12)));
    segStr.style.flexGrow = String(
      Math.max(1, Math.round(((frame.descBytes + frame.utf8Bytes) / total) * 12))
    );
    segCmd.textContent = `Cmd ${frame.cmdBytes}B`;
    segStr.textContent = `UTF-8 ${frame.descBytes + frame.utf8Bytes}B`;

    cmdList.replaceChildren();
    for (const c of frame.decodedCommands.slice(0, 10)) {
      const row = createDom(doc, "div", "aw-cmd-row");
      row.append(
        createDom(doc, "span", "aw-cmd-op", c.opcodeName.replace("OP_", "")),
        createDom(doc, "span", "aw-cmd-slot", `[${c.handle}]`),
        createDom(doc, "span", "aw-cmd-detail", c.detail)
      );
      cmdList.appendChild(row);
    }
    if (frame.cmdCount > 10) {
      cmdList.appendChild(
        createDom(doc, "div", "aw-cmd-more", `+${frame.cmdCount - 10} additional commands in frame`)
      );
    }
    hexPre.textContent = frame.hexLines.join("\n");
  }

  const runtime = instantiateAuraWebSession({
    documentRef: doc,
    rootElement: stageMount,
    onFrameInspected(decoded) {
      renderInspector(decoded);
    },
  });
  const { session: sess, host } = runtime;

  growBtn.addEventListener("click", () => {
    const info = runtime.growMemory(1);
    memBadge.textContent = `Wasm heap: ${Math.round(info.byteLength / 1024)} KiB (${info.currentPages} pages, view rebound)`;
  });

  // --- Reactive Diamond Signal Graph Setup ---
  const graph = new SignalGraphRuntime();
  const sigEpoch = graph.createState(10, "epoch");
  const sigLeftParity = graph.createMemo([sigEpoch], (v) => v & 1, 1, "left_parity");
  const sigRightParity = graph.createMemo([sigEpoch], (v) => v & 1, 1, "right_parity");
  const sigDiamond = graph.createMemo(
    [sigLeftParity, sigRightParity],
    (l, r) => l + r,
    2,
    "diamond_sum"
  );
  const sigThroughput = graph.createMemo([sigEpoch], (v) => v * 1240, 1, "ops_rate");
  let effectFlushCount = 0;
  graph.createEffect(
    [sigDiamond],
    () => {
      effectFlushCount += 1;
    },
    3,
    "dom_sink"
  );
  graph.pullNode(sigThroughput);
  graph.flushEffects();

  // --- Mount All 6 Kitchen Sink Cards Inside Wasm Session ---
  const TEMPLATE_TILE_ID = 1;
  let clonedTileCount = 1;
  let shardData = [
    { key: 10, name: "shard-10", latencyMs: 1.8, note: "primary lease" },
    { key: 20, name: "shard-20", latencyMs: 3.1, note: "compacting" },
    { key: 30, name: "shard-30", latencyMs: 1.1, note: "replica sync" },
    { key: 40, name: "shard-40", latencyMs: 2.4, note: "quorum ready" },
  ];

  sess.beginFrame(false);
  const root = { slot: ROOT_SLOT, generation: INITIAL_GENERATION };
  const grid = AuraWebUi.mountBox(sess, root, {
    tag: TAG_DIV,
    className: "aw-ks-grid",
  });

  // Panel A: 3-Color Push-Pull Diamond Signal Graph
  const sigCard = AuraWebUi.mountSurfaceCard(sess, grid, {
    title: "1. Three-color push-pull signal graph",
    subtitle: "Diamond early cutoff skips downstream memos when parity stays invariant",
  });
  const sigRow = AuraWebUi.mountBox(sess, sigCard.body, {
    tag: TAG_DIV,
    className: "aw-sig-strip",
  });
  const sigBadges = [
    { id: sigEpoch, title: "epoch" },
    { id: sigLeftParity, title: "parity_a" },
    { id: sigRightParity, title: "parity_b" },
    { id: sigDiamond, title: "diamond_sink" },
  ].map((entry) => {
    const box = AuraWebUi.mountBox(sess, sigRow, {
      tag: TAG_DIV,
      className: "aw-sig-node",
    });
    const nameEl = AuraWebUi.mountBox(sess, box, {
      tag: TAG_SPAN,
      className: "aw-sig-name",
      text: entry.title,
    });
    const valEl = AuraWebUi.mountBox(sess, box, {
      tag: TAG_SPAN,
      className: "aw-sig-val",
      text: String(graph.nodes[entry.id].value),
    });
    const badge = AuraWebUi.mountBadge(sess, box, {
      tone: "positive",
      label: `Clean · eval ${graph.nodes[entry.id].evalCount}`,
    });
    return { ...entry, nameEl, valEl, badge };
  });

  const sigSummary = AuraWebUi.mountBox(sess, sigCard.body, {
    tag: TAG_P,
    className: "aw-mono-note",
    text: `Effect flushes: ${effectFlushCount} · Derived rate: 12,400 ops/s · Phase: idle`,
  });

  function refreshSignalDom(noteSuffix = "") {
    for (const sb of sigBadges) {
      const n = graph.nodes[sb.id];
      sess.setText(sb.valEl, String(n.value));
      sb.badge.update(
        COLOR_TONES[n.color] || "neutral",
        `${COLOR_NAMES[n.color]} · eval ${n.evalCount}`
      );
    }
    const rate = graph.pullNode(sigThroughput);
    sess.setText(
      sigSummary,
      `Effect flushes: ${effectFlushCount} · Derived rate: ${rate.toLocaleString("en-US")} ops/s${noteSuffix}`
    );
  }

  const sigControls = AuraWebUi.mountBox(sess, sigCard.body, {
    tag: TAG_DIV,
    className: "aw-btn-row",
  });
  AuraWebUi.mountButton(sess, sigControls, {
    label: "Step +2 (even cutoff)",
    variant: "secondary",
    onClick() {
      const prevEvals = graph.nodes[sigDiamond].evalCount;
      const next = graph.nodes[sigEpoch].value + 2;
      graph.writeState(sigEpoch, next);
      graph.flushEffects();
      graph.pullNode(sigDiamond);
      const cutOff = graph.nodes[sigDiamond].evalCount === prevEvals;
      refreshSignalDom(cutOff ? " · diamond_sink skipped (early cutoff)" : "");
    },
  });
  AuraWebUi.mountButton(sess, sigControls, {
    label: "Step +1 (flip parity)",
    variant: "primary",
    onClick() {
      const next = graph.nodes[sigEpoch].value + 1;
      graph.writeState(sigEpoch, next);
      graph.flushEffects();
      graph.pullNode(sigDiamond);
      refreshSignalDom(" · parity flipped, sink recomputed");
    },
  });
  AuraWebUi.mountButton(sess, sigControls, {
    label: "Probe frozen write",
    variant: "ghost",
    onClick() {
      graph.phase = PHASE_FROZEN_NOTIFY;
      const ok = graph.writeState(sigEpoch, 999);
      const err = graph.lastError;
      graph.phase = PHASE_IDLE;
      if (!ok && err === ERR_REENTRANT_SIGNAL) {
        refreshSignalDom(" · blocked ERR_REENTRANT_SIGNAL (8)");
      }
    },
  });

  // Panel B: Template-Hole Cloning & Controlled Input Caret Resync
  const tplCard = AuraWebUi.mountSurfaceCard(sess, grid, {
    title: "2. Template-hole cloning & controlled input resync",
    subtitle: "Clones static HTML subtrees in one opcode and normalizes input text without losing caret offset",
  });

  sess.registerTemplate(TEMPLATE_TILE_ID, {
    tag: TAG_DIV,
    attrs: [[ATTR_CLASS, "aw-tpl-chip"]],
    children: [
      { tag: TAG_SPAN, attrs: [[ATTR_CLASS, "aw-tpl-tag"]], children: ["cloned hole"] },
      { tag: TAG_CODE, attrs: [[ATTR_CLASS, "aw-tpl-val"]], children: [""] },
    ],
  });

  const tplTray = AuraWebUi.mountBox(sess, tplCard.body, {
    tag: TAG_DIV,
    className: "aw-tpl-tray",
  });
  const firstClone = sess.cloneTemplateWithHoles(tplTray, TEMPLATE_TILE_ID, TAG_DIV, [
    { navCode: NAV_FIRST_CHILD, steps: 1, tagCode: TAG_SPAN },
    { navCode: NAV_NEXT_SIBLING, steps: 1, tagCode: TAG_CODE },
  ]);
  sess.setText(firstClone.holes[1], "tile#1 · 3 cmds");

  const tplBtnRow = AuraWebUi.mountBox(sess, tplCard.body, {
    tag: TAG_DIV,
    className: "aw-btn-row",
  });
  AuraWebUi.mountButton(sess, tplBtnRow, {
    label: "Clone template + bind hole",
    variant: "secondary",
    onClick() {
      clonedTileCount += 1;
      const cloned = sess.cloneTemplateWithHoles(tplTray, TEMPLATE_TILE_ID, TAG_DIV, [
        { navCode: NAV_FIRST_CHILD, steps: 1, tagCode: TAG_SPAN },
        { navCode: NAV_NEXT_SIBLING, steps: 1, tagCode: TAG_CODE },
      ]);
      sess.setText(
        cloned.holes[1],
        `tile#${clonedTileCount} [${cloned.holes[1].slot}:${cloned.holes[1].generation}]`
      );
    },
  });

  const slugField = AuraWebUi.mountTextField(sess, tplCard.body, {
    id: "ks-canonical-slug",
    label: "Controlled shard slug (type uppercase or spaces)",
    placeholder: "quorum-west-01",
    value: "quorum-west-01",
    hint: "Normalized via OP_SET_VALUE_PROP + CMD_FLAG_TEXT_INPUT_SYNC",
    onInput(rawText, fieldHandles) {
      const normalized = canonicalSlug(rawText);
      sess.syncControlledValue(fieldHandles.inputEl, normalized);
      sess.setText(
        fieldHandles.hintEl,
        rawText === normalized
          ? `Canonical slug in sync ("${normalized}")`
          : `Reconciled "${rawText}" -> "${normalized}" (caret preserved)`
      );
    },
  });

  // Panel C: Patience LIS Minimal-Move Keyed Reordering + Focus Preservation
  const lisCard = AuraWebUi.mountSurfaceCard(sess, grid, {
    title: "3. Patience LIS keyed reconciliation",
    subtitle: "Focus any row note input, then reorder—stationary LIS nodes stay untouched and focus is preserved",
  });
  const lisBtnRow = AuraWebUi.mountBox(sess, lisCard.body, {
    tag: TAG_DIV,
    className: "aw-btn-row",
  });
  const lisStatus = AuraWebUi.mountBox(sess, lisCard.body, {
    tag: TAG_P,
    className: "aw-mono-note",
    text: "Initial mount: 4 keyed rows · 0 moves",
  });
  const lisList = AuraWebUi.mountBox(sess, lisCard.body, {
    tag: TAG_UL,
    className: "aw-lis-list",
  });

  const lisRowRecords = new Map();
  let activeKeyedOrder = [];

  for (const item of shardData) {
    const li = AuraWebUi.mountBox(sess, lisList, {
      tag: TAG_LI,
      className: "aw-lis-row",
    });
    sess.setAttr(li, ATTR_DATA_KEY, String(item.key));
    const titleSpan = AuraWebUi.mountBox(sess, li, {
      tag: TAG_SPAN,
      className: "aw-lis-key",
      text: `${item.name} (${item.latencyMs.toFixed(1)} ms)`,
    });
    const noteInput = AuraWebUi.mountBox(sess, li, {
      tag: TAG_INPUT,
      className: "aw-input aw-lis-input",
      ariaLabel: `Note for ${item.name}`,
    });
    sess.setAttr(noteInput, ATTR_TYPE, "text");
    sess.setAttr(noteInput, ATTR_PLACEHOLDER, "Focus & type here");
    sess.syncControlledValue(noteInput, item.note);

    const tagBadge = AuraWebUi.mountBadge(sess, li, {
      tone: "neutral",
      label: `slot ${li.slot}:${li.generation}`,
    });

    lisRowRecords.set(item.key, { ...item, li, titleSpan, noteInput, tagBadge });
    activeKeyedOrder.push({ key: item.key, slot: li.slot });
  }

  function applyShardOrder(nextArray, label) {
    const nextKeyed = nextArray.map((it) => ({
      key: it.key,
      slot: lisRowRecords.get(it.key).li.slot,
    }));
    const plan = sess.reconcileKeyedChildren(lisList, activeKeyedOrder, nextKeyed);
    const moveCount = plan.edits.filter((e) => e.kind === KEYED_OP_MOVE).length;
    const keptCount = plan.stationaryMask.filter(Boolean).length;
    nextArray.forEach((it, idx) => {
      const rec = lisRowRecords.get(it.key);
      const kept = plan.stationaryMask[idx];
      rec.tagBadge.update(
        kept ? "positive" : "accent",
        kept ? `LIS stationary (${rec.li.slot}:${rec.li.generation})` : `Moved (${rec.li.slot}:${rec.li.generation})`
      );
    });
    shardData = nextArray;
    activeKeyedOrder = nextKeyed;
    sess.setText(
      lisStatus,
      `${label}: ${moveCount} OP_MOVE_BEFORE emitted · ${keptCount} rows stationary in LIS`
    );
  }

  AuraWebUi.mountButton(sess, lisBtnRow, {
    label: "Rotate tail to head",
    variant: "primary",
    onClick() {
      const rotated = [shardData[shardData.length - 1], ...shardData.slice(0, -1)];
      applyShardOrder(rotated, "Rotate");
    },
  });
  AuraWebUi.mountButton(sess, lisBtnRow, {
    label: "Sort by latency",
    variant: "secondary",
    onClick() {
      const sorted = [...shardData].sort((a, b) => a.latencyMs - b.latencyMs);
      applyShardOrder(sorted, "Latency sort");
    },
  });
  AuraWebUi.mountButton(sess, lisBtnRow, {
    label: "Reverse order",
    variant: "ghost",
    onClick() {
      const rev = [...shardData].reverse();
      applyShardOrder(rev, "Reverse");
    },
  });

  // Panel D: Generational Slab ABA Stale-Event Protection
  const abaCard = AuraWebUi.mountSurfaceCard(sess, grid, {
    title: "4. Generational (slot, generation) ABA guard",
    subtitle: "Unmounting increments the slot generation so delayed events on recycled slots drop cleanly",
  });
  const abaMountBox = AuraWebUi.mountBox(sess, abaCard.body, {
    tag: TAG_DIV,
    className: "aw-btn-row",
  });
  const abaControls = AuraWebUi.mountBox(sess, abaCard.body, {
    tag: TAG_DIV,
    className: "aw-btn-row",
  });
  const abaStatus = AuraWebUi.mountBox(sess, abaCard.body, {
    tag: TAG_P,
    className: "aw-mono-note",
    text: "Active target ready",
  });

  let retiredHandle = null;
  let liveTargetBtn = null;
  let liveTargetClicks = 0;

  function mountFreshAbaTarget() {
    liveTargetBtn = AuraWebUi.mountButton(sess, abaMountBox, {
      label: `Live target`,
      variant: "primary",
      onClick() {
        liveTargetClicks += 1;
        sess.setText(
          abaStatus,
          `Accepted click #${liveTargetClicks} on live handle [${liveTargetBtn.slot}:${liveTargetBtn.generation}]`
        );
      },
    });
    sess.setText(
      liveTargetBtn,
      `Target [${liveTargetBtn.slot}:${liveTargetBtn.generation}]`
    );
    sess.setText(
      abaStatus,
      `Mounted live handle [${liveTargetBtn.slot}:${liveTargetBtn.generation}]`
    );
  }
  mountFreshAbaTarget();

  AuraWebUi.mountButton(sess, abaControls, {
    label: "Recycle slot (bump gen)",
    variant: "secondary",
    onClick() {
      retiredHandle = { ...liveTargetBtn };
      sess.unmountElement(liveTargetBtn);
      mountFreshAbaTarget();
      sess.setText(
        abaStatus,
        `Recycled slot ${retiredHandle.slot}: retired [${retiredHandle.slot}:${retiredHandle.generation}] -> active [${liveTargetBtn.slot}:${liveTargetBtn.generation}]`
      );
    },
  });

  // Panel E: Closed Allowlist & WCAG 2.2 AA Security Verifier
  const secCard = AuraWebUi.mountSurfaceCard(sess, grid, {
    title: "5. Closed allowlist & WCAG 2.2 AA gate",
    subtitle: "Blocks executable tags, inline event attributes, unsafe URI schemes, and unlabeled controls",
  });
  const secRow = AuraWebUi.mountBox(sess, secCard.body, {
    tag: TAG_DIV,
    className: "aw-btn-row",
  });
  const secLog = AuraWebUi.mountBox(sess, secCard.body, {
    tag: TAG_P,
    className: "aw-mono-note",
    text: "Select a probe vector to verify dual guest/host enforcement",
  });

  const probes = [
    {
      label: "Probe <script> tag",
      run: () =>
        renderResumableSsr({
          slot: 1,
          tag: TAG_FORBIDDEN_SCRIPT,
          text: "alert(1)",
        }),
    },
    {
      label: "Probe onclick attr",
      run: () =>
        renderResumableSsr({
          slot: 1,
          tag: TAG_DIV,
          attrs: [[ATTR_FORBIDDEN_ONCLICK, "alert(1)"]],
        }),
    },
    {
      label: "Probe javascript: URI",
      run: () =>
        renderResumableSsr({
          slot: 1,
          tag: 18,
          text: "Open",
          attrs: [[ATTR_HREF, "  JaVaScRiPt:alert(1)"]],
        }),
    },
    {
      label: "Probe unlabeled button",
      run: () =>
        renderResumableSsr({
          slot: 1,
          tag: TAG_BUTTON,
          eventMask: LISTEN_CLICK_BIT,
          text: "",
        }),
    },
  ];
  for (const probe of probes) {
    AuraWebUi.mountButton(sess, secRow, {
      label: probe.label,
      variant: "ghost",
      onClick() {
        const res = probe.run();
        sess.setText(
          secLog,
          res.ok
            ? "Unexpected pass"
            : `Blocked with WebFault::${res.fault} (ERR code ${res.code}) · 0 DOM mutations`
        );
      },
    });
  }

  runtime.commitToHost();
  host.installEventDelegation();

  // Add out-of-band Stale AWE1 wire probe button to abaControls via host dispatch
  const staleProbeBtn = createDom(
    doc,
    "button",
    "aw-btn aw-btn-ghost",
    "Dispatch stale AWE1"
  );
  staleProbeBtn.type = "button";
  staleProbeBtn.addEventListener("click", () => {
    const probeTarget = retiredHandle || {
      slot: liveTargetBtn.slot,
      generation: liveTargetBtn.generation + 99,
    };
    const flags = host.dispatchEventToWasm(
      EVT_CLICK,
      probeTarget.slot,
      probeTarget.generation,
      0,
      ""
    );
    if ((flags & DISPATCH_STALE_HANDLE) !== 0) {
      const statusNode = host.resolveLiveNode(abaStatus.slot, abaStatus.generation);
      if (statusNode) {
        statusNode.textContent = `Rejected stale AWE1 for [${probeTarget.slot}:${probeTarget.generation}] -> DISPATCH_STALE_HANDLE (0x08)`;
      }
    }
  });
  const abaControlsNode = host.resolveLiveNode(abaControls.slot, abaControls.generation);
  if (abaControlsNode) {
    abaControlsNode.appendChild(staleProbeBtn);
  }

  // Panel F: Streaming O(K) Resumable SSR & Pre-Wasm Early-Event Replay Sandbox
  const ssrSection = createDom(doc, "section", "aw-card aw-ssr-card");
  const ssrHead = createDom(doc, "div", "aw-card-head");
  const ssrTitles = createDom(doc, "div", "aw-card-titles");
  ssrTitles.append(
    createDom(doc, "h2", "aw-card-title", "6. Streaming O(K) resumable SSR & early-event FIFO replay"),
    createDom(
      doc,
      "p",
      "aw-card-subtitle",
      "Stamps data-v markers strictly on interactive leaves, escapes </script> in the JSON sidecar, and replays pre-Wasm clicks"
    )
  );
  ssrHead.appendChild(ssrTitles);

  const ssrBody = createDom(doc, "div", "aw-card-body");
  const ssrControls = createDom(doc, "div", "aw-btn-row");
  const btnRenderSsr = createDom(doc, "button", "aw-btn aw-btn-secondary", "1. Stream cold SSR HTML");
  btnRenderSsr.type = "button";
  const btnQueueClick = createDom(doc, "button", "aw-btn aw-btn-secondary", "2. Click before Wasm loads (+1)");
  btnQueueClick.type = "button";
  const btnResumeWasm = createDom(doc, "button", "aw-btn aw-btn-primary", "3. Attach Wasm & replay queue");
  btnResumeWasm.type = "button";
  ssrControls.append(btnRenderSsr, btnQueueClick, btnResumeWasm);

  const ssrPreviewBox = createDom(doc, "div", "aw-ssr-preview");
  const ssrCodeSplit = createDom(doc, "div", "aw-ssr-split");
  const ssrHtmlPre = createDom(doc, "pre", "aw-hex-dump");
  const ssrJsonPre = createDom(doc, "pre", "aw-hex-dump");
  ssrCodeSplit.append(ssrHtmlPre, ssrJsonPre);
  const ssrTelemetry = createDom(doc, "p", "aw-mono-note", "");
  ssrBody.append(ssrControls, ssrPreviewBox, ssrTelemetry, ssrCodeSplit);
  ssrSection.append(ssrHead, ssrBody);
  stageMount.appendChild(ssrSection);

  let ssrBuffer = null;
  let ssrAttached = false;
  let ssrCount = 0;
  let ssrOutput = null;
  let ssrBtnEl = null;

  function bootColdSsr() {
    ssrAttached = false;
    ssrCount = 0;
    ssrOutput = renderResumableSsr(
      {
        slot: 1,
        tag: TAG_MAIN,
        attrs: [[ATTR_CLASS, "aw-ssr-live"]],
        children: [
          {
            slot: 2,
            tag: TAG_DIV,
            attrs: [[ATTR_CLASS, "aw-ssr-static"]],
            children: [
              { slot: 3, tag: TAG_SPAN, text: "Static SSR shell (unmarked) · " },
              {
                slot: 4,
                tag: TAG_SPAN,
                dynamic: true,
                attrs: [[ATTR_CLASS, "aw-ssr-counter"]],
                text: "Commits: 0",
              },
            ],
          },
          {
            slot: 5,
            tag: TAG_BUTTON,
            eventMask: LISTEN_CLICK_BIT,
            attrs: [
              [ATTR_TYPE, "button"],
              [ATTR_CLASS, "aw-btn aw-btn-secondary aw-btn-sm"],
            ],
            text: "Acknowledge commit",
          },
        ],
      },
      { epoch: 1408, label: "quorum</script><img onerror=1>" }
    );

    // Build matching SSR DOM tree cleanly without innerHTML
    ssrPreviewBox.replaceChildren();
    const mainEl = createDom(doc, "main", "aw-ssr-live");
    const staticDiv = createDom(doc, "div", "aw-ssr-static");
    staticDiv.appendChild(createDom(doc, "span", "", "Static SSR shell (unmarked) · "));
    const counterSpan = createDom(doc, "span", "aw-ssr-counter", "Commits: 0");
    counterSpan.setAttribute("data-v", "4:1");
    staticDiv.appendChild(counterSpan);

    ssrBtnEl = createDom(
      doc,
      "button",
      "aw-btn aw-btn-secondary aw-btn-sm",
      "Acknowledge commit"
    );
    ssrBtnEl.type = "button";
    ssrBtnEl.setAttribute("data-v", "5:1");
    mainEl.append(staticDiv, ssrBtnEl);
    ssrPreviewBox.appendChild(mainEl);

    ssrBuffer = createEarlyEventBuffer(ssrPreviewBox);
    ssrHtmlPre.textContent = `SSR HTML (${ssrOutput.markedNodes}/${ssrOutput.totalNodes} nodes marked):\n${ssrOutput.html}`;
    ssrJsonPre.textContent = `Safe JSON sidecar (\\u003c escaped):\n${ssrOutput.resumeJson}`;
    ssrTelemetry.textContent = `Cold SSR active: ${ssrOutput.totalNodes} total DOM nodes, strictly K = ${ssrOutput.markedNodes} data-v bindings · 0 early events queued`;
  }

  btnRenderSsr.addEventListener("click", bootColdSsr);
  btnQueueClick.addEventListener("click", () => {
    if (!ssrBtnEl || ssrAttached) bootColdSsr();
    ssrBtnEl.click();
    ssrTelemetry.textContent = `Pre-Wasm early-event queue buffered ${ssrBuffer.size()} click(s) on [data-v="5:1"]`;
  });
  btnResumeWasm.addEventListener("click", () => {
    if (!ssrOutput || ssrAttached) {
      if (!ssrOutput) bootColdSsr();
    }
    if (ssrAttached) return;
    const ssrRuntime = instantiateAuraWebSession({
      documentRef: doc,
      rootElement: ssrPreviewBox,
      onFrameInspected(decoded) {
        renderInspector(decoded);
      },
    });
    const counterHandle = ssrRuntime.session.attachResumedSlot(4, 1, 0, null, TAG_SPAN);
    ssrRuntime.session.attachResumedSlot(
      5,
      1,
      LISTEN_CLICK_BIT,
      () => {
        ssrCount += 1;
        ssrRuntime.session.setText(counterHandle, `Commits: ${ssrCount}`);
      },
      TAG_BUTTON
    );
    const stats = ssrRuntime.host.attachResumable(ssrOutput.manifest, ssrBuffer);
    ssrAttached = true;
    ssrTelemetry.textContent = `O(K) resume complete: attached ${stats.attachedCount} marked slots (0 static nodes recreated), replayed ${stats.replayedCount} early event(s) -> Commits: ${ssrCount}`;
  });

  bootColdSsr();

  return {
    runtime,
    graph,
    slugField,
    getLatestFrame: () => latestFrame,
  };
}

// ---------------------------------------------------------------------------
// Section 2: @vesper/aura-web-ui Interactive Component Library Gallery
// ---------------------------------------------------------------------------
export function mountComponentGallery(doc, hostContainer) {
  hostContainer.replaceChildren();
  const rootWrap = createDom(doc, "div", "aw-gallery-wrap");
  hostContainer.appendChild(rootWrap);

  const runtime = instantiateAuraWebSession({
    documentRef: doc,
    rootElement: rootWrap,
  });
  const { session: sess, host } = runtime;

  sess.beginFrame(false);
  const root = { slot: ROOT_SLOT, generation: INITIAL_GENERATION };

  const headerRow = AuraWebUi.mountBox(sess, root, {
    tag: TAG_DIV,
    className: "aw-gallery-bar",
  });
  const tabs = AuraWebUi.mountTabs(sess, headerRow, {
    ariaLabel: "Component library categories",
    activeId: "actions",
    tabs: [
      { id: "actions", tabId: "gal-tab-actions", panelId: "gal-panel-actions", label: "Actions & inputs" },
      { id: "selection", tabId: "gal-tab-selection", panelId: "gal-panel-selection", label: "Selection & tokens" },
      { id: "feedback", tabId: "gal-tab-feedback", panelId: "gal-panel-feedback", label: "Metrics & feedback" },
      { id: "overlays", tabId: "gal-tab-overlays", panelId: "gal-panel-overlays", label: "Tables & dialogs" },
    ],
    onChange(activeId) {
      for (const [id, panelH] of Object.entries(panels)) {
        sess.setBoolProp(panelH, 5, id !== activeId);
      }
    },
  });

  // Panel 1: Actions & Inputs
  const panelActions = AuraWebUi.mountBox(sess, root, {
    tag: TAG_SECTION,
    id: "gal-panel-actions",
    role: "tabpanel",
    ariaLabel: "Actions and inputs",
    className: "aw-gallery-panel",
  });
  const btnCard = AuraWebUi.mountSurfaceCard(sess, panelActions, {
    title: "Button variants & states",
    subtitle: "Enforces non-empty accessible label (WcagMissingLabel) and 36px control height on the 4px grid",
  });
  const btnStrip = AuraWebUi.mountBox(sess, btnCard.body, {
    tag: TAG_DIV,
    className: "aw-btn-row",
  });
  let actionCount = 0;
  const actionNote = AuraWebUi.mountBox(sess, btnCard.body, {
    tag: TAG_P,
    className: "aw-mono-note",
    text: "Dispatched 0 button actions through AWE1 -> Wasm -> AWB1",
  });
  for (const [variant, text] of [
    ["primary", "Deploy release"],
    ["secondary", "Verify quorum"],
    ["ghost", "Inspect logs"],
    ["danger", "Drain replica"],
  ]) {
    AuraWebUi.mountButton(sess, btnStrip, {
      label: text,
      variant,
      onClick() {
        actionCount += 1;
        sess.setText(
          actionNote,
          `Dispatched "${text}" (#${actionCount}) via 24-byte AWE1 event packet`
        );
      },
    });
  }
  AuraWebUi.mountButton(sess, btnStrip, {
    label: "Disabled lease",
    variant: "secondary",
    disabled: true,
  });

  const inputCard = AuraWebUi.mountSurfaceCard(sess, panelActions, {
    title: "Controlled TextField with live package validation",
    subtitle: "Paired <label for> binding + caret-preserving controlled value synchronization",
  });
  const pkgField = AuraWebUi.mountTextField(sess, inputCard.body, {
    id: "gal-pkg-name",
    label: "Vesper package name",
    placeholder: "@vesper/aura-web-ui",
    value: "@vesper/aura-web-ui",
    hint: "Valid scoped package identifier",
    onInput(raw) {
      const trimmed = raw.trim().toLowerCase();
      pkgField.setValue(trimmed);
      const valid = /^@vesper(?:-[a-z]+)?\/[a-z0-9-]+$/.test(trimmed);
      pkgField.setHint(
        valid
          ? `Valid Loom package "${trimmed}"`
          : "Expected @vesper/<slug> lowercase package name",
        !valid
      );
    },
  });

  // Panel 2: Selection & Design Tokens
  const panelSelection = AuraWebUi.mountBox(sess, root, {
    tag: TAG_SECTION,
    id: "gal-panel-selection",
    role: "tabpanel",
    ariaLabel: "Selection controls and WCAG tokens",
    className: "aw-gallery-panel",
  });
  sess.setBoolProp(panelSelection, 5, true);

  const selCard = AuraWebUi.mountSurfaceCard(sess, panelSelection, {
    title: "Switches, segmented groups & WCAG 2.2 AA token verifier",
    subtitle: `Dawn AA compliant: ${paletteIsWcagAaCompliant("dawn")} · Dusk AA compliant: ${paletteIsWcagAaCompliant("dusk")} · Card 12px / pad 4px -> inner ${nestedRadius(12, 4)}px`,
  });
  const switchRow = AuraWebUi.mountBox(sess, selCard.body, {
    tag: TAG_DIV,
    className: "aw-btn-row",
  });
  const tokenNote = AuraWebUi.mountBox(sess, selCard.body, {
    tag: TAG_P,
    className: "aw-mono-note",
    text: `Dawn contrast: ink ${(AURA_WEB_TOKENS.palettes.dawn.inkContrastCenti / 100).toFixed(2)}:1 · muted ${(AURA_WEB_TOKENS.palettes.dawn.mutedContrastCenti / 100).toFixed(2)}:1 · accent ${(AURA_WEB_TOKENS.palettes.dawn.accentContrastCenti / 100).toFixed(2)}:1 (AA >= 4.50:1)`,
  });
  AuraWebUi.mountSwitch(sess, switchRow, {
    label: "Strict Trusted Types policy",
    checked: true,
    onToggle(on) {
      sess.setText(
        tokenNote,
        `Strict Trusted Types policy: ${on ? "enabled (zero innerHTML sinks)" : "audit-only"}`
      );
    },
  });
  AuraWebUi.mountSwitch(sess, switchRow, {
    label: "Deterministic replay capture",
    checked: false,
    onToggle(on) {
      sess.setText(
        tokenNote,
        `Chrono event capture: ${on ? "recording AWE1 stream" : "standby"}`
      );
    },
  });
  AuraWebUi.mountSegmented(sess, selCard.body, {
    ariaLabel: "Inspect palette contrast",
    activeId: "dawn",
    options: [
      { id: "dawn", label: "Dawn palette" },
      { id: "dusk", label: "Dusk palette" },
    ],
    onChange(mode) {
      const p = AURA_WEB_TOKENS.palettes[mode];
      sess.setText(
        tokenNote,
        `${mode === "dawn" ? "Dawn" : "Dusk"} contrast: ink ${(p.inkContrastCenti / 100).toFixed(2)}:1 · muted ${(p.mutedContrastCenti / 100).toFixed(2)}:1 · accent ${(p.accentContrastCenti / 100).toFixed(2)}:1 · border ${(p.controlBorderContrastCenti / 100).toFixed(2)}:1`
      );
    },
  });

  // Panel 3: Metrics & Feedback
  const panelFeedback = AuraWebUi.mountBox(sess, root, {
    tag: TAG_SECTION,
    id: "gal-panel-feedback",
    role: "tabpanel",
    ariaLabel: "Metrics and feedback",
    className: "aw-gallery-panel",
  });
  sess.setBoolProp(panelFeedback, 5, true);

  const statGrid = AuraWebUi.mountBox(sess, panelFeedback, {
    tag: TAG_DIV,
    className: "aw-stat-grid",
  });
  AuraWebUi.mountKpiStat(sess, statGrid, {
    label: "Median frame commit",
    value: "0.18 ms",
    delta: "-0.06 ms vs multi-call FFI",
    tone: "positive",
  });
  AuraWebUi.mountKpiStat(sess, statGrid, {
    label: "SSR resume markers",
    value: "7 slots",
    delta: "89% fewer attributes than full VDOM",
    tone: "positive",
  });
  AuraWebUi.mountKpiStat(sess, statGrid, {
    label: "Linear slab capacity",
    value: "65,536",
    delta: "32-bit generational handles",
    tone: "neutral",
  });

  const fbCard = AuraWebUi.mountSurfaceCard(sess, panelFeedback, {
    title: "Status badges, progress meter & ARIA live alerts",
  });
  const badgeRow = AuraWebUi.mountBox(sess, fbCard.body, {
    tag: TAG_DIV,
    className: "aw-btn-row",
  });
  for (const [tone, label] of [
    ["neutral", "Standby"],
    ["accent", "Syncing"],
    ["positive", "Quorum healthy"],
    ["warning", "WAL compacting"],
    ["critical", "Lease expired"],
  ]) {
    AuraWebUi.mountBadge(sess, badgeRow, { tone, label });
  }

  let meterPct = 64;
  const meter = AuraWebUi.mountMeterBar(sess, fbCard.body, {
    ariaLabel: "Region arena watermark",
    percent: meterPct,
    trackPx: 260,
    caption: "Arena occupancy: 64% (4,096 B quantum)",
  });
  const meterRow = AuraWebUi.mountBox(sess, fbCard.body, {
    tag: TAG_DIV,
    className: "aw-btn-row",
  });
  AuraWebUi.mountButton(sess, meterRow, {
    label: "Advance watermark (+12%)",
    variant: "secondary",
    onClick() {
      meterPct = (meterPct + 12) % 104;
      meter.setPercent(meterPct, `Arena occupancy: ${meterPct}% (4,096 B quantum)`);
    },
  });
  AuraWebUi.mountAlertBanner(sess, fbCard.body, {
    tone: "positive",
    assertive: false,
    title: "Zero-XSS sink invariant verified",
    detail: "All 17 DOM opcodes execute through structured Element APIs without HTML string parsing",
  });

  // Panel 4: Collections & Focus-Restoring Modal Dialog
  const panelOverlays = AuraWebUi.mountBox(sess, root, {
    tag: TAG_SECTION,
    id: "gal-panel-overlays",
    role: "tabpanel",
    ariaLabel: "Tables and modal dialogs",
    className: "aw-gallery-panel",
  });
  sess.setBoolProp(panelOverlays, 5, true);

  const tblCard = AuraWebUi.mountSurfaceCard(sess, panelOverlays, {
    title: "Sortable Patience-LIS DataTable & focus-restoring ModalDialog",
    subtitle: "Open the dialog via keyboard or pointer; Confirm or Escape emits OP_FOCUS_NODE back to the trigger button",
  });
  const galRows = [
    { key: 1, latency: 1.4, cells: ["warp-quic-01", "us-west", "1.4 ms", { tone: "positive", label: "Active" }] },
    { key: 2, latency: 2.8, cells: ["quarry-wal-02", "us-east", "2.8 ms", { tone: "warning", label: "Flushing" }] },
    { key: 3, latency: 0.9, cells: ["tempest-raft-03", "eu-central", "0.9 ms", { tone: "positive", label: "Active" }] },
  ];
  let galDesc = false;
  const galTable = AuraWebUi.mountDataTable(sess, tblCard.body, {
    ariaLabel: "Service endpoints",
    columns: [
      { id: "name", label: "Endpoint" },
      { id: "region", label: "Region" },
      { id: "latency", label: "Latency p99", numeric: true },
      { id: "state", label: "Status", isBadge: true },
    ],
    rows: galRows,
    selectedKey: 1,
    onSort(colId) {
      galDesc = !galDesc;
      const sorted = [...galRows].sort((a, b) => {
        const cmp =
          colId === "latency"
            ? a.latency - b.latency
            : String(a.cells[0]).localeCompare(String(b.cells[0]));
        return galDesc ? -cmp : cmp;
      });
      galTable.updateRows(sorted, { colId, desc: galDesc });
    },
  });

  const modalRow = AuraWebUi.mountBox(sess, tblCard.body, {
    tag: TAG_DIV,
    className: "aw-btn-row",
  });
  const modalStatus = AuraWebUi.mountBox(sess, tblCard.body, {
    tag: TAG_P,
    className: "aw-mono-note",
    text: "Dialog closed",
  });
  let galleryModal = null;
  const openModalBtn = AuraWebUi.mountButton(sess, modalRow, {
    label: "Open focus-restoring dialog",
    variant: "primary",
    onClick() {
      galleryModal.setOpen(true, openModalBtn);
      sess.setText(modalStatus, "Dialog open (focus moved to primary confirm button)");
    },
  });
  galleryModal = AuraWebUi.mountModalDialog(sess, root, {
    id: "gal-checkpoint-dialog",
    title: "Rotate Raft lease key",
    description: "Broadcasts key epoch 42 to all connected Quorum voters without dropping active streams.",
    confirmLabel: "Rotate key",
    returnFocusHandle: openModalBtn,
    open: false,
    onConfirm() {
      sess.setText(
        modalStatus,
        `Confirmed key rotation · OP_FOCUS_NODE restored focus to trigger [${openModalBtn.slot}:${openModalBtn.generation}]`
      );
    },
    onClose() {
      sess.setText(
        modalStatus,
        `Canceled dialog · OP_FOCUS_NODE restored focus to trigger [${openModalBtn.slot}:${openModalBtn.generation}]`
      );
    },
  });

  const panels = {
    actions: panelActions,
    selection: panelSelection,
    feedback: panelFeedback,
    overlays: panelOverlays,
  };

  runtime.commitToHost();
  host.installEventDelegation();
  return { runtime, tabs, galTable, galleryModal, openModalBtn };
}

// ---------------------------------------------------------------------------
// Section 3: Complete Example Website — Vesper Observatory Application
// ---------------------------------------------------------------------------
const INITIAL_PARTITIONS = Object.freeze([
  {
    key: 101,
    name: "quorum-west-01",
    region: "us-west",
    regionLabel: "US West",
    leader: "sf-ord-leader-a",
    p99: 1.2,
    ops: 52400,
    walPct: 62,
    status: { tone: "positive", label: "Healthy" },
    log: "epoch 1408 · committed idx 98,412 · 3/3 voters acked in 1.2 ms",
  },
  {
    key: 102,
    name: "quorum-west-02",
    region: "us-west",
    regionLabel: "US West",
    leader: "sf-ord-leader-b",
    p99: 3.4,
    ops: 31800,
    walPct: 84,
    status: { tone: "warning", label: "Compacting" },
    log: "epoch 1408 · segment compaction 84% · write lease steady on sf-ord-leader-b",
  },
  {
    key: 103,
    name: "quorum-east-01",
    region: "us-east",
    regionLabel: "US East",
    leader: "ny-iad-leader-a",
    p99: 0.9,
    ops: 61200,
    walPct: 48,
    status: { tone: "positive", label: "Healthy" },
    log: "epoch 1408 · committed idx 142,009 · zero-copy RDMA lease renewal ok",
  },
  {
    key: 104,
    name: "quorum-east-02",
    region: "us-east",
    regionLabel: "US East",
    leader: "ny-iad-leader-c",
    p99: 1.5,
    ops: 24100,
    walPct: 55,
    status: { tone: "positive", label: "Healthy" },
    log: "epoch 1408 · committed idx 77,890 · snapshot verified against BLAKE3 root",
  },
  {
    key: 105,
    name: "quorum-eu-01",
    region: "europe",
    regionLabel: "Europe",
    leader: "fra-ams-leader-a",
    p99: 1.7,
    ops: 38900,
    walPct: 71,
    status: { tone: "positive", label: "Healthy" },
    log: "epoch 1408 · committed idx 110,540 · follower read-index quorum 1.7 ms",
  },
]);

export function mountObservatoryExampleApp(doc, hostContainer) {
  hostContainer.replaceChildren();
  const windowFrame = createDom(doc, "div", "aw-window-frame");
  const appRoot = createDom(doc, "div", "aw-observatory-mount");
  windowFrame.appendChild(appRoot);
  hostContainer.appendChild(windowFrame);

  let epoch = 1408;
  let partitions = INITIAL_PARTITIONS.map((p) => ({ ...p, status: { ...p.status } }));
  let latencySeries = [
    { epoch: 1397, p50: 0.8, p99: 1.9 },
    { epoch: 1398, p50: 0.8, p99: 2.1 },
    { epoch: 1399, p50: 0.9, p99: 2.4 },
    { epoch: 1400, p50: 0.7, p99: 1.7 },
    { epoch: 1401, p50: 0.8, p99: 1.8 },
    { epoch: 1402, p50: 0.9, p99: 2.8 },
    { epoch: 1403, p50: 0.8, p99: 2.0 },
    { epoch: 1404, p50: 0.7, p99: 1.6 },
    { epoch: 1405, p50: 0.8, p99: 1.7 },
    { epoch: 1406, p50: 0.7, p99: 1.5 },
    { epoch: 1407, p50: 0.8, p99: 1.8 },
    { epoch: 1408, p50: 0.7, p99: 1.6 },
  ];
  let activeRoute = "overview";
  let regionFilter = "all";
  let searchQuery = "";
  let sortCol = "name";
  let sortDesc = false;
  let selectedKey = 101;
  let lastBatchBytes = 0;
  let kpiFrame = null;

  const runtime = instantiateAuraWebSession({
    documentRef: doc,
    rootElement: appRoot,
    onFrameInspected(decoded) {
      if (decoded) {
        lastBatchBytes = decoded.totalBytes;
      }
    },
  });
  const { session: sess, host } = runtime;

  function toTableRow(p) {
    return {
      key: p.key,
      p99: p.p99,
      ops: p.ops,
      name: p.name,
      cells: [
        p.name,
        p.leader,
        `${p.ops.toLocaleString("en-US")} ops/s`,
        `${p.p99.toFixed(1)} ms`,
        p.status,
      ],
    };
  }

  function filteredRows() {
    const filtered = partitions.filter((p) => {
      const regOk = regionFilter === "all" || p.region === regionFilter;
      const qOk =
        !searchQuery ||
        p.name.includes(searchQuery) ||
        p.leader.includes(searchQuery) ||
        p.region.includes(searchQuery);
      return regOk && qOk;
    });
    filtered.sort((a, b) => {
      let cmp = 0;
      if (sortCol === "p99") cmp = a.p99 - b.p99;
      else if (sortCol === "ops") cmp = a.ops - b.ops;
      else if (sortCol === "leader") cmp = a.leader.localeCompare(b.leader);
      else cmp = a.name.localeCompare(b.name);
      return sortDesc ? -cmp : cmp;
    });
    return filtered.map(toTableRow);
  }

  sess.beginFrame(false);
  const root = { slot: ROOT_SLOT, generation: INITIAL_GENERATION };

  const currentTheme =
    doc.documentElement?.dataset?.vesperTheme === "dawn" ? "dawn" : "dusk";

  const shell = AuraWebUi.mountAppShell(sess, root, {
    theme: currentTheme,
    brandTitle: "Vesper Observatory",
    clusterBadge: `us-global · epoch ${epoch.toLocaleString("en-US")}`,
    navLabel: "Observatory views",
  });

  // Topbar actions
  AuraWebUi.mountButton(sess, shell.topActions, {
    label: "Step telemetry",
    variant: "secondary",
    onClick() {
      advanceTelemetryTick();
    },
  });
  let checkpointModal = null;
  const sealBtn = AuraWebUi.mountButton(sess, shell.topActions, {
    label: "Seal checkpoint",
    variant: "primary",
    onClick() {
      checkpointModal.setOpen(true, sealBtn);
    },
  });

  // Sidebar navigation
  AuraWebUi.mountSidebarNav(sess, shell.sidebar, {
    heading: "Control plane",
    items: [
      { id: "overview", label: "Cluster overview", count: 5, active: true },
      { id: "partitions", label: "Quorum partitions", count: 5, active: false },
      { id: "wal", label: "WAL & checkpoints", count: "64%", active: false },
      { id: "ssr", label: "SSR sidecar", count: "O(K)", active: false },
    ],
    onSelect(routeId) {
      activeRoute = routeId;
      syncRouteVisibility();
    },
  });

  const sidebarMeta = AuraWebUi.mountBox(sess, shell.sidebar, {
    tag: TAG_DIV,
    className: "aw-sidebar-foot",
  });
  AuraWebUi.mountBox(sess, sidebarMeta, {
    tag: TAG_P,
    className: "aw-nav-heading",
    text: "Runtime contract",
  });
  const runtimeSummary = AuraWebUi.mountBox(sess, sidebarMeta, {
    tag: TAG_P,
    className: "aw-sidebar-note",
    text: "Zero innerHTML · AWB1 v1 binary frames · 32-bit generational handles",
  });

  // Banner
  const alertBanner = AuraWebUi.mountAlertBanner(sess, shell.mainArea, {
    tone: "positive",
    assertive: false,
    title: `Epoch ${epoch.toLocaleString("en-US")} quorum healthy`,
    detail: "5 lease groups active across US West, US East, and Europe within 5.0 ms SLA",
  });

  // 4-Card KPI Row
  const kpiRow = AuraWebUi.mountBox(sess, shell.mainArea, {
    tag: TAG_DIV,
    className: "aw-stat-grid aw-stat-grid-4",
  });
  const kpiP99 = AuraWebUi.mountKpiStat(sess, kpiRow, {
    label: "Commit latency p99",
    value: "1.6 ms",
    delta: "-0.2 ms vs 15m baseline",
    tone: "positive",
  });
  const kpiOps = AuraWebUi.mountKpiStat(sess, kpiRow, {
    label: "Write throughput",
    value: "208,400 ops/s",
    delta: "+9% vs 15m baseline",
    tone: "positive",
  });
  const kpiQuorum = AuraWebUi.mountKpiStat(sess, kpiRow, {
    label: "Active lease groups",
    value: "5 / 5",
    delta: "1 compacting WAL segment",
    tone: "neutral",
  });
  kpiFrame = AuraWebUi.mountKpiStat(sess, kpiRow, {
    label: "Last AWB1 batch",
    value: "initial",
    delta: "Single Wasm -> JS pass",
    tone: "neutral",
  });

  // Primary Chart Card (Overview & WAL views)
  const chartCard = AuraWebUi.mountSurfaceCard(sess, shell.mainArea, {
    id: "obs-chart-card",
    title: "Commit latency horizon (p99 vs p50 median)",
    subtitle: "5.0 ms SLA ceiling across twelve consensus epochs",
  });
  const chartHost = AuraWebUi.mountBox(sess, chartCard.body, {
    tag: TAG_DIV,
    className: "aw-chart-host",
  });

  // Partition Table Card
  const tableCard = AuraWebUi.mountSurfaceCard(sess, shell.mainArea, {
    id: "obs-partitions-card",
    title: "Quorum partition explorer",
    subtitle: "Filter or sort columns to watch Patience LIS reorder rows with minimal DOM moves",
  });
  const filterToolbar = AuraWebUi.mountBox(sess, tableCard.body, {
    tag: TAG_DIV,
    className: "aw-toolbar",
  });
  const searchField = AuraWebUi.mountTextField(sess, filterToolbar, {
    id: "obs-partition-search",
    type: "search",
    label: "Filter partitions",
    placeholder: "Filter by partition or leader",
    value: "",
    hint: "Showing 5 of 5 partitions",
    onInput(raw) {
      searchQuery = canonicalSlug(raw);
      searchField.setValue(searchQuery);
      refreshTable("Filter");
    },
  });
  AuraWebUi.mountSegmented(sess, filterToolbar, {
    ariaLabel: "Region filter",
    activeId: "all",
    options: [
      { id: "all", label: "All regions" },
      { id: "us-west", label: "US West" },
      { id: "us-east", label: "US East" },
      { id: "europe", label: "Europe" },
    ],
    onChange(nextRegion) {
      regionFilter = nextRegion;
      refreshTable("Region filter");
    },
  });

  const dataTable = AuraWebUi.mountDataTable(sess, tableCard.body, {
    ariaLabel: "Quorum partitions",
    columns: [
      { id: "name", label: "Partition" },
      { id: "leader", label: "Lease leader" },
      { id: "ops", label: "Throughput", numeric: true },
      { id: "p99", label: "Commit p99", numeric: true },
      { id: "status", label: "Health", isBadge: true },
    ],
    rows: filteredRows(),
    selectedKey,
    onSort(colId) {
      if (sortCol === colId) sortDesc = !sortDesc;
      else {
        sortCol = colId;
        sortDesc = colId === "p99" || colId === "ops";
      }
      refreshTable(`Sort by ${colId}`);
    },
    onRowSelect(rowSpec) {
      selectedKey = rowSpec.key;
      refreshDetailInspector();
    },
  });

  // Selected Partition Detail & WAL / SSR Inspector Card
  const detailCard = AuraWebUi.mountSurfaceCard(sess, shell.mainArea, {
    id: "obs-detail-card",
    title: "Partition & SSR resume inspector",
  });
  const detailTabs = AuraWebUi.mountTabs(sess, detailCard.body, {
    ariaLabel: "Partition detail views",
    activeId: "replica",
    tabs: [
      { id: "replica", tabId: "obs-tab-replica", panelId: "obs-detail-card", label: "Replica & WAL occupancy" },
      { id: "ssr", tabId: "obs-tab-ssr", panelId: "obs-detail-card", label: "Streaming O(K) SSR snapshot" },
    ],
    onChange(tabId) {
      const showSsr = tabId === "ssr";
      sess.setBoolProp(replicaPane, 5, showSsr);
      sess.setBoolProp(ssrPane, 5, !showSsr);
    },
  });

  const replicaPane = AuraWebUi.mountBox(sess, detailCard.body, {
    tag: TAG_DIV,
    className: "aw-detail-pane",
  });
  const detailHeadline = AuraWebUi.mountBox(sess, replicaPane, {
    tag: TAG_P,
    className: "aw-detail-title",
    text: "quorum-west-01 · leader sf-ord-leader-a",
  });
  const detailLog = AuraWebUi.mountBox(sess, replicaPane, {
    tag: TAG_CODE,
    className: "aw-detail-log",
    text: partitions[0].log,
  });
  const walMeter = AuraWebUi.mountMeterBar(sess, replicaPane, {
    ariaLabel: "Selected partition WAL occupancy",
    percent: partitions[0].walPct,
    trackPx: 280,
    caption: `WAL segment occupancy: ${partitions[0].walPct}%`,
  });

  const ssrPane = AuraWebUi.mountBox(sess, detailCard.body, {
    tag: TAG_DIV,
    className: "aw-detail-pane",
  });
  sess.setBoolProp(ssrPane, 5, true);
  const obsSsrSample = renderResumableSsr(
    {
      slot: 1,
      tag: TAG_SECTION,
      attrs: [[ATTR_CLASS, "aw-shell"]],
      children: [
        { slot: 2, tag: TAG_P, text: `Vesper Observatory · Epoch ${epoch}` },
        {
          slot: 3,
          tag: TAG_INPUT,
          eventMask: LISTEN_INPUT_BIT,
          attrs: [
            [ATTR_TYPE, "search"],
            [ATTR_ARIA_LABEL, "Filter partitions"],
          ],
        },
        {
          slot: 4,
          tag: TAG_BUTTON,
          eventMask: LISTEN_CLICK_BIT,
          text: "Seal checkpoint",
        },
      ],
    },
    { epoch, label: "observatory-us-global" }
  );
  const ssrSummaryNote = AuraWebUi.mountBox(sess, ssrPane, {
    tag: TAG_P,
    className: "aw-mono-note",
    text: `O(K) manifest: ${obsSsrSample.markedNodes} interactive slots stamped out of ${obsSsrSample.totalNodes} SSR nodes`,
  });
  const ssrSidecarCode = AuraWebUi.mountBox(sess, ssrPane, {
    tag: TAG_CODE,
    className: "aw-detail-log",
    text: obsSsrSample.resumeJson,
  });

  checkpointModal = AuraWebUi.mountModalDialog(sess, shell.root, {
    id: "obs-checkpoint-dialog",
    title: "Seal consensus checkpoint",
    description: "Rotates active WAL segments across all five lease groups and advances the cluster epoch.",
    confirmLabel: "Seal & advance epoch",
    returnFocusHandle: sealBtn,
    open: false,
    onConfirm() {
      advanceTelemetryTick(true);
    },
  });

  function refreshDetailInspector() {
    const chosen = partitions.find((p) => p.key === selectedKey) || partitions[0];
    sess.setText(
      detailHeadline,
      `${chosen.name} · ${chosen.regionLabel} · leader ${chosen.leader}`
    );
    sess.setText(detailLog, chosen.log);
    walMeter.setPercent(
      chosen.walPct,
      `WAL segment occupancy: ${chosen.walPct}% (${chosen.p99.toFixed(1)} ms commit p99)`
    );
  }

  function refreshTable(reason) {
    const rows = filteredRows();
    const plan = dataTable.updateRows(rows, { colId: sortCol, desc: sortDesc });
    const moves = plan.edits.filter((e) => e.kind === KEYED_OP_MOVE).length;
    searchField.setHint(
      `Showing ${rows.length} of ${partitions.length} partitions · ${reason} (${moves} LIS move${moves === 1 ? "" : "s"})`
    );
  }

  function syncRouteVisibility() {
    const showChart = activeRoute === "overview" || activeRoute === "wal";
    const showTable = activeRoute === "overview" || activeRoute === "partitions";
    sess.setBoolProp(chartCard.card, 5, !showChart);
    sess.setBoolProp(tableCard.card, 5, !showTable);
    if (activeRoute === "ssr") {
      detailTabs.activate("ssr");
    } else if (activeRoute === "wal") {
      detailTabs.activate("replica");
    }
    sess.setText(
      runtimeSummary,
      `Route: ${activeRoute} · rev ${sess.revision} · zero innerHTML`
    );
  }

  function paintChartDom() {
    const chartNode = host.resolveLiveNode(chartHost.slot, chartHost.generation);
    if (chartNode) {
      chartNode.replaceChildren(buildLatencyChartSvg(doc, latencySeries));
    }
  }

  function advanceTelemetryTick(sealedCheckpoint = false) {
    epoch += 1;
    let totalOps = 0;
    let maxP99 = 0;
    partitions = partitions.map((p, idx) => {
      const wave = ((epoch + idx * 3) % 5) - 2;
      const nextP99 = Math.max(0.7, Math.min(4.2, Number((p.p99 + wave * 0.15).toFixed(1))));
      const nextOps = Math.max(18000, p.ops + wave * 1150);
      const nextWal = sealedCheckpoint ? Math.max(18, Math.round(p.walPct * 0.45)) : Math.min(92, p.walPct + 3);
      const compacting = nextWal >= 82;
      totalOps += nextOps;
      if (nextP99 > maxP99) maxP99 = nextP99;
      return {
        ...p,
        p99: nextP99,
        ops: nextOps,
        walPct: nextWal,
        status: compacting
          ? { tone: "warning", label: "Compacting" }
          : { tone: "positive", label: "Healthy" },
        log: sealedCheckpoint
          ? `epoch ${epoch} · WAL checkpoint sealed · segment compacted to ${nextWal}%`
          : `epoch ${epoch} · committed quorum batch in ${nextP99.toFixed(1)} ms · ${nextOps.toLocaleString("en-US")} ops/s`,
      };
    });

    const avgP99 = Number(
      (partitions.reduce((acc, p) => acc + p.p99, 0) / partitions.length).toFixed(1)
    );
    const medP50 = Number(Math.max(0.5, avgP99 * 0.48).toFixed(1));
    latencySeries = [...latencySeries.slice(1), { epoch, p50: medP50, p99: avgP99 }];

    if (shell.badgeHandle) {
      shell.badgeHandle.update("positive", `us-global · epoch ${epoch.toLocaleString("en-US")}`);
    }
    alertBanner.update({
      tone: sealedCheckpoint ? "accent" : "positive",
      title: sealedCheckpoint
        ? `Checkpoint sealed at epoch ${epoch.toLocaleString("en-US")}`
        : `Epoch ${epoch.toLocaleString("en-US")} quorum healthy`,
      detail: `Peak partition p99 ${maxP99.toFixed(1)} ms (SLA <= 5.0 ms) · Aggregate ${totalOps.toLocaleString("en-US")} ops/s`,
    });
    kpiP99.update({
      value: `${avgP99.toFixed(1)} ms`,
      delta: `${avgP99 <= 1.8 ? "-0.2" : "+0.1"} ms vs 15m baseline`,
      tone: avgP99 <= 2.5 ? "positive" : "warning",
    });
    kpiOps.update({
      value: `${totalOps.toLocaleString("en-US")} ops/s`,
      delta: "+11% vs 15m baseline",
    });
    const compactCount = partitions.filter((p) => p.status.tone === "warning").length;
    kpiQuorum.update({
      value: `${partitions.length} / ${partitions.length}`,
      delta: compactCount ? `${compactCount} compacting WAL` : "All segments nominal",
    });
    kpiFrame.update({
      value: `${lastBatchBytes} B`,
      delta: `AWB1 rev ${sess.revision}`,
    });

    sess.setText(
      ssrSummaryNote,
      `O(K) manifest at epoch ${epoch}: ${obsSsrSample.markedNodes} interactive slots stamped`
    );
    sess.setText(
      ssrSidecarCode,
      obsSsrSample.resumeJson.replace(`"epoch":1408`, `"epoch":${epoch}`)
    );

    refreshTable(sealedCheckpoint ? "Checkpoint sealed" : "Telemetry tick");
    refreshDetailInspector();
    queueMicrotask(paintChartDom);
  }

  runtime.commitToHost();
  kpiFrame.update({
    value: `${lastBatchBytes} B`,
    delta: `Initial mount (${sess.revision} frame)`,
  });
  sess.beginFrame(false);
  kpiFrame.update({
    value: `${lastBatchBytes} B`,
    delta: "Initial mount batch",
  });
  runtime.commitToHost();
  host.installEventDelegation();
  paintChartDom();

  // Sync Dawn/Dusk theme toggle from the outer documentation header if clicked
  if (typeof MutationObserver === "function" && doc.documentElement) {
    const obs = new MutationObserver(() => {
      const nextTheme =
        doc.documentElement.dataset.vesperTheme === "dawn" ? "dawn" : "dusk";
      const shellEl = host.resolveLiveNode(shell.root.slot, shell.root.generation);
      if (shellEl) {
        shellEl.setAttribute("class", `aw-shell aw-theme-${nextTheme}`);
      }
    });
    obs.observe(doc.documentElement, {
      attributes: true,
      attributeFilter: ["data-vesper-theme"],
    });
  }

  return {
    runtime,
    shell,
    dataTable,
    checkpointModal,
    sealBtn,
    advanceTelemetryTick,
    getEpoch: () => epoch,
  };
}

// Entrypoint invoked by website/site.js whenever `[data-aura-web-showcase]` is present.
export function mountAuraWebShowcase(doc = document) {
  const ksEl = doc.querySelector("[data-aura-kitchen-sink]");
  const galEl = doc.querySelector("[data-aura-component-gallery]");
  const obsEl = doc.querySelector("[data-aura-observatory-app]");

  const mounted = {};
  if (ksEl) mounted.kitchenSink = mountKitchenSinkWorkbench(doc, ksEl);
  if (galEl) mounted.gallery = mountComponentGallery(doc, galEl);
  if (obsEl) mounted.observatory = mountObservatoryExampleApp(doc, obsEl);
  return mounted;
}
