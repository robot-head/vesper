// website/aura-web-host.js
// Capability-attenuated browser host runtime for @vesper/aura-web (manuscript §40.9–§40.10).
// Interprets non-malleable AWB1 binary DOM command batches in a single Wasm-to-JS pass,
// refreshes views across WebAssembly.Memory.prototype.grow, preserves controlled-input
// selection ranges, attaches to O(K) data-v SSR markers, replays early user events, and
// operates with zero innerHTML, outerHTML, eval, or inline on* sinks (Trusted Types safe).

export const BATCH_MAGIC = 0x41574231;
export const EVENT_MAGIC = 0x41574531;
export const PROTOCOL_VERSION = 1;

export const BATCH_HEADER_BYTES = 24;
export const PATCH_CMD_BYTES = 16;
export const STR_DESC_BYTES = 8;
export const EVENT_HEADER_BYTES = 24;

export const HDR_OFF_MAGIC = 0;
export const HDR_OFF_VERSION = 4;
export const HDR_OFF_FLAGS = 6;
export const HDR_OFF_CMD_COUNT = 8;
export const HDR_OFF_STR_COUNT = 12;
export const HDR_OFF_UTF8_LEN = 16;
export const HDR_OFF_REVISION = 20;

export const CMD_OFF_OPCODE = 0;
export const CMD_OFF_FLAGS = 1;
export const CMD_OFF_CODE = 2;
export const CMD_OFF_TARGET_SLOT = 4;
export const CMD_OFF_TARGET_GEN = 8;
export const CMD_OFF_AUX_WORD = 12;

export const EVT_OFF_MAGIC = 0;
export const EVT_OFF_VERSION = 4;
export const EVT_OFF_KIND = 6;
export const EVT_OFF_TARGET_SLOT = 8;
export const EVT_OFF_TARGET_GEN = 12;
export const EVT_OFF_DETAIL_A = 16;
export const EVT_OFF_PAYLOAD_LEN = 20;

export const STR_OFF_UTF8_OFFSET = 0;
export const STR_OFF_UTF8_LEN = 4;

export const MAX_EVENT_PAYLOAD_BYTES = 4096;

export const CMD_FLAG_TEXT_INPUT_SYNC = 1;
export const CMD_FLAG_BOOL_TRUE = 2;
export const CMD_FLAG_KEEP_BINDING = 4;

export const OP_NOP = 0;
export const OP_CREATE_ELEM = 1;
export const OP_CREATE_TEXT = 2;
export const OP_SET_TEXT = 3;
export const OP_SET_ATTR = 4;
export const OP_REMOVE_ATTR = 5;
export const OP_SET_VALUE_PROP = 6;
export const OP_SET_BOOL_PROP = 7;
export const OP_APPEND_CHILD = 8;
export const OP_MOVE_BEFORE = 9;
export const OP_SELECT_PARENT = 10;
export const OP_REMOVE_NODE = 11;
export const OP_REGISTER_TEMPLATE = 12;
export const OP_CLONE_TEMPLATE = 13;
export const OP_NAV_CURSOR = 14;
export const OP_SET_EVENTS = 15;
export const OP_FOCUS_NODE = 16;

export const NAV_FIRST_CHILD = 1;
export const NAV_NEXT_SIBLING = 2;

export const EVT_CLICK = 1;
export const EVT_INPUT = 2;
export const EVT_CHANGE = 3;
export const EVT_KEYDOWN = 4;
export const EVT_SUBMIT = 5;
export const EVT_FOCUS = 6;
export const EVT_BLUR = 7;

export const LISTEN_CLICK_BIT = 1;
export const LISTEN_INPUT_BIT = 2;
export const LISTEN_CHANGE_BIT = 4;
export const LISTEN_KEYDOWN_BIT = 8;
export const LISTEN_SUBMIT_BIT = 16;
export const LISTEN_FOCUS_BIT = 32;
export const LISTEN_BLUR_BIT = 64;

export const DISPATCH_OK = 0;
export const DISPATCH_PREVENT_DEFAULT = 1;
export const DISPATCH_STOP_PROPAGATION = 2;
export const DISPATCH_HAS_BATCH = 4;
export const DISPATCH_STALE_HANDLE = 8;
export const DISPATCH_FAULT = 0x80000000;

export const ROOT_SLOT = 0;
export const INITIAL_GENERATION = 1;
export const SLOT_NONE = 0xffffffff;

const ASCII_FAST_PATH_MAX_BYTES = 24;
const ASCII_MAX_BYTE = 0x7f;
const MAX_EARLY_EVENT_QUEUE = 256;

// Closed tag lookup table matching packages/vesper-aura-web/src/codes.ves (indices 1..18).
export const ALLOWED_TAGS = Object.freeze([
  null,
  "div",
  "span",
  "button",
  "input",
  "main",
  "nav",
  "section",
  "header",
  "footer",
  "ul",
  "li",
  "p",
  "h1",
  "h2",
  "label",
  "code",
  "form",
  "a",
]);

// The attribute that also sets an element's inline width.
const ATTR_NAME_WIDTH_PX = "data-width-px";

// Closed attribute lookup table matching src/codes.ves (indices 1..18, zero on* handlers).
export const ALLOWED_ATTRS = Object.freeze([
  null,
  "class",
  "id",
  "role",
  "aria-label",
  "aria-live",
  "aria-expanded",
  "aria-selected",
  "aria-controls",
  "aria-hidden",
  "placeholder",
  "type",
  "name",
  "href",
  "for",
  "title",
  "data-key",
  ATTR_NAME_WIDTH_PX,
  "aria-checked",
]);

export const ALLOWED_BOOL_PROPS = Object.freeze([
  null,
  "disabled",
  "checked",
  "readOnly",
  "required",
  "hidden",
]);

const SELECTABLE_INPUT_TYPES = new Set(["text", "search", "url", "tel", "password"]);

const EVENT_TYPE_MAP = Object.freeze([
  ["click", EVT_CLICK, LISTEN_CLICK_BIT, false],
  ["input", EVT_INPUT, LISTEN_INPUT_BIT, false],
  ["change", EVT_CHANGE, LISTEN_CHANGE_BIT, false],
  ["keydown", EVT_KEYDOWN, LISTEN_KEYDOWN_BIT, false],
  ["submit", EVT_SUBMIT, LISTEN_SUBMIT_BIT, false],
  ["focus", EVT_FOCUS, LISTEN_FOCUS_BIT, true],
  ["blur", EVT_BLUR, LISTEN_BLUR_BIT, true],
]);

const SHARED_UTF8_DECODER = new TextDecoder("utf-8");
const SHARED_UTF8_ENCODER = new TextEncoder();

// The URL parser drops tabs and line breaks wherever they appear, and leading
// control characters and spaces.
export function isSafeUri(value) {
  const trimmed = String(value)
    .replace(/[\t\n\r]/g, "")
    .replace(/^[\u0000-\u0020]+/, "")
    .toLowerCase();
  if (
    trimmed.startsWith("javascript:") ||
    trimmed.startsWith("vbscript:") ||
    trimmed.startsWith("data:")
  ) {
    return false;
  }
  return true;
}

function decodeShortAsciiOrNull(u8, start, len) {
  if (len > ASCII_FAST_PATH_MAX_BYTES) {
    return null;
  }
  let out = "";
  for (let i = 0; i < len; i += 1) {
    const byte = u8[start + i];
    if (byte > ASCII_MAX_BYTE) {
      return null;
    }
    out += String.fromCharCode(byte);
  }
  return out;
}

function buildTemplateTree(doc, specNode) {
  if (typeof specNode === "string") {
    return doc.createTextNode(specNode);
  }
  const tagName = ALLOWED_TAGS[specNode.tag];
  if (!tagName) {
    throw new Error(`AuraWeb SecurityFault: forbidden template tag code ${specNode.tag}`);
  }
  const el = doc.createElement(tagName);
  if (Array.isArray(specNode.attrs)) {
    for (const [attrCode, attrVal] of specNode.attrs) {
      const attrName = ALLOWED_ATTRS[attrCode];
      if (!attrName) {
        throw new Error(`AuraWeb SecurityFault: forbidden template attr code ${attrCode}`);
      }
      if (attrName === "href" && !isSafeUri(attrVal)) {
        throw new Error("AuraWeb SecurityFault: unsafe URI in template");
      }
      el.setAttribute(attrName, String(attrVal));
    }
  }
  if (Array.isArray(specNode.children)) {
    for (const childSpec of specNode.children) {
      el.appendChild(buildTemplateTree(doc, childSpec));
    }
  }
  return el;
}

// Installs a lightweight (<1.5 KiB) pre-Wasm root event buffer for SSR pages. It
// keeps each event's target, because which ancestor subscribes to the event is
// known only once the page resumes.
export function createEarlyEventBuffer(rootEl, maxQueue = MAX_EARLY_EVENT_QUEUE) {
  const queue = [];
  const removers = [];

  for (const [domName, kindCode, maskBit, useCapture] of EVENT_TYPE_MAP) {
    const handler = (ev) => {
      if (queue.length >= maxQueue) {
        return;
      }
      let cur = ev.target;
      while (cur && cur !== rootEl.parentNode) {
        if (cur.getAttribute && cur.getAttribute("data-v")) {
          queue.push({
            kindCode,
            maskBit,
            target: ev.target,
            targetValue: String(ev.target.value ?? ""),
            detailA: Number(ev.keyCode ?? 0) >>> 0,
          });
          break;
        }
        cur = cur.parentNode;
      }
    };
    rootEl.addEventListener(domName, handler, useCapture);
    removers.push(() => rootEl.removeEventListener(domName, handler, useCapture));
  }

  return {
    drain() {
      for (const remove of removers) {
        remove();
      }
      removers.length = 0;
      return queue.splice(0, queue.length);
    },
    size() {
      return queue.length;
    },
  };
}

export class AuraWebHost {
  constructor({ documentRef, rootElement, wasmExports, onBatchApplied = null }) {
    this.doc = documentRef;
    this.root = rootElement;
    this.exports = wasmExports;
    this.onBatchApplied = onBatchApplied;

    this.cachedBuffer = null;
    this.u8 = null;
    this.dv = null;

    // Flat generational DOM node slab (slot 0 = rootElement).
    this.nodes = [rootElement];
    this.generations = [INITIAL_GENERATION];
    this.listenMasks = [0];
    this.preventMasks = [0];
    this.nodeSlotSymbol = Symbol("auraSlot");
    rootElement[this.nodeSlotSymbol] = ROOT_SLOT;

    this.templates = new Map();
    this.activeParentSlot = ROOT_SLOT;
    this.navCursor = null;
    this.lastRevision = 0;
    this.delegatedUnsubs = [];
  }

  // Rebinds Uint8Array and DataView whenever WebAssembly.Memory.prototype.grow
  // detaches the backing ArrayBuffer.
  refreshMemoryViews() {
    const buf = this.exports.memory.buffer;
    if (buf !== this.cachedBuffer || !this.u8 || this.u8.byteLength === 0) {
      this.cachedBuffer = buf;
      this.u8 = new Uint8Array(buf);
      this.dv = new DataView(buf);
    }
  }

  ensureSlotCapacity(slot) {
    while (this.nodes.length <= slot) {
      this.nodes.push(null);
      this.generations.push(0);
      this.listenMasks.push(0);
      this.preventMasks.push(0);
    }
  }

  bindSlot(slot, generation, domNode) {
    this.ensureSlotCapacity(slot);
    this.nodes[slot] = domNode;
    this.generations[slot] = generation >>> 0;
    if (domNode && typeof domNode === "object") {
      domNode[this.nodeSlotSymbol] = slot >>> 0;
    }
  }

  resolveLiveNode(slot, expectedGen) {
    if (slot >= this.nodes.length) {
      return null;
    }
    if ((this.generations[slot] >>> 0) !== (expectedGen >>> 0)) {
      return null;
    }
    return this.nodes[slot];
  }

  decodeBatchStrings(descOffset, strCount, utf8Offset, utf8Len) {
    if (strCount === 0) {
      return [];
    }
    const strings = new Array(strCount);
    let fullText = null;
    let allAscii = true;

    for (let i = 0; i < strCount; i += 1) {
      const base = descOffset + i * STR_DESC_BYTES;
      const relOff = this.dv.getUint32(base + STR_OFF_UTF8_OFFSET, true);
      const byteLen = this.dv.getUint32(base + STR_OFF_UTF8_LEN, true);
      if (relOff + byteLen > utf8Len) {
        throw new Error("AuraWeb WireFault: string span exceeds batch UTF-8 pool");
      }
      const fast = decodeShortAsciiOrNull(this.u8, utf8Offset + relOff, byteLen);
      if (fast !== null) {
        strings[i] = fast;
      } else {
        strings[i] = null;
        allAscii = false;
      }
    }

    if (!allAscii) {
      // Decode non-ASCII spans with a single shared TextDecoder instance.
      for (let i = 0; i < strCount; i += 1) {
        if (strings[i] === null) {
          const base = descOffset + i * STR_DESC_BYTES;
          const relOff = this.dv.getUint32(base + STR_OFF_UTF8_OFFSET, true);
          const byteLen = this.dv.getUint32(base + STR_OFF_UTF8_LEN, true);
          const sub = this.u8.subarray(utf8Offset + relOff, utf8Offset + relOff + byteLen);
          fullText = SHARED_UTF8_DECODER.decode(sub);
          strings[i] = fullText;
        }
      }
    }
    return strings;
  }

  applyBatchFromMemory(batchPtr, batchByteLen) {
    this.refreshMemoryViews();
    if (batchByteLen < BATCH_HEADER_BYTES || batchPtr + batchByteLen > this.u8.byteLength) {
      throw new Error("AuraWeb WireFault: truncated or out-of-bounds command batch");
    }

    const magic = this.dv.getUint32(batchPtr + HDR_OFF_MAGIC, true);
    if (magic !== BATCH_MAGIC) {
      throw new Error(`AuraWeb WireFault: invalid batch magic 0x${magic.toString(16)}`);
    }
    const version = this.dv.getUint16(batchPtr + HDR_OFF_VERSION, true);
    if (version !== PROTOCOL_VERSION) {
      throw new Error(`AuraWeb WireFault: unsupported protocol version ${version}`);
    }
    const batchFlags = this.dv.getUint16(batchPtr + HDR_OFF_FLAGS, true);
    const cmdCount = this.dv.getUint32(batchPtr + HDR_OFF_CMD_COUNT, true);
    const strCount = this.dv.getUint32(batchPtr + HDR_OFF_STR_COUNT, true);
    const utf8Len = this.dv.getUint32(batchPtr + HDR_OFF_UTF8_LEN, true);
    const revision = this.dv.getUint32(batchPtr + HDR_OFF_REVISION, true);

    const cmdBytes = cmdCount * PATCH_CMD_BYTES;
    const descBytes = strCount * STR_DESC_BYTES;
    const expectedTotal = BATCH_HEADER_BYTES + cmdBytes + descBytes + utf8Len;
    if (expectedTotal !== batchByteLen) {
      throw new Error(
        `AuraWeb WireFault: non-malleable length mismatch (${expectedTotal} !== ${batchByteLen})`
      );
    }

    const cmdStart = batchPtr + BATCH_HEADER_BYTES;
    const descStart = cmdStart + cmdBytes;
    const utf8Start = descStart + descBytes;
    const strings = this.decodeBatchStrings(descStart, strCount, utf8Start, utf8Len);

    let applied = 0;
    for (let i = 0; i < cmdCount; i += 1) {
      const off = cmdStart + i * PATCH_CMD_BYTES;
      const opcode = this.u8[off + CMD_OFF_OPCODE];
      const cmdFlags = this.u8[off + CMD_OFF_FLAGS];
      const code = this.dv.getUint16(off + CMD_OFF_CODE, true);
      const targetSlot = this.dv.getUint32(off + CMD_OFF_TARGET_SLOT, true);
      const targetGen = this.dv.getUint32(off + CMD_OFF_TARGET_GEN, true);
      const auxWord = this.dv.getUint32(off + CMD_OFF_AUX_WORD, true);

      switch (opcode) {
        case OP_NOP:
          break;

        case OP_CREATE_ELEM: {
          const tagName = ALLOWED_TAGS[code];
          if (!tagName) {
            throw new Error(`AuraWeb SecurityFault: forbidden element tag code ${code}`);
          }
          const el = this.doc.createElement(tagName);
          this.bindSlot(targetSlot, targetGen, el);
          this.listenMasks[targetSlot] = 0;
          this.preventMasks[targetSlot] = 0;
          this.navCursor = el;
          applied += 1;
          break;
        }

        case OP_CREATE_TEXT: {
          const textVal = strings[auxWord] ?? "";
          const tn = this.doc.createTextNode(textVal);
          this.bindSlot(targetSlot, targetGen, tn);
          this.navCursor = tn;
          applied += 1;
          break;
        }

        case OP_SET_TEXT: {
          const node = this.resolveLiveNode(targetSlot, targetGen);
          if (node) {
            const nextText = strings[auxWord] ?? "";
            if (node.textContent !== nextText) {
              node.textContent = nextText;
            }
            applied += 1;
          }
          break;
        }

        case OP_SET_ATTR: {
          const attrName = ALLOWED_ATTRS[code];
          if (!attrName) {
            throw new Error(`AuraWeb SecurityFault: forbidden attribute code ${code}`);
          }
          const attrVal = strings[auxWord] ?? "";
          if (attrName === "href" && !isSafeUri(attrVal)) {
            throw new Error("AuraWeb SecurityFault: rejected unsafe URI scheme");
          }
          const node = this.resolveLiveNode(targetSlot, targetGen);
          if (node) {
            node.setAttribute(attrName, attrVal);
            if (attrName === ATTR_NAME_WIDTH_PX && node.style) {
              const px = Number(attrVal);
              if (Number.isFinite(px) && px >= 0) {
                node.style.width = `${px}px`;
              }
            }
            applied += 1;
          }
          break;
        }

        case OP_REMOVE_ATTR: {
          const attrName = ALLOWED_ATTRS[code];
          if (!attrName) {
            throw new Error(`AuraWeb SecurityFault: forbidden attribute code ${code}`);
          }
          const node = this.resolveLiveNode(targetSlot, targetGen);
          if (node) {
            node.removeAttribute(attrName);
            if (attrName === ATTR_NAME_WIDTH_PX && node.style) {
              node.style.width = "";
            }
            applied += 1;
          }
          break;
        }

        case OP_SET_VALUE_PROP: {
          const node = this.resolveLiveNode(targetSlot, targetGen);
          if (node) {
            const nextVal = strings[auxWord] ?? "";
            if (node.value !== nextVal) {
              const inputType = String(node.type || "text").toLowerCase();
              const canPreserveCaret =
                (cmdFlags & CMD_FLAG_TEXT_INPUT_SYNC) !== 0 &&
                SELECTABLE_INPUT_TYPES.has(inputType) &&
                typeof node.selectionStart === "number" &&
                typeof node.setSelectionRange === "function";

              const prevStart = canPreserveCaret ? node.selectionStart : null;
              const prevEnd = canPreserveCaret ? node.selectionEnd : null;
              const prevDir = canPreserveCaret ? node.selectionDirection || "none" : "none";

              node.value = nextVal;

              if (canPreserveCaret && prevStart !== null && prevEnd !== null) {
                const clampedStart = Math.min(prevStart, nextVal.length);
                const clampedEnd = Math.min(prevEnd, nextVal.length);
                node.setSelectionRange(clampedStart, clampedEnd, prevDir);
              }
            }
            applied += 1;
          }
          break;
        }

        case OP_SET_BOOL_PROP: {
          const propName = ALLOWED_BOOL_PROPS[code];
          if (!propName) {
            throw new Error(`AuraWeb SecurityFault: forbidden boolean property code ${code}`);
          }
          const node = this.resolveLiveNode(targetSlot, targetGen);
          if (node) {
            node[propName] = (cmdFlags & CMD_FLAG_BOOL_TRUE) !== 0;
            applied += 1;
          }
          break;
        }

        case OP_APPEND_CHILD: {
          const parent = this.resolveLiveNode(targetSlot, targetGen);
          const child = this.nodes[auxWord] ?? null;
          if (parent && child) {
            parent.appendChild(child);
            applied += 1;
          }
          break;
        }

        case OP_SELECT_PARENT: {
          const parent = this.resolveLiveNode(targetSlot, targetGen);
          if (parent) {
            this.activeParentSlot = targetSlot;
            applied += 1;
          }
          break;
        }

        case OP_MOVE_BEFORE: {
          const parent = this.nodes[this.activeParentSlot] ?? this.root;
          const child = this.resolveLiveNode(targetSlot, targetGen);
          if (parent && child) {
            const anchor = auxWord === SLOT_NONE ? null : this.nodes[auxWord] ?? null;
            parent.insertBefore(child, anchor);
            applied += 1;
          }
          break;
        }

        case OP_REMOVE_NODE: {
          const node = this.resolveLiveNode(targetSlot, targetGen);
          if (node && targetSlot !== ROOT_SLOT) {
            if (node.parentNode) {
              node.parentNode.removeChild(node);
            }
            if ((cmdFlags & CMD_FLAG_KEEP_BINDING) === 0) {
              delete node[this.nodeSlotSymbol];
              this.nodes[targetSlot] = null;
              this.listenMasks[targetSlot] = 0;
              this.preventMasks[targetSlot] = 0;
              this.generations[targetSlot] = (targetGen + 1) >>> 0;
            }
            applied += 1;
          }
          break;
        }

        case OP_REGISTER_TEMPLATE: {
          const jsonSpec = JSON.parse(strings[auxWord] ?? "{}");
          const prototypeNode = buildTemplateTree(this.doc, jsonSpec);
          this.templates.set(code, prototypeNode);
          applied += 1;
          break;
        }

        case OP_CLONE_TEMPLATE: {
          const tpl = this.templates.get(code);
          if (!tpl) {
            throw new Error(`AuraWeb WireFault: unknown template id ${code}`);
          }
          const cloned = tpl.cloneNode(true);
          this.bindSlot(targetSlot, targetGen, cloned);
          this.navCursor = cloned;
          applied += 1;
          break;
        }

        case OP_NAV_CURSOR: {
          let cur = this.navCursor;
          for (let step = 0; step < auxWord && cur; step += 1) {
            cur = code === NAV_FIRST_CHILD ? cur.firstChild : cur.nextSibling;
          }
          if (!cur) {
            throw new Error("AuraWeb WireFault: template cursor navigation out of bounds");
          }
          this.navCursor = cur;
          this.bindSlot(targetSlot, targetGen, cur);
          applied += 1;
          break;
        }

        case OP_SET_EVENTS: {
          const node = this.resolveLiveNode(targetSlot, targetGen);
          if (node) {
            this.listenMasks[targetSlot] = code;
            this.preventMasks[targetSlot] = auxWord & 0xffff;
            applied += 1;
          }
          break;
        }

        case OP_FOCUS_NODE: {
          const node = this.resolveLiveNode(targetSlot, targetGen);
          if (node && typeof node.focus === "function") {
            node.focus();
            applied += 1;
          }
          break;
        }

        default:
          throw new Error(`AuraWeb WireFault: unknown opcode ${opcode}`);
      }
    }

    this.lastRevision = revision;
    if (typeof this.onBatchApplied === "function") {
      this.onBatchApplied({
        batchPtr,
        batchByteLen,
        revision,
        batchFlags,
        cmdCount,
        strCount,
        utf8Len,
        applied,
      });
    }
    return applied;
  }

  // The nearest of `target` and its ancestors that subscribes to `maskBit`.
  findSubscriber(target, maskBit) {
    let cur = target;
    while (cur && cur !== this.root.parentNode) {
      const slot = cur[this.nodeSlotSymbol];
      if (typeof slot === "number" && (this.listenMasks[slot] & maskBit) !== 0) {
        return { node: cur, slot, generation: this.generations[slot] >>> 0 };
      }
      cur = cur.parentNode;
    }
    return null;
  }

  installEventDelegation() {
    this.teardownEventDelegation();
    for (const [domName, kindCode, maskBit, useCapture] of EVENT_TYPE_MAP) {
      const listener = (ev) => {
        const found = this.findSubscriber(ev.target, maskBit);
        if (!found) {
          return;
        }
        const { node, slot, generation } = found;
        if ((this.preventMasks[slot] & maskBit) !== 0 && typeof ev.preventDefault === "function") {
          ev.preventDefault();
        }
        const payload =
          kindCode === EVT_INPUT || kindCode === EVT_CHANGE
            ? String(node.value ?? "")
            : "";
        const keyDetail =
          kindCode === EVT_KEYDOWN
            ? Number(ev.keyCode || (ev.key === "Escape" ? 27 : ev.key === "ArrowRight" ? 39 : ev.key === "ArrowLeft" ? 37 : 0)) >>> 0
            : Number(ev.keyCode ?? 0) >>> 0;
        const flags = this.dispatchEventToWasm(
          kindCode,
          slot,
          generation,
          keyDetail,
          payload
        );
        if ((flags & DISPATCH_PREVENT_DEFAULT) !== 0 && typeof ev.preventDefault === "function") {
          ev.preventDefault();
        }
        if ((flags & DISPATCH_STOP_PROPAGATION) !== 0 && typeof ev.stopPropagation === "function") {
          ev.stopPropagation();
        }
      };
      this.root.addEventListener(domName, listener, useCapture);
      this.delegatedUnsubs.push(() => this.root.removeEventListener(domName, listener, useCapture));
    }
  }

  teardownEventDelegation() {
    for (const unsub of this.delegatedUnsubs) {
      unsub();
    }
    this.delegatedUnsubs.length = 0;
  }

  dispatchEventToWasm(kindCode, slot, generation, detailA = 0, payloadText = "") {
    const encodedPayload = payloadText ? SHARED_UTF8_ENCODER.encode(payloadText) : new Uint8Array(0);
    if (encodedPayload.byteLength > MAX_EVENT_PAYLOAD_BYTES) {
      throw new Error("AuraWeb BudgetFault: event payload exceeds MAX_EVENT_PAYLOAD_BYTES");
    }
    const totalLen = EVENT_HEADER_BYTES + encodedPayload.byteLength;
    const eventPtr = this.exports.aura_web_alloc_event(totalLen) >>> 0;
    if (eventPtr === 0) {
      return DISPATCH_FAULT;
    }

    this.refreshMemoryViews();
    this.dv.setUint32(eventPtr + EVT_OFF_MAGIC, EVENT_MAGIC, true);
    this.dv.setUint16(eventPtr + EVT_OFF_VERSION, PROTOCOL_VERSION, true);
    this.dv.setUint16(eventPtr + EVT_OFF_KIND, kindCode, true);
    this.dv.setUint32(eventPtr + EVT_OFF_TARGET_SLOT, slot >>> 0, true);
    this.dv.setUint32(eventPtr + EVT_OFF_TARGET_GEN, generation >>> 0, true);
    this.dv.setUint32(eventPtr + EVT_OFF_DETAIL_A, detailA >>> 0, true);
    this.dv.setUint32(eventPtr + EVT_OFF_PAYLOAD_LEN, encodedPayload.byteLength, true);
    if (encodedPayload.byteLength > 0) {
      this.u8.set(encodedPayload, eventPtr + EVENT_HEADER_BYTES);
    }

    const resultFlags = this.exports.aura_web_dispatch_event(eventPtr, totalLen) >>> 0;
    if ((resultFlags & DISPATCH_HAS_BATCH) !== 0 && resultFlags !== DISPATCH_FAULT) {
      const batchPtr = this.exports.aura_web_batch_ptr() >>> 0;
      const batchLen = this.exports.aura_web_batch_len() >>> 0;
      if (batchLen > 0) {
        this.applyBatchFromMemory(batchPtr, batchLen);
      }
    }
    return resultFlags;
  }

  // Attaches strictly to the K SSR-marked `[data-v="slot:gen"]` elements in O(K)
  // without re-executing or traversing unmarked static subtrees, then replays early events.
  attachResumable(resumeManifest, earlyEventBuffer = null) {
    const markedElements = this.root.querySelectorAll("[data-v]");
    const markerIndex = new Map();
    for (const el of markedElements) {
      const raw = el.getAttribute("data-v");
      if (raw) {
        markerIndex.set(raw, el);
      }
    }

    let attachedCount = 0;
    for (const [slot, generation, listenMask, preventMask = 0] of resumeManifest.slots ?? []) {
      const key = `${slot}:${generation}`;
      const el = markerIndex.get(key);
      if (el) {
        this.bindSlot(slot, generation, el);
        this.listenMasks[slot] = listenMask;
        this.preventMasks[slot] = preventMask;
        if (typeof this.exports.aura_web_resume_slot === "function") {
          this.exports.aura_web_resume_slot(slot, generation, listenMask);
        }
        attachedCount += 1;
      }
    }

    this.installEventDelegation();

    let replayedCount = 0;
    if (earlyEventBuffer) {
      // Every event is resolved before the first is replayed, so a batch that
      // one replay applies cannot change where a later event goes.
      const pending = earlyEventBuffer
        .drain()
        .map((item) => ({ item, found: this.findSubscriber(item.target, item.maskBit) }));
      for (const { item, found } of pending) {
        if (!found) {
          continue;
        }
        const takesValue = item.kindCode === EVT_INPUT || item.kindCode === EVT_CHANGE;
        const value = found.node === item.target ? item.targetValue : String(found.node.value ?? "");
        const res = this.dispatchEventToWasm(
          item.kindCode,
          found.slot,
          found.generation,
          item.detailA,
          takesValue ? value : ""
        );
        if ((res & DISPATCH_STALE_HANDLE) === 0 && res !== DISPATCH_FAULT) {
          replayedCount += 1;
        }
      }
    }

    return { attachedCount, replayedCount, epoch: resumeManifest.epoch ?? 0 };
  }
}
