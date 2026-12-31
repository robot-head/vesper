// Draws the virtual memory of one debugger step: each segment as rows of cache
// lines with a column per byte, and the objects in it.
import { CACHE_LINE_BYTES, el, meta, pill } from './layout-explorer.js';
import { arenaAddress, cacheLines, hexAddress, linesTouched, memoryAt } from './memory-map.js';

// The most cache lines drawn for one segment.
const MAX_LINES = 32;
// About how many characters fit for each byte of a piece's width.
const CHARS_PER_BYTE = 1.3;
// The bytes between two marks on the ruler.
const RULER_BYTES = 16;
// A piece this wide has room for its name.
const NAME_BYTES = 4;

const LEGEND = [
  ['is-value', 'value'],
  ['is-pointer', 'pointer'],
  ['is-tag', 'enum tag'],
  ['is-unused', 'unused or padding'],
  ['is-spare', 'spare capacity'],
  ['is-changed', 'written by this step'],
  ['borrow-read', 'borrowed'],
  ['borrow-write', 'inout'],
];

const partName = (object, part) => `${object.name}${part.path}`;

function legend() {
  const list = el('ul', 'mem-legend');
  for (const [tone, label] of LEGEND) {
    const item = el('li');
    item.append(el('span', `mem-swatch ${tone}`), document.createTextNode(label));
    list.append(item);
  }
  return list;
}

function targetOf(plan, target) {
  if (!target) return null;
  if (target.heapId !== undefined) {
    const cell = plan.heap.get(target.heapId);
    return cell && { address: cell.address, key: `h${target.heapId}` };
  }
  return { address: arenaAddress(target.regionId) + (target.offset ?? 0), key: null };
}

function pieceButton({ object, part, column, length, first }, view) {
  const cell = el('button', `mem-cell is-${part.kind}`);
  cell.type = 'button';
  cell.style.gridColumn = `${column + 1} / span ${length}`;
  if (object.status !== 'live') cell.classList.add('is-dead');
  if (part.changed) cell.classList.add('is-changed');
  if (part.borrow) cell.classList.add(`borrow-${part.borrow}`);
  if (object.key === view.selected) cell.classList.add('is-selected');
  if (first) cell.classList.add('is-start');
  const name = partName(object, part);
  // The label clips inside its own box, so a narrow piece keeps its start.
  const label = el('span', 'mem-cell-text', length >= NAME_BYTES ? name : '');
  cell.append(label);
  const value = ` = ${part.text}`;
  // Narrow screens hide the value, which the object's row still gives.
  if (part.text && name.length + value.length <= length * CHARS_PER_BYTE) label.append(el('span', 'mem-cell-value', value));
  const address = hexAddress(object.address + part.offset);
  cell.title = `${object.owner} \u00b7 ${name}: ${part.type} = ${part.text} \u00b7 ${part.size} B at ${address} (+${part.offset})`;
  cell.setAttribute('aria-label', cell.title);
  cell.dataset.object = object.key;
  cell.onclick = () => view.onSelect(object.key);
  return cell;
}

function lineMap(segment, view) {
  const map = el('div', 'mem-map');
  map.style.setProperty('--cache-line-bytes', CACHE_LINE_BYTES);
  const ruler = el('div', 'mem-line mem-ruler');
  const marks = el('div', 'mem-ticks');
  ruler.append(el('span', 'mem-address', `${CACHE_LINE_BYTES} B line`));
  for (let offset = 0; offset < CACHE_LINE_BYTES; offset += RULER_BYTES) marks.append(el('span', '', `+${offset}`));
  ruler.append(marks);
  map.append(ruler);

  const lines = cacheLines(segment.objects);
  let previous = null;
  for (const { address, pieces } of lines.slice(0, MAX_LINES)) {
    if (previous !== null && address > previous + CACHE_LINE_BYTES) {
      map.append(el('div', 'mem-gap', `\u22ef ${address - previous - CACHE_LINE_BYTES} B`));
    }
    previous = address;
    const row = el('div', 'mem-line');
    const bytes = el('div', 'mem-bytes');
    for (const piece of pieces) bytes.append(pieceButton(piece, view));
    row.append(el('span', 'mem-address', hexAddress(address)), bytes);
    map.append(row);
  }
  if (lines.length > MAX_LINES) map.append(el('div', 'mem-gap', `${lines.length - MAX_LINES} more cache lines`));
  return map;
}

function partsTable(object, view) {
  const box = el('div', 'mem-detail');
  const touched = linesTouched(object);
  box.append(el('div', 'dbg-subtle', [
    `${object.size} B at ${hexAddress(object.address)}`,
    touched ? `on ${touched} cache line${touched === 1 ? '' : 's'}` : 'takes no memory',
    object.note,
  ].filter(Boolean).join(' \u00b7 ')));
  for (const part of object.parts) {
    const row = el('div', 'mem-part');
    row.append(
      el('span', `mem-swatch is-${part.kind}`),
      el('code', 'mem-part-at', `+${part.offset} \u00b7 ${part.size} B`),
      el('code', 'mem-part-name', partName(object, part)),
      el('code', 'mem-part-type', part.type),
      el('code', 'mem-part-value', part.text),
    );
    const target = targetOf(view.plan, part.target);
    if (target) {
      const go = el(target.key ? 'button' : 'span', 'mem-target', `\u2192 ${hexAddress(target.address)}`);
      if (target.key) {
        go.type = 'button';
        go.onclick = () => view.onSelect(target.key, true);
      }
      row.append(go);
    }
    box.append(row);
  }
  return box;
}

function objectList(segment, view) {
  const list = el('div', 'mem-objects');
  for (const object of segment.objects) {
    const open = object.key === view.selected;
    const row = el('button', `mem-row ${object.status === 'live' ? '' : 'is-dead'} ${open ? 'is-selected' : ''}`.trim());
    row.type = 'button';
    row.dataset.object = object.key;
    row.setAttribute('aria-expanded', String(open));
    row.onclick = () => view.onSelect(object.key);
    row.append(
      el('span', 'mem-address', hexAddress(object.address)),
      el('code', 'mem-row-name', object.name),
      meta(segment.kind === 'stack' ? object.owner : object.type),
      el('code', 'mem-row-value', object.status === 'freed' ? `${object.note || 'freed'}` : object.value),
      el('span', 'mem-row-size', `${object.size} B`),
    );
    list.append(row);
    if (open) list.append(partsTable(object, view));
  }
  return list;
}

function liveBytes(segment) {
  return segment.objects.filter(o => o.status === 'live').reduce((sum, o) => sum + o.size, 0);
}

function segmentSummary(segment) {
  if (segment.kind === 'stack') {
    const size = segment.frames.reduce((sum, f) => sum + f.size, 0);
    return `${segment.frames.length} frame${segment.frames.length === 1 ? '' : 's'} \u00b7 ${size} B, grows down`;
  }
  if (segment.kind === 'arena') return `${segment.used} of ${segment.capacity} B used \u00b7 peak ${segment.peak} B`;
  return `${liveBytes(segment)} B live`;
}

function segmentCard(segment, view) {
  const card = el('section', 'dbg-card mem-segment');
  card.setAttribute('aria-label', segment.title);
  const head = el('div', 'dbg-card-head');
  head.append(el('code', 'dbg-fn-name', segment.title), el('span', 'dbg-meta-right', segmentSummary(segment)));
  card.append(head);
  if (segment.kind === 'arena') {
    const marks = el('div', 'mem-marks');
    marks.append(meta(`base ${hexAddress(segment.address)}`), meta(`bump cursor ${hexAddress(segment.address + segment.used)}`));
    for (const mark of segment.checkpoints) {
      marks.append(pill(`watermark #${mark.cpId} at ${hexAddress(mark.address)} \u00b7 ${mark.status}`, mark.status === 'active' ? 'amber' : 'ghost'));
    }
    card.append(marks);
  }
  if (!segment.objects.length) {
    card.append(el('div', 'dbg-empty', segment.kind === 'heap' ? 'Nothing allocated' : 'Nothing here yet'));
    return card;
  }
  if (segment.objects.some(o => o.size)) card.append(lineMap(segment, view));
  card.append(objectList(segment, view));
  return card;
}

// `selected` is the key of the open object, and `onSelect(key, keep)` opens it,
// closing it again when it is already open unless `keep`.
export function renderMemoryMap({ plan, index, selected, onSelect }) {
  const view = { plan, selected, onSelect };
  const wrap = el('div', 'mem-view');
  wrap.append(legend());
  for (const segment of memoryAt(plan, index)) wrap.append(segmentCard(segment, view));
  wrap.append(el('p', 'mem-note',
    'A model of memory: sizes follow vesper doc and ChunkSeq packing. Addresses are illustrative, and the compiled program keeps many values in registers.'));
  return wrap;
}
