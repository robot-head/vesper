import { test } from 'node:test';
import assert from 'node:assert/strict';
import { execFile } from 'node:child_process';
import { access, readFile, readdir } from 'node:fs/promises';
import { posix, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { promisify } from 'node:util';
import { checkTourWasm } from './check-tour-wasm.mjs';
import { compareTour } from './compare-tour.mjs';
import { createInterpreter, evaluate } from '../tour-wasm.js';
import { createRunner, formatMode } from '../tour-client.js';
import { bindFormatting, formattedOffset } from '../editor-format.js';
import { extractDeclarations, sameResult, traceProgram } from '../vesper-trace.js';
import { parseVesper } from '../vesper-parse.js';
import { hasSimdConstructs, lowerSimdToTargets, simulateSimdKernel, classifyFunctionCapabilities } from '../compiler-explorer.js';
import { computeStructLayout } from '../layout-explorer.js';
import { arenaAddress, cacheLines, linesTouched, memoryAt, planMemory } from '../memory-map.js';
import { MACRO_PRESETS, SIMD_PRESET, evaluateProjectionRule } from '../explorers-extra.js';

const root = fileURLToPath(new URL('../', import.meta.url));
const dist = resolve(root, 'dist');
const wasm = resolve(dist, 'vesper-tour.wasm');
const referenceFile = 'docs/reference.html';
const glossaryFile = 'glossary.html';
const chapterPageCount = 12;
const chapterSectionCount = 68;
const chapterNumberWidth = 2;
// The call stack of a browser worker, in KiB, with room to spare below it.
const workerStackKib = 400;
const chapterFile = number => `docs/chapter-${String(number).padStart(chapterNumberWidth, '0')}.html`;
const topics = JSON.parse(await readFile(resolve(dist, 'search.json'), 'utf8'));
const topicByUrl = new Map(topics.map(topic => [topic.url, topic]));
const pages = new Map();
for (const file of await readdir(dist, { recursive: true })) {
  if (!file.endsWith('.html')) continue;
  const source = await readFile(resolve(dist, file), 'utf8');
  const ids = [...source.matchAll(/\bid="([^"]+)"/g)].map(m => m[1]);
  pages.set(file.replaceAll('\\', '/'), { source, ids: new Set(ids), idCount: ids.length });
}

function listings(file, source = pages.get(file).source) {
  const blocks = source.matchAll(/<pre ([^>]*data-file="[^"]+\.ves"[^>]*)><code>([\s\S]*?)<\/code><\/pre>/g);
  return [...blocks].map(([, attrs, code]) => ({
    name: attrs.match(/data-file="([^"]+)"/)[1],
    expected: attrs.match(/data-output="([^"]+)"/)?.[1],
    program: code.replaceAll('\r\n', '\n').replaceAll('&gt;', '>').replaceAll('&lt;', '<').replaceAll('&amp;', '&'),
  }));
}

test('all runnable listings give their documented answer with one compilation', async () => {
  let compilations = 0;
  const run = createInterpreter(async () => {
    compilations++;
    return WebAssembly.compile(await readFile(wasm));
  });
  let examples = 0;
  const failed = [];
  for (const file of pages.keys()) {
    // The full reference embeds exact copies, compared by section below.
    if (file === referenceFile) continue;
    for (const { name, expected, program } of listings(file)) {
      if (expected === undefined) continue;
      const actual = await run({ source: program, mode: 'run' });
      if (!actual.ok || actual.output !== expected) failed.push({ file, name, expected, actual: actual.output });
      examples++;
    }
  }
  assert.deepEqual(failed, []);
  assert(examples > 0);
  assert.equal(compilations, 1);
  assert.deepEqual(listings('index.html'), listings('playground.html'));
});

test('Chapter 1 exercises show the transfer, the unused request and the two counts', async () => {
  const chapter = listings(chapterFile(1));
  const run = createInterpreter(async () => WebAssembly.compile(await readFile(wasm)));
  function edit(name, before, after) {
    const { program } = chapter.find(item => item.name === name);
    const source = program.replace(before, after);
    assert.notEqual(source, program, name);
    return source;
  }

  const inspect = '    let shown = inspect(in ticket);';
  const redeem = '    let used = redeem(sink ticket);';
  const ticket = edit('inspect-pass.ves', inspect + '\n' + redeem, redeem + '\n' + inspect);
  const checked = await run({ source: ticket, mode: 'check' });
  const moved = checked.diagnostics.find(d => d.code === 'E0303');
  assert(moved, checked.output);
  assert.equal(moved.start, ticket.lastIndexOf('ticket'));
  assert.equal(ticket.slice(moved.start, moved.end), 'ticket');
  const transfer = ticket.indexOf('ticket', ticket.indexOf(redeem));
  assert(moved.related.some(d => d.start === transfer && ticket.slice(d.start, d.end) === 'ticket'));

  const unused = edit('close-request.ves', 'finish(sink pending)', '0');
  const linear = await run({ source: unused, mode: 'check' });
  const unconsumed = linear.diagnostics.find(d => d.code === 'E0302');
  assert(unconsumed, linear.output);
  assert(unconsumed.related.some(d => unused.slice(d.start, d.end) === 'pending'));
  const accepted = [
    [unused.replace('linear struct Request', 'affine struct Request'), '0'],
    [edit('cap-booking.ves', 'let available = 3;', 'let available = 6;'), '5'],
    [edit('batch-counts.ves', 'let valid = true;', 'let valid = false;'), '9'],
  ];
  for (const [source, expected] of accepted) {
    const result = await run({ source, mode: 'run' });
    assert(result.ok, result.output);
    assert.equal(result.output, expected);
  }
});

test('the compiler guide exercises distinguish the two sides of each boundary', async () => {
  const chapter = listings(chapterFile(10));
  const run = createInterpreter(async () => WebAssembly.compile(await readFile(wasm)));
  const edits = [
    ['preserve-overflow.ves', 'product(255u8)', 'product(254u8)', '0'],
    ['preserve-overflow.ves', '(value + 1) * 0', '0', '0'],
    ['compare-builds.ves', 'independent_second = 43', 'independent_second = 42', '2'],
    ['build-budget.ves', 'fits(48, 16, 64)', 'fits(48, 17, 64)', '0'],
    ['build-budget.ves', 'fits(48, 16, 64)', 'fits(65, 16, 64)', '0'],
    ['check-view.ves', 'let offset = 2', 'let offset = 3', '-1'],
    ['check-view.ves', 'let offset = 2', 'let offset = -1', '-1'],
    ['count-operators.ves', 'distinct(10, 10, 30)', 'distinct(10, 20, 30)', '3'],
    ['count-operators.ves', 'distinct(10, 10, 30)', 'distinct(10, 10, 10)', '1'],
  ];
  for (const [name, original, replacement, expected] of edits) {
    const { program } = chapter.find(item => item.name === name);
    const source = program.replace(original, replacement);
    assert.notEqual(source, program, name);
    const result = await run({ source, mode: 'run' });
    assert.equal(result.output, expected, name + ' ' + replacement);
    assert.equal(traceProgram(source).output, expected, name + ' trace ' + replacement);
  }
});

test('all published Vesper examples already match the editor formatter', async () => {
  const interpret = createInterpreter(async () => WebAssembly.compile(await readFile(wasm)));
  for (const file of pages.keys()) {
    // The reference copies are compared to the chapter examples below.
    if (file === referenceFile) continue;
    for (const { name, program } of listings(file)) {
      const formatted = await interpret({ source: program, mode: formatMode });
      assert(formatted.ok, file + ' ' + name + ' ' + formatted.output);
      assert.equal(program, formatted.output, file + ' ' + name);
    }
  }
});

test('formatting keeps the caret after a typed token and a selection around its original text', () => {
  const source = '// 🌊\nfn main()->i64{42}';
  const formatted = '// 🌊\nfn main() -> i64 {\n    42\n}\n';
  const start = source.indexOf('42');
  const end = source.indexOf('}');
  assert.equal(formattedOffset(source, formatted, end), formatted.indexOf('42') + '42'.length);
  assert.equal(formatted.slice(formattedOffset(source, formatted, start, true),
    formattedOffset(source, formatted, end)), '42');
  assert.equal(formattedOffset(source, formatted, source.length), formatted.trimEnd().length);
});

test('typing coalesces requests and stale formatting never replaces newer code', async t => {
  t.mock.timers.enable({ apis: ['setTimeout'] });
  const editor = { addEventListener() {}, focus() {} };
  const automatic = {};
  const format = {};
  const status = {};
  const jobs = [];
  const request = (source, mode, stale) => new Promise(resolve => jobs.push({ source, mode, stale, resolve }));
  const cancel = bindFormatting({ editor, automatic, format, status, request, changed() {}, file: 'demo.ves' });
  const type = (value, inputType = 'insertText') => {
    editor.value = value;
    editor.oninput({ inputType });
  };
  assert(automatic.checked);
  type('fn main(');
  type('fn main(){}');
  t.mock.timers.runAll();
  assert.equal(jobs.length, 1);
  assert.equal(jobs[0].source, editor.value);
  assert.equal(jobs[0].mode, formatMode);
  type('fn main(){42}');
  assert(jobs[0].stale());
  jobs[0].resolve({ ok: true, output: 'fn main() {}\n' });
  await Promise.resolve();
  assert.equal(editor.value, 'fn main(){42}');
  automatic.checked = false;
  automatic.onchange();
  type('fn main(');
  t.mock.timers.runAll();
  assert.equal(jobs.length, 1);
  const manual = format.onclick();
  jobs[1].resolve({ ok: false, output: 'Syntax { offset: 8 }' });
  await manual;
  assert.match(status.textContent, /syntax/i);
  assert.equal(editor.value, 'fn main(');
  automatic.checked = true;
  automatic.onchange();
  cancel();
  const prefix = 'fn main() {\n    ';
  type(prefix + '\n}', 'insertLineBreak');
  editor.selectionStart = editor.selectionEnd = prefix.length;
  t.mock.timers.runAll();
  editor.oncompositionstart();
  type('fn');
  t.mock.timers.runAll();
  editor.oncompositionend();
  type('fn main(', 'historyUndo');
  t.mock.timers.runAll();
  assert.equal(jobs.length, 2);
});

test('examples queue on one lazy connection and ignore stale replies', async () => {
  const requests = [];
  const connections = [];
  class SharedWorker {
    constructor(url) {
      connections.push(url.pathname);
      this.port = {
        postMessage: request => {
          requests.push(request);
          queueMicrotask(() => {
            const { id, source } = request;
            this.port.onmessage({ data: { id: id - 1, output: 'stale' } });
            this.port.onmessage({ data: { id, output: source } });
          });
        },
      };
    }
  }
  const run = createRunner({ SharedWorker });
  assert.equal(connections.length, 0);
  const answers = await Promise.all([run('first'), run('second')]);
  assert.equal(connections.length, 1);
  assert.match(connections[0], /\/tour-worker\.js$/);
  assert.deepEqual(answers.map(r => r.output), ['first', 'second']);
  assert.deepEqual(requests.map(r => r.mode), ['run', 'run']);
  assert.notEqual(requests[0].id, requests[1].id);
});

test('format and run share a lazy queue that skips obsolete edits before dispatch', async () => {
  const interpret = createInterpreter(async () => WebAssembly.compile(await readFile(wasm)));
  const requests = [];
  let connections = 0;
  let edited = false;
  class SharedWorker {
    constructor() {
      connections++;
      this.port = {
        postMessage: async ({ id, source, mode }) => {
          requests.push({ source, mode });
          const reply = await interpret({ source, mode });
          edited = true;
          this.port.onmessage({ data: { id, ...reply } });
        },
      };
    }
  }
  const run = createRunner({ SharedWorker });
  const original = 'fn main()->i64{7}';
  const updated = 'fn main()->i64{42}';
  assert.equal(await run(original, formatMode, () => true), undefined);
  assert.equal(connections, 0);

  const [first, skipped, formatted] = await Promise.all([
    run(original),
    run(original, formatMode, () => edited),
    run(updated, formatMode, () => false),
  ]);
  assert.equal(first.output, '7');
  assert.equal(skipped, undefined);
  assert.equal(formatted.ok, true, formatted.output);
  assert.equal(formatted.output, 'fn main() -> i64 {\n    42\n}\n');
  const final = await run(formatted.output);
  assert.equal(final.output, '42');
  assert.equal(connections, 1);
  assert.deepEqual(requests, [
    { source: original, mode: 'run' },
    { source: updated, mode: 'format' },
    { source: formatted.output, mode: 'run' },
  ]);
});

test('a timed-out worker is replaced and queued examples reuse the replacement', async () => {
  let started = 0;
  let stopped = 0;
  class Worker {
    constructor() { started++; }
    terminate() { stopped++; }
    postMessage({ id, source }) {
      if (source !== 'timeout') this.onmessage({ data: { id, ok: true, output: source } });
    }
  }
  const shortTimeoutMs = 10;
  const run = createRunner({ Worker }, shortTimeoutMs);
  const [failed, second, third] = await Promise.all([run('timeout'), run('second'), run('third')]);
  assert.match(failed.output, /timed out/);
  assert.deepEqual([second.output, third.output], ['second', 'third']);
  assert.equal(started, 2);
  assert.equal(stopped, 1);
});

test('the quickstart and testing guide have working unit tests', async () => {
  const compiler = await WebAssembly.compile(await readFile(wasm));
  const runTests = source => evaluate(new WebAssembly.Instance(compiler).exports, { source, mode: 'test' });
  const seats = runTests(listings('quickstart.html').map(block => block.program).join('\n'));
  assert(seats.ok, seats.output);
  const [first, cases] = listings('testing.html');
  const capacity = first.program.slice(0, first.program.lastIndexOf('}')) + cases.program + '\n}';
  const passing = runTests(capacity);
  assert(passing.ok, passing.output);
  const failing = runTests(capacity.replace('<=', '<'));
  assert.match(failing.output, /FAIL test_fits::exact/);
});

test('downloadable examples match the repository', async () => {
  const interpret = createInterpreter(async () => WebAssembly.compile(await readFile(wasm)));
  for (const name of ['transaction.ves', 'projections.ves', 'checked_math.ves']) {
    const original = await readFile(resolve(root, '../examples', name));
    assert.deepEqual(await readFile(resolve(dist, 'examples', name)), original);
    const source = original.toString('utf8').replaceAll('\r\n', '\n');
    const formatted = await interpret({ source, mode: formatMode });
    assert(formatted.ok, name + ' ' + formatted.output);
    assert.equal(source, formatted.output, name);
  }
});

test('all links, assets and section targets resolve', async () => {
  function validate(file, url) {
    if (/^(https?:|data:|mailto:)/.test(url)) return;
    const [path, id] = url.split('#');
    const target = path ? posix.join(posix.dirname(file), path) : file;
    if (id) assert(pages.get(target)?.ids.has(id), `Missing ${url} in ${file}`);
    return access(resolve(dist, target));
  }
  for (const [file, { source, ids, idCount }] of pages) {
    assert.equal(ids.size, idCount, `Duplicate ID in ${file}`);
    for (const [, url] of source.matchAll(/(?:href|src)="([^"]+)"/g)) await validate(file, url);
    for (const [, target] of source.matchAll(/aria-controls="([^"]+)"/g)) assert(ids.has(target));
  }
  for (const { url, sourceUrl } of topics) {
    await validate('index.html', url);
    if (sourceUrl) await validate('index.html', sourceUrl);
  }
  const sitemap = await readFile(resolve(dist, 'sitemap.xml'), 'utf8');
  for (const [file, { source }] of pages) {
    if (source.includes('http-equiv="refresh"')) continue;
    const url = 'https://vesper-lang.org/' + file.replace(/index\.html$/, '');
    assert(source.includes(`rel="canonical" href="${url}"`));
    assert(sitemap.includes(`<loc>${url}</loc>`));
    assert(topics.some(topic => topic.url.split('#')[0] === file), file);
  }
  assert.equal((await readFile(resolve(dist, 'CNAME'), 'utf8')).trim(), 'vesper-lang.org');
});

test('the HTML and PDF specifications are available', async () => {
  const manuscript = await readFile(resolve(root, '../docs/manuscript/content.typ'), 'utf8');
  const reference = pages.get(referenceFile);
  const listings = manuscript.match(/^[ \t]*```[^\r\n]*\r?$/gm).length / 2;
  assert.equal(manuscriptOnly(reference.source).match(/<pre\b/g).length, listings);
  assert.equal(reference.source.match(/class="infer-rule"/g).length, manuscript.match(/^#_infer\(/gm).length);
  assert(reference.source.includes('<table>') && reference.source.includes('<math>'));
  let guideSections = 0;
  for (const [, heading, id] of manuscript.matchAll(/^=== (.+)\r?\n<([\w:-]+)>/gm)) {
    assert(reference.ids.has(id), id);
    const chapter = heading.split('.')[0];
    const dedicated = Number(chapter) <= chapterPageCount;
    const file = dedicated ? chapterFile(chapter) : referenceFile;
    const results = topics.filter(t => t.url.endsWith('#' + id));
    assert.deepEqual(results.map(t => t.url), [file + '#' + id], id);
    if (dedicated) guideSections++;
  }
  assert.equal(guideSections, chapterSectionCount);
  const example = topicByUrl.get('docs/chapter-06.html#ch-fission-5');
  const sourceIdentifier = 'RdmaWindowTicket';
  assert(example?.source?.includes(sourceIdentifier), 'Search must include identifiers from the specification');
  assert(!example.text.includes(sourceIdentifier), 'Keep the guide and the specification separate in search');
  const pdf = await readFile(resolve(dist, 'vesper-specification.pdf'));
  assert(pdf.subarray(0, 5).equals(Buffer.from('%PDF-')));
});

const practicePanel = /<details class="practice"><summary>Try the example<\/summary>(.*?)<\/details>/gs;
const manuscriptOnly = html => html.replace(practicePanel, '');

test('each numbered subsection has the same editable example in its guide and the reference', () => {
  const reference = pages.get(referenceFile).source;
  const exercises = new Map();
  for (const [, id, body] of reference.matchAll(/<h4 id="([^"]+)">.*?<\/h4>(.*?)(?=<h[234] |$)/gs)) {
    const panels = [...body.matchAll(practicePanel)];
    if (panels.length) {
      assert.equal(panels.length, 1, id);
      exercises.set(id, panels[0][1]);
    }
  }
  const names = new Set();
  for (let n = 1; n <= chapterPageCount; n++) {
    const file = chapterFile(n);
    for (const [, id, body] of pages.get(file).source.matchAll(/<h2 id="([^"]+)">.*?<\/h2>(.*?)<details class="source-note"/gs)) {
      const example = exercises.get(id);
      assert(example && body.includes(example), file + '#' + id);
      const programs = listings(file, body);
      assert.equal(programs.length, 1, id);
      const [{ name, expected }] = programs;
      assert(expected && example.includes(' data-editable '), id);
      assert(!names.has(name), name);
      names.add(name);
    }
  }
  assert.equal(names.size, chapterSectionCount);
  assert.equal(exercises.size, chapterSectionCount);
});

// Compare the rendered markup exactly, except for the guide's added links and
// heading levels. Keep the original links, listings, MathML and SVG intact.
function originalMarkup(html) {
  const headingLevels = { h4: 'h5', h5: 'h6' };
  return html.replace(/<a class="term" href="[^"]+">(.*?)<\/a>/gs, '$1')
    .replace(/<figure class="infer-rule" id="rule-[\w-]+">/g, '<figure class="infer-rule">')
    .replace(/<a href="(?:chapter-\d+|reference)\.html#/g, '<a href="#')
    .replace(/(<\/?)(h[45])\b/g, (_, tag, level) => tag + headingLevels[level]);
}

function searchText(html) {
  return html.replace(/<[^>]*>/g, '').replace(/\s+/g, ' ').trim()
    .replaceAll('&amp;', '&').replaceAll('&lt;', '<').replaceAll('&gt;', '>').replaceAll('&quot;', '"').replaceAll('&#124;', '|');
}

// A failed equality assertion on a chapter can otherwise print thousands of lines.
function compareContent(actual, expected, location) {
  assert(actual, `Missing content at ${location}`);
  if (actual === expected) return;
  let offset = 0;
  while (actual[offset] === expected[offset]) offset++;
  const excerptLength = 60;
  const excerpt = text => JSON.stringify(text.slice(offset, offset + excerptLength));
  assert.fail(`${location} differs at offset ${offset}. Expected ${excerpt(expected)}, got ${excerpt(actual)}`);
}

test('the web edition describes language features directly and preserves code in editorial changes', async () => {
  const wording = JSON.parse(await readFile(resolve(root, 'reference-wording.json'), 'utf8'));
  const markup = text => text.match(/<code>.*?<\/code>|<[^>]*>/gs) || [];
  for (const [before, after] of Object.entries(wording)) {
    assert.deepEqual(markup(after), markup(before), before);
    assert(!before.includes('<math') && !before.includes('<pre'), before);
    if (before.startsWith('// ')) assert(after.startsWith('// ') && !/[\r\n]/.test(after), before);
  }
  const status = /\b(?:proposed|proposes|proposals?|unimplemented|future work|not yet implemented|design draft)\b/i;
  const draftOnlyStatus = /\b(?:unimplemented|future work|not yet implemented|design draft)\b/i;
  for (const [file, { source }] of pages) {
    if (source.includes('<article class="api-article">')) {
      const rawMatch = draftOnlyStatus.exec(source.replace(/<[^>]*>/g, ' '));
      assert(!rawMatch, 'Unexpected status language in ' + file + ' near ' + rawMatch?.[0]);
      const apiProse = source
        .replace(/<pre\b[^>]*>[\s\S]*?<\/pre>/g, ' ')
        .replace(/<code\b[^>]*>[\s\S]*?<\/code>/g, ' ')
        .replace(/<[^>]*>/g, ' ');
      const match = status.exec(apiProse);
      assert(!match, 'Unexpected status language in ' + file + ' near ' + match?.[0]);
      continue;
    }
    const prose = source.replace(/<[^>]*>/g, ' ');
    const match = status.exec(prose);
    assert(!match, 'Unexpected status language in ' + file + ' near ' + match?.[0]);
  }
  for (const topic of topics) {
    const match = status.exec([topic.section, topic.title, topic.text, topic.source].join(' '));
    assert(!match, 'Unexpected status language in search entry ' + topic.url);
  }
});

test('Chapter 1 evidence identifies each module and keeps Lean names copyable', () => {
  const reference = manuscriptOnly(pages.get(referenceFile).source);
  // The linear exhaustion row cites two modules in a single cell.
  assert.match(reference, /vesper_total_linear_exhaustion<\/code>\s*<br>\s*<strong>MetatheoryUnified<\/strong>/);
  const table = reference.match(/Scope of the result<\/strong>(.*?)<\/table>/s)?.[1];
  assert(table, 'Missing Chapter 1 evidence in Appendix A.1');
  const cells = Array.from(table.matchAll(/<tr><td>(.*?)<\/td>/gs), match => match[1]);
  for (const cell of cells) {
    assert.match(cell, /^<strong>[^<]+<\/strong>/);
    assert.match(cell, /<br><code>[^<]+<\/code>/);
    assert.doesNotMatch(cell, /\u200b/u, 'Unexpected PDF word break in a Lean name');
  }
  const hasName = (cell, name) => cell.includes('<code>' + name + '</code>');
  assert(cells.some(cell => cell.includes('<strong>ArenaCorrespondence</strong>') &&
    hasName(cell, 'bound_proposal')));
  assert(cells.some(cell => cell.includes('<strong>QueueCorrespondence</strong>') &&
    hasName(cell, 'Vesper.ScheduledHandlers') && hasName(cell, 'issued_cps')));
});

test('each chapter and section pairs an indexed guide with its complete specification', () => {
  const reference = manuscriptOnly(pages.get(referenceFile).source);
  const guide = pages.get('specification.html').source.match(/<article>([\s\S]*?)<\/article>/)[1];
  const chapters = reference.matchAll(/<h3 id="[^"]+">.*?(?=<h[23]\b)/gs);
  for (let number = 1; number <= chapterPageCount; number++) {
    const file = chapterFile(number);
    const chapter = chapters.next().value?.[0];
    assert(chapter && pages.has(file), `Missing chapter ${number}`);
    const { source, ids } = pages.get(file);
    assert(source.includes(`href="../${file}" aria-current="page"`), file);
    assert(guide.includes(`href="${file}"`), file);
    const article = source.match(/<article class="spec">(.*?)<\/article>/s)?.[1];
    assert(article, file);
    const lessons = article.split(/(?=<h2 id=")/);
    const sections = [...chapter.matchAll(/<h[34] id="([^"]+)">(.*?)<\/h[34]>(.*?)(?=<h4 id="|$)/gs)];
    assert.equal(lessons.length, sections.length, `Section count in ${file}`);
    for (const [index, [, id, title, body]] of sections.entries()) {
      const url = index ? `${file}#${id}` : file;
      const lesson = lessons[index];
      const note = lesson.match(/<details class="source-note" id="([^"]+)"><summary>[^<]+<\/summary><div class="source-text">(.*)<\/div><\/details>\s*$/s);
      assert(note, `Missing expandable specification at ${url}`);
      assert.equal(note[1], 'spec-' + id, url);
      compareContent(originalMarkup(note[2]), `<h3>${title}</h3>${body}`, url);

      const explanation = lesson.slice(0, note.index);
      const heading = explanation.match(/<h[12](?: id="([^"]+)")?>([^<]+)<\/h[12]>/);
      assert(heading && ids.has(id), `Missing guide heading at ${url}`);
      if (index) assert.equal(heading[1], id, url);
      assert(heading[2].startsWith(title.split(' ')[0] + ' '), `Wrong section number at ${url}`);
      assert.notEqual(heading[2], searchText(title), `Use a reader-facing heading at ${url}`);
      const prose = explanation.slice(heading.index + heading[0].length);
      const paragraphs = [...prose.matchAll(/<(p|li)\b[^>]*>(.*?)<\/\1>/gs)].filter(([, , text]) => searchText(text));
      assert(paragraphs.length, `Missing explanation at ${url}`);
      if (index) assert(paragraphs.length > 1 && prose.includes('<a '), `Missing supporting text or links at ${url}`);

      const topic = topicByUrl.get(url);
      assert.equal(topic?.title, (index ? '' : 'Chapter ') + heading[2], url);
      compareContent(topic.text, searchText(index ? prose : explanation), `Guide index for ${url}`);
      assert.equal(topic.sourceUrl, file + '#' + note[1], url);
      compareContent(topic.source, searchText(note[2]), `Specification index for ${url}`);
    }
  }
  const fission = pages.get(chapterFile(6)).source;
  assert(fission.includes('href="chapter-08.html#ch-7-5"'));
  assert(fission.includes('href="reference.html#ch-34-2"'));
});

test('every named rule links its explanation and formula in both directions', () => {
  const guide = 'rules.html';
  const { source } = pages.get(guide);
  const ruleNames = new Set();
  for (let number = 1; number <= chapterPageCount; number++) {
    const file = chapterFile(number);
    const formulas = pages.get(file).source.matchAll(/<figure class="infer-rule" id="([^"]+)"><figcaption><a class="term" href="([^"]+)">(\[[\w-]+\])<\/a><\/figcaption>/g);
    for (const [, id, back, name] of formulas) {
      assert(!ruleNames.has(name), name);
      ruleNames.add(name);
      const formula = file + '#' + id;
      const explanation = guide + '#' + id;
      assert.equal(back, '../' + explanation);
      assert.equal(topicByUrl.get(formula)?.title, name);
      const topic = topicByUrl.get(explanation);
      assert.equal(topic?.title, name);
      assert(topic.text.replace(name, '').trim(), 'Missing explanation of ' + name);
      assert(source.includes('<li id="' + id + '"><a class="term" href="' + formula + '"><code>' + name + '</code></a>'), formula);
    }
  }
  assert.equal(ruleNames.size, source.match(/<li id="rule-/g).length);
});

test('glossary definitions are searchable and linked from prose without nesting links', async () => {
  const glossary = pages.get(glossaryFile)?.source;
  assert(glossary, 'Missing glossary');
  const codeLinks = JSON.parse(await readFile(resolve(dist, 'definitions.json'), 'utf8'));
  const terms = new Map();
  const definitions = glossary.matchAll(/<dt id="([^"]+)"([^>]*)>([^<]+)<\/dt>\s*<dd>(.*?)<\/dd>/gs);
  for (const [, id, attributes, title, definition] of definitions) {
    const url = glossaryFile + '#' + id;
    const topic = topicByUrl.get(url);
    assert.equal(topic?.title, title, url);
    compareContent(topic.text, searchText(definition), url);
    for (const [, names] of attributes.matchAll(/data-(?:also|code)="([^"]+)"/g)) {
      for (const name of names.split('|')) {
        assert(topic.aliases?.includes(searchText(name)), `Missing search alias ${name} at ${url}`);
      }
    }
    for (const name of attributes.match(/data-code="([^"]+)"/)?.[1].split('|') || []) {
      assert.equal(codeLinks[searchText(name)], id, name);
    }
    terms.set(id, new Set(topic.aliases.map(alias => alias.toLowerCase())));
  }
  assert(terms.size > 0, 'Missing glossary definitions');
  assert.equal(terms.size, glossary.match(/<dt\b/g).length, 'Every glossary entry needs a definition');
  const missing = new Set();
  for (const [file, { source }] of pages) {
    if (file === referenceFile) continue;
    const prose = source.replace(/<pre\b[^>]*>.*?<\/pre>/gs, '');
    for (const [, id, label] of prose.matchAll(/<a class="term" href="(?:\.\.\/)?glossary\.html#([^"]+)">(.*?)<\/a>/gs)) {
      const term = searchText(label);
      assert(terms.get(id)?.has(term.toLowerCase()), `Wrong definition #${id} for ${term} in ${file}`);
    }
    let link;
    for (const [tag, code] of prose.matchAll(/<\/?a\b[^>]*>|<code\b[^>]*>(.*?)<\/code>/gs)) {
      if (tag === '</a>') {
        assert(link, `Unexpected closing link in ${file}`);
        link = undefined;
      } else if (code !== undefined) {
        if (!link && !/^-?\d+$/.test(code)) missing.add(`${file} — ${code}`);
      } else {
        assert(!link, `Nested links in ${file}: ${link} and ${tag}`);
        link = tag.match(/href="([^"]+)"/)?.[1];
        assert(link, `Missing link target in ${file}`);
      }
    }
    assert(!link, `Unclosed link in ${file}: ${link}`);
  }
  const exampleLimit = 10;
  assert(!missing.size, `${missing.size} unlinked identifiers\n${[...missing].slice(0, exampleLimit).join('\n')}`);
});

test('standard library API reference covers prelude and all @vesper-std packages', async () => {
  const minIndexedItems = 500;
  const portal = pages.get('std.html')?.source;
  assert(portal, 'Missing std.html portal');
  assert(portal.includes('data-api-global-search'), 'Missing global Std API search widget');
  assert(pages.has('std/prelude.html'), 'Missing std/prelude.html');

  const stdPackagesDir = resolve(root, '..', 'packages', 'vesper-std');
  const entries = await readdir(stdPackagesDir, { withFileTypes: true });
  const expectedCrates = [];
  for (const entry of entries) {
    if (!entry.isDirectory() || entry.name.startsWith('.') || entry.name === 'tests') continue;
    try {
      await access(resolve(stdPackagesDir, entry.name, 'Loom.toml'));
      expectedCrates.push(entry.name);
    } catch {
      // Directory without a Loom manifest is not a publishable package.
    }
  }
  assert(expectedCrates.length > 0, 'Expected @vesper-std packages');

  for (const slug of ['prelude', ...expectedCrates]) {
    const pageFile = `std/${slug}.html`;
    const page = pages.get(pageFile);
    assert(page, `Missing generated API page ${pageFile}`);
    assert(portal.includes(`href="${pageFile}"`), `std.html does not link to ${pageFile}`);
    assert(page.source.includes('<article class="api-article">'), `Missing api-article wrapper in ${pageFile}`);
    assert(page.source.includes('data-api-page-filter'), `Missing in-package filter widget in ${pageFile}`);
    assert(page.ids.has('overview'), `Missing #overview metadata card in ${pageFile}`);
    assert(/#L\d+"/.test(page.source), `Missing line-numbered [src] links in ${pageFile}`);
  }

  const apiIndex = JSON.parse(await readFile(resolve(dist, 'std/api-index.json'), 'utf8'));
  assert(apiIndex.length >= minIndexedItems, `Expected at least ${minIndexedItems} indexed stdlib items, got ${apiIndex.length}`);
  const kinds = new Set(apiIndex.map(rec => rec.kind));
  for (const requiredKind of ['struct', 'enum', 'trait', 'effect', 'sugar', 'fn', 'method', 'const']) {
    assert(kinds.has(requiredKind), `Missing item kind ${requiredKind} in std/api-index.json`);
  }
  for (const rec of apiIndex) {
    const [targetFile, fragment] = rec.url.split('#');
    const targetPage = pages.get(`std/${targetFile}`);
    assert(targetPage, `API index record ${rec.name} points to missing page std/${targetFile}`);
    assert(fragment && targetPage.ids.has(fragment), `API index record ${rec.name} points to missing anchor #${fragment} in std/${targetFile}`);
    assert(rec.sig, `Missing signature on API index record ${rec.name}`);
  }
  const indexedNames = new Set(apiIndex.map(rec => rec.name.split('::').pop()));
  for (const symbol of ['Eq', ' clamp', 'CacheBTree', 'FlatTable', 'Mutex', 'defer'].map(s => s.trim())) {
    assert(indexedNames.has(symbol), `Expected ${symbol} in std/api-index.json`);
  }
});

test('vesper doc library reference covers all ecosystem, systems, and compiler libraries', async () => {
  const minLibraryCrates = 350;
  const minLibraryItems = 30000;
  const expectedDomainCount = 9;
  const portal = pages.get('pkgs.html')?.source;
  assert(portal, 'Missing pkgs.html library portal');
  assert(portal.includes('data-api-global-search'), 'Missing global library search widget on pkgs.html');
  assert(portal.includes('data-crate-grid-filter'), 'Missing domain crate grid filter on pkgs.html');
  const domainSections = [...portal.matchAll(/data-domain-section="([^"]+)"/g)].map(m => m[1]);
  assert.equal(domainSections.length, expectedDomainCount, 'Expected all 9 architectural library domains on pkgs.html');

  const pkgHtmlPages = [...pages.keys()].filter(file => file.startsWith('pkgs/') && file.endsWith('.html'));
  assert(pkgHtmlPages.length >= minLibraryCrates, `Expected at least ${minLibraryCrates} library pages, got ${pkgHtmlPages.length}`);

  for (const representative of [
    'pkgs/warp.html',
    'pkgs/warp-wheel.html',
    'pkgs/warp-shard.html',
    'pkgs/tcp.html',
    'pkgs/prism.html',
    'pkgs/prism-region.html',
    'pkgs/prism-h3.html',
    'pkgs/prism-websocket.html',
    'pkgs/quarry-txn.html',
    'pkgs/aether-kvm.html',
    'pkgs/alloc-dma.html',
    'pkgs/alloc-vm.html',
    'pkgs/chorus.html',
    'pkgs/chrono.html',
    'pkgs/flux.html',
    'pkgs/nexus.html',
    'pkgs/aura.html',
    'pkgs/tensor.html',
    'pkgs/crypto.html',
    'pkgs/vault-cpu.html',
    'pkgs/grammar.html',
    'pkgs/grammar-secret.html',
    'pkgs/anvil.html',
    'pkgs/tempest.html',
    'pkgs/doc.html',
    'pkgs/egraph.html',
    'pkgs/compiler.html',
    'pkgs/lanes.html',
    'pkgs/tool-confine.html',
    'pkgs/tool-gvisor.html',
    'pkgs/tool-fetch.html',
    'pkgs/tool-registry.html',
    'pkgs/loom-local.html',
    'pkgs/loom-sources.html',
    'pkgs/loom-verify.html',
  ]) {
    const page = pages.get(representative);
    assert(page, `Missing representative library API page ${representative}`);
    assert(portal.includes(`href="${representative}"`), `pkgs.html does not link to ${representative}`);
    assert(page.source.includes('<article class="api-article">'), `Missing api-article in ${representative}`);
    assert(page.ids.has('overview'), `Missing #overview metadata card in ${representative}`);
    assert(/#L\d+"/.test(page.source), `Missing line-numbered [src] links in ${representative}`);
  }

  const anyTypestate = pkgHtmlPages.some(file => pages.get(file).source.includes('class="api-typestate"'));
  assert(anyTypestate, 'Expected linear typestate transition summaries across Vesper libraries');

  const payload = JSON.parse(await readFile(resolve(dist, 'pkgs/api-index.json'), 'utf8'));
  assert(Array.isArray(payload.pkgs) && payload.pkgs.length === pkgHtmlPages.length, 'pkgs/api-index.json crate table mismatch');
  assert(Array.isArray(payload.items) && payload.items.length >= minLibraryItems, `Expected at least ${minLibraryItems} indexed library declarations, got ${payload.items?.length}`);
  for (const [pkgIdx, kindIdx, name, , , sig, , anchor] of payload.items) {
    const [slug] = payload.pkgs[pkgIdx];
    const targetPage = pages.get(`pkgs/${slug}.html`);
    assert(targetPage, `Library API record ${name} points to missing page pkgs/${slug}.html`);
    assert(anchor && targetPage.ids.has(anchor), `Library API record ${name} points to missing anchor #${anchor} in pkgs/${slug}.html`);
    assert(payload.kinds[kindIdx] && sig, `Missing kind or signature on library API record ${name}`);
  }
});

test('browser compiler diagnostics and formatting', () => checkTourWasm(dist));

test('Lean extraction fits on a browser worker’s stack', async () => {
  // Liftoff frames are what a first request runs on, before V8 optimizes.
  const probe = resolve(root, 'tests/lean-stack.mjs');
  const { stdout } = await promisify(execFile)(process.execPath, [`--stack-size=${workerStackKib}`, '--liftoff-only', probe, wasm]);
  assert.equal(stdout, 'ok\n');
});

test('prose holds no raw TeX math', () => {
  const rawMath = /\$[^$\s<]([^$<]{0,80}[^$\s<])?\$/;
  for (const [file, { source }] of pages) {
    // The API pages quote sugar patterns such as `$x:expr`.
    if (file === referenceFile || source.includes('<article class="api-article">')) continue;
    const prose = source.replace(/<(pre|code|math|script|style)\b[\s\S]*?<\/\1>/g, ' ').replace(/<[^>]*>/g, ' ');
    assert.equal(rawMath.exec(prose)?.[0], undefined, file);
  }
});
test('browser compiler agrees with the tour regression corpus', () => compareTour(wasm));

// The first two objects that share a byte at any step, or a part outside its
// object. Drawing every step also proves that each step has a memory view.
function firstOverlap(trace, source) {
  const plan = planMemory(trace, source);
  for (let index = 0; index < trace.steps.length; index++) {
    for (const segment of memoryAt(plan, index)) {
      let end = 0;
      let previous = '';
      for (const object of segment.objects.filter(o => o.size).sort((a, b) => a.address - b.address)) {
        const at = `step ${index} ${segment.id} ${previous} ${object.owner} ${object.name}`;
        if (object.address < end) return `overlap: ${at}`;
        if (object.parts.some(part => part.offset + part.size > object.size)) return `part outside: ${at}`;
        end = object.address + object.size;
        previous = object.name;
      }
    }
  }
  return null;
}

test('the memory viewer places every value byte by byte and never moves it', () => {
  const source = `struct Point { x: i64, y: i64 }
enum Shape { Dot, Line(u64, u64) }
fn bump(inout p: Point) { p.x += 1; }
fn main() -> u64 {
    let mut p = Point { x: 1, y: 2 };
    bump(inout p);
    let mut s = ChunkSeq::new();
    s.push(1_u8);
    s.push(2_u8);
    let d = Shape::Dot;
    region r(256) {
        let h = r.box(9_i64);
        r.get(h) as u64
    }
}
`;
  const trace = traceProgram(source);
  assert.equal(trace.output, '9', trace.error);
  const plan = planMemory(trace, source);
  const steps = trace.steps.map((_, index) => memoryAt(plan, index));
  const all = steps.flatMap(segments => segments.flatMap(segment => segment.objects));

  const places = new Map();
  for (const object of all) {
    const at = places.get(object.key) ?? object.address;
    assert.equal(object.address, at, `${object.key} moved`);
    places.set(object.key, at);
  }

  const inCallee = steps.find(segments => segments[0].frames.length === 2)[0];
  const [caller, borrowed] = inCallee.objects;
  assert.deepEqual(borrowed.parts.map(part => [part.kind, part.size]), [['pointer', 8]]);
  assert.deepEqual(caller.parts.map(part => part.borrow), ['write', 'write']);
  assert(inCallee.frames[1].address < inCallee.frames[0].address, 'the stack grows down');

  const sequence = all.filter(o => o.type === 'ChunkSeq' && o.owner === 'heap').at(-1);
  assert.deepEqual(sequence.parts.map(part => [part.offset, part.size, part.kind]), [[0, 1, 'value'], [1, 1, 'value'], [2, 2, 'spare']]);

  const dot = all.find(o => o.name === 'd');
  assert.deepEqual(dot.parts.map(part => [part.kind, part.size]), [['tag', 8], ['unused', 16]]);

  assert(all.some(o => o.address === arenaAddress(1) && o.value === '9'));
  assert(all.some(o => o.parts.some(part => part.changed)));
  assert.equal(linesTouched({ address: 60, size: 8 }), 2);
  assert.deepEqual(cacheLines([{ address: 60, parts: [{ offset: 0, size: 8 }] }]).map(line => [line.address, line.pieces[0].column, line.pieces[0].length]), [[0, 60, 4], [64, 0, 4]]);
});

test('debugger traces every runnable listing to its documented output and inspects check-only listings', async () => {
  for (const asset of [
    'debugger-ui.js', 'memory-map.js', 'memory-viewer.js', 'vesper-trace.js', 'vesper-parse.js',
    'vesper-sugar.js', 'vesper-runtime.js', 'vesper-heap.js', 'vesper-builtins.js',
  ]) {
    await access(resolve(dist, asset));
  }
  const siteJs = await readFile(resolve(dist, 'site.js'), 'utf8');
  const siteCss = await readFile(resolve(dist, 'site.css'), 'utf8');
  assert(siteJs.includes('./debugger-ui.js') && siteJs.includes('attachDebugger'));
  assert(siteCss.includes('.ves-debugger') && siteCss.includes('.dbg-seq-strip'));

  const failures = [];
  let tracedCount = 0;
  let inspectedCount = 0;
  for (const file of pages.keys()) {
    if (file === referenceFile) continue;
    for (const { name, expected, program } of listings(file)) {
      const result = traceProgram(program);
      if (expected !== undefined) {
        tracedCount++;
        if (!result.ok || result.mode !== 'trace' || !result.steps.length || result.output !== expected) {
          failures.push({ file, name, expected, actual: result.ok ? result.output : result.error });
        } else {
          const overlap = firstOverlap(result, program);
          if (overlap) failures.push({ file, name, expected: 'separate objects', actual: overlap });
        }
      } else {
        inspectedCount++;
        if (!result.ok || !result.declarations) {
          failures.push({ file, name, expected: 'inspect', actual: result.error });
        }
      }
    }
  }
  assert.deepEqual(failures, []);
  assert(tracedCount >= 170, `Expected >= 170 traced runnable listings, got ${tracedCount}`);
  assert(inspectedCount >= 20, `Expected >= 20 inspected declaration listings, got ${inspectedCount}`);
});

test('debugger stops a long loop at its step budget', () => {
  const trace = traceProgram('fn main() -> u64 { for i in 0..100000000 { } 7 }');
  assert.equal(trace.ok, false);
  assert.match(trace.error, /budget exceeded/);
});

test('the caret stays after the same token when formatting adds a comma', () => {
  const typed = 'struct P { x: i64, y: i64 }\nfn main() -> i64 { 1 }\n';
  const formatted = 'struct P {\n    x: i64,\n    y: i64,\n}\nfn main() -> i64 {\n    1\n}\n';
  const at = formattedOffset(typed, formatted, typed.indexOf('1 }') + 1);
  assert.equal(at, formatted.indexOf('1\n') + 1);
  // And when joining a list drops it.
  const joined = formattedOffset(formatted, typed, formatted.indexOf('1\n') + 1);
  assert.equal(joined, typed.indexOf('1 }') + 1);
});

test('debugger scopes, types and fails like the compiler', () => {
  // Each value is what `vesper run` returns for the program.
  const cases = [
    ['fn main() -> i64 { let a = 1; { let a = 2; a }; a }', '1'],
    ['fn main() -> i64 { let x = 5; let y = if x == 0 { 1 } else { let x = 10; x }; x }', '5'],
    ['fn main() -> u64 { let s: u8 = 255; widen_u64(s +% 43) }', '42'],
    ['fn main() -> u64 { handle Fail[ArithOverflow] in { let a: u64 = 3; a - 10 } with { return v => v, raise(e, _) => 99 } }', '99'],
    ['fn main() -> u64 { let mut h: u64 = 1; for k in 0..50 { h = h *% 31; } h }', '15480328025988079041'],
    ['fn main() -> i64 { handle Fail[RuntimeError] in { handle Fail[ArithOverflow] in { let z = 0; 1 / z } with { return v => v, raise(e, _) => -1 } } with { return v => v, raise(e, _) => -2 } }', '-2'],
    ['fn f(v: u16, c: u64) -> u16 { handle Fail[ArithOverflow] in { v << c } with { return r => r, raise(_e, _) => 7 } } fn main() -> u64 { widen_u64(f(1, 16)) }', '7'],
    ['fn main() -> i64 { let c: u8 = 8; handle Fail[ArithOverflow] in { 1 << c } with { return r => r, raise(_e, _) => 7 } }', '256'],
    ['fn f(x: f32) -> bool { x + 1.0 == x } fn main() -> bool { let b: f32 = 16777216.0; f(b) }', 'true'],
    ['fn half(x: i64) -> Result[i64, i64] { if x == 0 { Err(42) } else { Ok(x) } } fn main() -> i64 { handle Fail[i64] in { half(0)? } with { return v => v, raise(e, _) => e } }', '42'],
    ['fn main() -> i64 { let x = 1; let f = { let x = 2; || x }; f() }', '2'],
    ['fn main() -> i64 { let mut x = 1; let f = || x; x = 5; f() }', '1'],
    ['fn main() -> i64 { let x = 1; let f = || x; let x = 2; f() +% x *% 100 }', '201'],
    ['fn main() -> i64 { handle Fail[Option[i64]] in { Fail::raise(Option::Some(1)) } with { return v => v, raise(e, _) => 42 } }', '42'],
    ['enum Problem { Bad } type Alias = Problem; type Again = Alias; fn main() -> i64 { handle Fail[Again] in { Fail::raise(Problem::Bad) } with { return v => v, raise(e, _) => 42 } }', '42'],
    ['fn catch[E: copy](e: E) -> i64 { handle Fail[E] in { Fail::raise(e) } with { return v => v, raise(_e, _) => 42 } } fn main() -> i64 { catch[Option[i64]](Option::Some(1)) }', '42'],
    ['type R = Result[i64, i64]; fn f() -> R { let x: Result[i64, i64] = Err(42); let y = x?; Ok(y) } fn main() -> i64 { match f() { Ok(v) => v, Err(e) => e +% 1 } }', '43'],
    ['fn main() -> i64 { let mut a = [10, 12, 14]; for x in inout a { x +%= 2; } a[0] +% a[1] +% a[2] }', '42'],
    ['copy struct Cell { v: u64 } fn bump(inout s: Slice[Cell]) { for c in inout s { c.v +%= 5; } } fn main() -> u64 { let mut q = ChunkSeq::new[Cell](); q.push(Cell { v: 10 }); q.push(Cell { v: 17 }); q.push(Cell { v: 10 }); let end = q.len(); bump(inout q[1..end]); (q.try_get(0) ?? Cell { v: 0 }).v +% (q.try_get(1) ?? Cell { v: 0 }).v +% (q.try_get(2) ?? Cell { v: 0 }).v +% u64::MIN }', '47'],
    ['fn main() -> u64 { let mut q = ChunkSeq::new[u64](); q.push(10); match q.try_get_mut(0) { Some(n) => { n +%= 2; }, None => (), }; q.try_get(0) ?? 0 }', '12'],
    ['fn main() -> u64 { let mut a = [10, 20]; match a.try_get_mut(1) { Some(n) => { n = 32; }, None => (), }; match a.try_get_mut(2) { Some(n) => { n = 99; }, None => (), }; a[0] +% a[1] }', '42'],
    ['fn main() -> u64 { handle Fail[RuntimeError] in { let mut q = ChunkSeq::new[u64](); q.push(1); q.set(1, 42); 0 } with { return v => v, raise(e, _) => match e { RuntimeError::IndexOutOfBounds => 7, _ => 8 } } }', '7'],
  ];
  for (const [program, expected] of cases) {
    assert.equal(traceProgram(program).output, expected, program);
  }
  // Each right side is what `vesper run` prints for the program.
  const displays = [
    ['struct P { z: i64, a: i64 } fn main() -> (P, Box[i64]) { (P { z: 1, a: 2 }, Box::new(4)) }', '(P { a: 2, z: 1 }, Box(4))'],
    ['fn main() -> ChunkSeq[i64] { ChunkSeq::new[i64]() }', '<ChunkSeq len=0>'],
    ['fn main() -> Str { "a\\0b\\u{1}\\u{a0}é\\x27\\"" }', '"a\\0b\\u{1}\\u{a0}é\'\\""'],
  ];
  for (const [program, printed] of displays) {
    assert(sameResult(traceProgram(program).comparable, printed), program);
  }
  // Floats compare as the compiler writes them.
  const floats = 'fn main() -> (f64, f64, f32, f64, f64) { (1.0, -0.0, 0.1f32, 1000000000000.0 * 1000000000000.0, 0.0000001) }';
  assert(sameResult(traceProgram(floats).comparable, '(1, -0, 0.1, 1000000000000000000000000, 0.0000001)'));
  assert(sameResult('Some(1)', 'Option::Some(1)'));
  assert(!sameResult('"a b"', '"ab"'));
  assert(!sameResult('"Foo::Bar"', '"Bar"'));
  assert(sameResult('()', ''));
  assert(!sameResult('2', '1'));
});

test('memory inspector tracks linear moves, disjoint projections, @fip reuse, lazy WHNF, regions, and handlers', () => {
  const findListing = (page, name) => listings(page).find(x => x.name === name).program;

  // 1. Disjoint slice borrows on ChunkSeq (`disjoint_slices.ves`)
  const slicesTrace = traceProgram(findListing('borrowing.html', 'disjoint_slices.ves'));
  assert.equal(slicesTrace.output, '42');
  assert(slicesTrace.steps.some(st => st.heap.some(h => h.kind === 'ChunkSeq' && h.slices.length === 2)));

  // 2. Disjoint field projections (`deep_projections.ves`)
  const projTrace = traceProgram(findListing('borrowing.html', 'deep_projections.ves'));
  assert.equal(projTrace.output, '142');
  assert(projTrace.steps.some(st => st.frames.some(fr => fr.bindings.some(b => b.locks?.['hdr.seq'] === 'inout' && b.locks?.['stats.sent'] === 'inout'))));

  // 3. `out` uninit -> initialized destination & linear `sink` move (`frame_fill.ves`)
  const outTrace = traceProgram(findListing('functions.html', 'frame_fill.ves'));
  assert.equal(outTrace.output, '142');
  assert(outTrace.steps.some(st => st.frames.some(fr => fr.bindings.some(b => b.name === 'hdr' && b.status === 'uninit'))));
  assert(outTrace.steps.some(st => st.frames.some(fr => fr.bindings.some(b => b.name === 'hdr' && b.status === 'live'))));

  // 4. `@fip` in-place Box cell reuse (`fip_tree.ves` and `unbox` + `reuse_hole`)
  const fipTrace = traceProgram(findListing('data.html', 'fip_tree.ves'));
  assert.equal(fipTrace.output, '42');
  assert(fipTrace.steps.some(st => st.heap.some(h => h.kind === 'Box' && h.reusedCount > 0)));
  const reuseHoleTrace = traceProgram(findListing('data.html', 'fip_unbox_reuse_hole.ves'));
  assert.equal(reuseHoleTrace.output, '42');
  assert(reuseHoleTrace.steps.some(st => st.heap.some(h => h.kind === 'Box' && h.reusedCount > 0)));

  // 5. In-place `lazy` WHNF forcing (`lazy_catenable_list.ves`)
  const lazyTrace = traceProgram(findListing('data.html', 'lazy_catenable_list.ves'));
  assert.equal(lazyTrace.output, '42');
  assert(lazyTrace.steps.some(st => st.kind === 'lazy'));

  // 6. Scoped region bump arena, checkpoint & rewind (`region_commit_order.ves`)
  const regTrace = traceProgram(findListing('regions.html', 'region_commit_order.ves'));
  assert.equal(regTrace.output, '32');
  assert(regTrace.steps.some(st => st.regions.some(r => r.slots.some(s => s.status === 'rewound'))));

  // 7. Stateful & non-tail algebraic effect handlers (`stateful_entropy.ves`, `resumable_ask.ves`)
  const effTrace = traceProgram(findListing('effects.html', 'stateful_entropy.ves'));
  assert.equal(effTrace.output, '42');
  assert(effTrace.steps.some(st => st.handlers.some(h => h.hasState && h.opsHandled > 0)));
  assert.equal(traceProgram(findListing('effects.html', 'resumable_ask.ves')).output, '42');
});

test('interactive explorers cover hygienic macro stepping, SIMD lowering, memory layouts, and projection rules', async () => {
  for (const asset of ['compiler-explorer.js', 'layout-explorer.js', 'explorers-extra.js', 'explorers-ui.js']) {
    await access(resolve(dist, asset));
  }
  const explorersPage = pages.get('explorers.html');
  assert(explorersPage, 'Missing built dist/explorers.html');
  for (const kind of ['macro', 'simd', 'arena', 'projection', 'effects']) {
    assert(explorersPage.source.includes(`data-explorer="${kind}"`), `Missing ${kind} explorer host`);
  }
  assert(pages.get('index.html').source.includes('href="explorers.html"'), 'Missing topbar link to explorers.html');

  const interpret = createInterpreter(async () => WebAssembly.compile(await readFile(wasm)));

  // 1. Macro expansion stepper & Stage-2 agreement
  for (const preset of MACRO_PRESETS) {
    const tr = traceProgram(preset.code);
    assert(tr.ok && tr.mode === 'trace', `Macro preset ${preset.id} failed trace: ${tr.error}`);
    assert(tr.expansionSites.length > 0 && tr.expandedSource.length > 0, `Missing expansion sites on ${preset.id}`);
    assert(tr.steps.some(s => s.isMacroStep && s.expansionId > 0 && s.expLine > 0), `Expected macro steps on ${preset.id}`);
    const stage2Run = await interpret({ source: preset.code, mode: 'run' });
    assert(stage2Run.ok, `Stage-2 run failed on ${preset.id}: ${stage2Run.output}`);
    assert.equal(tr.output, stage2Run.output, `Output mismatch on macro preset ${preset.id}`);
    const stage2Expand = await interpret({ source: preset.code, mode: 'expand' });
    assert(stage2Expand.ok && stage2Expand.output.length > 0, `Stage-2 expand failed on ${preset.id}`);
  }
  const hygTrace = traceProgram(MACRO_PRESETS[0].code);
  assert.equal(hygTrace.output, '42');
  assert(hygTrace.steps.some(st => st.frames.some(fr => fr.hygienicBindings?.some(hb => hb.name.startsWith('total (hyg#')))));
  const cbvTrace = traceProgram(MACRO_PRESETS[1].code);
  assert.equal(cbvTrace.output, '46');
  assert(cbvTrace.steps.some(st => st.frames.some(fr => fr.hygienicBindings?.some(hb => hb.name.startsWith('$val (arg#')))));

  // 2. SIMD compiler explorer & Codex zero-heap classifier
  assert(hasSimdConstructs(SIMD_PRESET));
  const lowered = lowerSimdToTargets(SIMD_PRESET);
  assert(
    lowered.hasSimd
      && lowered.avx2.length >= 6
      && lowered.avx2.length === lowered.neon.length
      && lowered.neon.length === lowered.wasm.length
      && lowered.sve2.length === lowered.avx2.length
      && lowered.rvv1.length === lowered.avx2.length,
  );
  const sim128 = simulateSimdKernel({ profile: 'Baseline128', needle: 36, maskLo: 0, maskHi: 10, opMode: 'eq_count' });
  assert.equal(sim128.width, 16);
  assert.equal(sim128.bits, 128);
  assert.equal(sim128.hitMask.filter(Boolean).length, 4);
  const sim256 = simulateSimdKernel({ profile: 'Avx2', needle: 36, maskLo: 0, maskHi: 22, opMode: 'eq_count' });
  assert.equal(sim256.width, 32);
  assert.equal(sim256.bits, 256);
  assert.equal(sim256.hitMask.filter(Boolean).length, 8);
  const simdTrace = traceProgram(SIMD_PRESET);
  const dispatchFn = simdTrace.declarations.functions.find(f => f.name === 'scan_dispatch');
  const badges = classifyFunctionCapabilities(dispatchFn, SIMD_PRESET.split('\n'));
  assert(badges.some(b => b.label === 'Zero-Alloc (eff [])'));

  // 3. Static struct & wire byte-layout calculations + [T-CallProj] projection matrix
  // The expected sizes are the ones `vesper doc --json` reports for these declarations.
  const layoutSource = 'type Id = u32; struct Inner { x: u64, y: u64 } struct S { a: u8, b: u32, c: Inner, d: bool } '
    + 'struct T { s: String, t: (u8, u64), w: u128, q: ChunkSeq[u8], n: S, r: [u64; 4], f: fn(u64) -> u64 } '
    + 'enum E { A, B(u8, Inner), C(u64) } struct Holds { e: E, i: Id } struct Z {} struct Boxed { a: u64, b: Box[u64] }';
  const layoutDecls = extractDeclarations(parseVesper(layoutSource));
  const layoutOf = name => computeStructLayout(layoutDecls.structs.find(s => s.name === name), layoutSource, layoutDecls);
  assert.deepEqual(layoutOf('S').fields.map(f => [f.offset, f.size]), [[0, 8], [8, 8], [16, 16], [32, 8]]);
  assert.deepEqual(['Inner', 'S', 'T', 'Holds', 'Z'].map(name => layoutOf(name).totalSize), [16, 40, 144, 40, 8]);
  assert.equal(layoutOf('Boxed').totalSize, null);
  const wireLayout = computeStructLayout(
    { name: 'W', mode: 'copy', tiled: null, fields: [{ name: 'a', ty: 'u8' }, { name: 'b', ty: 'u64be' }, { name: 'c', ty: 'u8' }, { name: 'd', ty: 'u32be' }] },
    'wire struct W { a: u8, b: u64be, c: u8, d: u32be }',
  );
  assert.equal(wireLayout.isWire, true);
  assert.equal(wireLayout.totalSize, 14);
  const wideSource = 'wire struct Wide { a: i16be, b: u16le, c: i32be, d: i32le, e: u128be, f: i128le, g: WireTag16 }';
  const wideDecls = extractDeclarations(parseVesper(wideSource));
  assert.equal(computeStructLayout(wideDecls.structs[0], wideSource, wideDecls).totalSize, 46);
  const alignSource = 'wire struct Word { a: u32 } wire struct Framed { z: ZeroPad[4], w: Word }';
  const alignDecls = extractDeclarations(parseVesper(alignSource));
  assert.equal(computeStructLayout(alignDecls.structs[1], alignSource, alignDecls).align, 4);
  assert.equal(computeStructLayout(wideDecls.structs[0], wideSource, wideDecls).align, 1);
  // Each struct holds the one before it twice, so the sizes are only found in time when each is found once.
  const DOUBLINGS = 40;
  const chain = ['struct D0 { a: u64 }'];
  for (let i = 1; i <= DOUBLINGS; i++) chain.push(`struct D${i} { a: D${i - 1}, b: D${i - 1} }`);
  const chainDecls = extractDeclarations(parseVesper(chain.join(' ')));
  assert.equal(computeStructLayout(chainDecls.structs.at(-1), chain.join(' '), chainDecls).totalSize, 8 * 2 ** DOUBLINGS);

  assert.equal(evaluateProjectionRule({ path: 'b.net.rx', pass: 'inout' }, { path: 'b.metrics.rx_packets', pass: 'inout' }, false).ok, true);
  assert.equal(evaluateProjectionRule({ path: 'b.net', pass: 'inout' }, { path: 'b.net.rx', pass: 'in' }, false).code, 'E0301');
  assert.equal(evaluateProjectionRule({ path: 'b.net.rx', pass: 'inout' }, { path: 'b.metrics.rx_packets', pass: 'inout' }, true).code, 'E0402');

  // 4. Bulk ChunkSeq, byte-class scan, and ASCII folding builtins in debugger tracer
  const byteScanTrace = traceProgram(`fn main() -> u64 {
    let view = "VESP".as_bytes();
    let mut buf = ChunkSeq::new();
    buf.extend_ascii_lowercase(in view);
    let _ = buf.try_extend_from_within(0, 2);
    let expected = "vespve".as_bytes();
    let ok = buf.as_slice().eq_ignore_ascii_case(in expected);
    let pos = buf.as_slice().find_byte(101_u8) ?? 0;
    if ok && buf.as_slice().sum_be16() > 0 { 41 +% pos } else { 0 }
}`);
  assert.equal(byteScanTrace.output, '42');

  // 5. AppendBuffer::try_push, Shared raw/ptr_eq handles, and try_copy_within in debugger tracer
  const appendSharedTrace = traceProgram(`fn main() -> u64 {
    let buf = AppendBuffer::with_capacity(4);
    let ok0 = buf.try_push(0, 10_u64);
    let ok1 = buf.try_push(1, 20_u64);
    let sh = Shared::new(12_u64);
    let sh2 = Shared::from_raw(Shared::into_raw(sh.clone()));
    let same = Shared::ptr_eq(in sh, in sh2);
    let mut seq = ChunkSeq::new();
    for v in [3_u64, 7_u64, 0_u64, 0_u64] {
        seq.push(v);
    }
    let copied = seq.try_copy_within(0, 2, 2);
    if ok0 && ok1 && same && copied {
        (buf.get(0) ?? 0) +% (buf.get(1) ?? 0) +% sh2.load() +% ((seq.try_get(3) ?? 0) -% 7)
    } else {
        0
    }
}`);
  assert.equal(appendSharedTrace.output, '42');
  assert(appendSharedTrace.steps.some(st => st.heap.some(h => h.kind === 'AppendBuffer' && h.len === 2)));
});
