// Compares the Stage 2 tour module (@vesper/tour) with the Rust one
// (website/wasm) on every tour example in every mode, and on the probes
// that check-tour-wasm.mjs sends.
//
//   node scripts/compare-tour.mjs <rust.wasm> <stage2.wasm>
//
// Prints one line per mode with its matching and differing requests.
// Modes listed in PORTED_MODES must match on every request; a difference
// there exits with status 1, and the first differences are printed.
import { readFile } from 'node:fs/promises';
import { dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { evaluate } from '../tour-wasm.js';
import { readLessons } from './tour.mjs';
import { tourPrograms } from './tour-programs.mjs';

const MODES = ['run', 'check', 'test', 'test-case', 'check-tests', 'macro', 'expand', 'lean', 'format', 'highlight'];
// The modes whose engines @vesper/tour has in Vesper.
const PORTED_MODES = new Set(['format']);
const SHOWN_DIFFERENCES = 5;
const PROBES = [
  '// 😀\nfn main() -> i64 { true }',
  'fn main() -> i64 { 42 }',
  'fn main() -> i64 { true }',
  'fn main() {\n    // π <img> &\n',
  'fn main()->i64{42}',
  'fn main(',
  'fn main() { loop {} }',
  '',
  'x'.repeat(16 * 1024 + 1),
];

const [rustPath, stage2Path] = process.argv.slice(2);
if (!rustPath || !stage2Path) {
  console.error('usage: node scripts/compare-tour.mjs <rust.wasm> <stage2.wasm>');
  process.exit(2);
}
const instantiate = async path => (await WebAssembly.instantiate(await readFile(path))).instance.exports;
const rust = await instantiate(rustPath);
const stage2 = await readFile(stage2Path);
const stage2Module = await WebAssembly.compile(stage2);
if (WebAssembly.Module.imports(stage2Module).length) throw new Error('The Stage 2 tour module must have no imports');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const programs = tourPrograms(await readLessons(root));
const requests = [];
for (const program of programs) {
  for (const mode of MODES) {
    requests.push({ source: program.source, mode, test_case: mode === 'test-case' ? program.testCase ?? 'missing' : undefined });
  }
}
for (const source of PROBES) {
  for (const mode of MODES) requests.push({ source, mode });
}

let failed = false;
for (const mode of MODES) {
  const differences = [];
  let matched = 0;
  for (const request of requests.filter(r => r.mode === mode)) {
    const want = JSON.stringify(evaluate(rust, request));
    // A fresh instance per request, as the Stage 2 heap only grows.
    const got = JSON.stringify(evaluate((await WebAssembly.instantiate(stage2Module)).exports, request));
    if (want === got) matched += 1;
    else differences.push({ source: request.source.slice(0, 80), want: want.slice(0, 200), got: got.slice(0, 200) });
  }
  const ported = PORTED_MODES.has(mode);
  console.log(`${mode}: ${matched} match, ${differences.length} differ${ported ? '' : ' (not ported yet)'}`);
  if (ported && differences.length) {
    failed = true;
    for (const difference of differences.slice(0, SHOWN_DIFFERENCES)) console.log(JSON.stringify(difference, null, 2));
  }
}
process.exit(failed ? 1 : 0);
