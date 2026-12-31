// Prints whether the tour module at the path given extracts a small program to
// Lean on this process's stack. website.test.mjs starts it with a stack as
// small as a browser worker's.
import { readFile } from 'node:fs/promises';
import { createInterpreter } from '../tour-wasm.js';

const interpret = createInterpreter(async () => WebAssembly.compile(await readFile(process.argv[2])));
const { ok, output } = await interpret({ source: 'fn main() -> u64 { 0 }', mode: 'lean' });
if (!ok) throw new Error(output);
console.log('ok');
