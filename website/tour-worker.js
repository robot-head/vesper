import { createInterpreter } from './tour-wasm.js';

const interpret = createInterpreter(async () => {
  const response = await fetch(new URL('vesper-tour.wasm', import.meta.url));
  if (!response.ok) throw new Error('Could not load the Vesper compiler.');
  return WebAssembly.compile(await response.arrayBuffer());
});

function connect(port) {
  port.onmessage = async ({ data: { id, source, mode } }) => {
    try {
      const result = await interpret({ source, mode });
      port.postMessage({ ...result, id });
    } catch (error) {
      // A RangeError is the stack or the memory running out, not a failed start.
      const output = error instanceof WebAssembly.RuntimeError || error instanceof RangeError
        ? 'The example stopped while checking or running. Try a smaller input.'
        : 'Could not start the Vesper compiler. Try again.';
      port.postMessage({ ok: false, output, id });
    }
  };
}

// A SharedWorker has one private port per document. Never broadcast edits or
// output to the other tabs. A dedicated worker is itself the sole endpoint.
if ('onconnect' in self) self.onconnect = event => connect(event.ports[0]);
else connect(self);
