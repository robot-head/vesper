const workerURL = new URL('./tour-worker.js', import.meta.url);
const workerOptions = { type: 'module' };
const runTimeoutMs = 30000;
const unavailable = 'Could not load the compiler. Try running the file locally.';

// One connection per document. SharedWorker also lets different chapters in
// separate tabs use the same compiled interpreter. Start it only on first Run.
export function createRunner({ SharedWorker, Worker } = globalThis, timeout = runTimeoutMs) {
  let shared = Boolean(SharedWorker);
  let worker;
  let serial = 0;
  let queue = Promise.resolve();

  function connect() {
    if (shared) {
      try {
        return new SharedWorker(workerURL, workerOptions);
      } catch {
        // Some browsers expose the constructor but disallow shared workers.
        shared = false;
      }
    }
    return new Worker(workerURL, workerOptions);
  }

  function execute(source) {
    return new Promise(resolve => {
      const id = ++serial;
      const timer = setTimeout(() => fail('Execution timed out. Try a smaller program.'), timeout);
      function finish(result) {
        clearTimeout(timer);
        if (worker) {
          const port = worker.port || worker;
          worker.onerror = port.onmessage = port.onmessageerror = null;
        }
        resolve(result);
      }
      function fail(output) {
        const failed = worker;
        finish({ ok: false, output });
        worker = undefined;
        if (failed?.port) {
          failed.port.close();
          shared = false;
        } else {
          failed?.terminate();
        }
      }
      try {
        worker ??= connect();
        const port = worker.port || worker;
        worker.onerror = port.onmessageerror = () => fail(unavailable);
        port.onmessage = ({ data }) => {
          if (data.id === id) finish(data);
        };
        port.postMessage({ source, mode: 'run', id });
      } catch {
        fail(unavailable);
      }
    });
  }

  // A waiting example gets its full time budget once the previous run ends.
  return source => {
    queue = queue.then(() => execute(source));
    return queue;
  };
}
