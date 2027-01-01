# @vesper/aura-web

WebAssembly user-interface framework and browser backend for Vesper Aura
(manuscript §40.7–§40.11). The package combines a flat arena-indexed push-pull
reactive signal graph, two-ended prefix/suffix trimming with Longest Increasing
Subsequence (LIS) minimal-move keyed list diffing, a non-malleable binary DOM
mutation command buffer, `@vesper/aura` `Prepared` patch projection,
epoch-stamped streaming SSR with $O(K)$ resumable marker attachment, WCAG 2.2 AA
structural checks, and standalone scalar-ABI WebAssembly guest exports over
`@vesper-std/wasm`.

| Module | Contents |
| --- | --- |
| `src/codes.ves` | Protocol magic words, opcodes, allowlisted HTML tag and attribute codes, URI safety gate, event bitmasks, and budget constants |
| `src/signals.ves` | Three-color (`Clean`, `Check`, `Dirty`) push-pull signal arena, four-way intrusive `Link` cursor reuse, inner/outer phase guard, and ownership-depth effect flushing |
| `src/lis.ves` | Two-ended common prefix/suffix scan and $O(M \log M)$ Longest Increasing Subsequence keyed move planner |
| `src/wire.ves` | Padding-free 24-byte `WebBatchHeader`, 16-byte `WebPatchCmd` command encoder, deduplicated columnar UTF-8 string pool, and 24-byte `WebEventWire` ingress decoder |
| `src/ssr.ves` | Epoch-consistent streaming HTML serializer, interactive-only `data-v` resumability markers, `\u003c`-escaped JSON resume sidecar, and WCAG 2.2 AA structural validator |
| `src/reconcile.ves` | Generational `(slot, generation)` DOM handle slab, ABA stale-event rejection, `@vesper/aura` `Prepared` patch projection, controlled-input value resync, template-hole binding, and early-event FIFO replay |
| `src/wasm_guest.ves` | Standalone `VESPER_WASM_LIBRARY=1` scalar exports driving linear-memory command and event buffers over the four `@vesper-std/wasm` state cells |
| `src/lib.ves` | Public package surface re-exporting reactive, reconciliation, wire, SSR, and Wasm guest modules |

The companion browser host module in `website/aura-web-host.js` interprets
command batches in one boundary crossing per flush, refreshes typed-array views
across `WebAssembly.Memory.prototype.grow`, preserves selection ranges on
controlled text inputs, and enforces Content Security Policy and Trusted Types
confinement without `innerHTML` or `eval`.
