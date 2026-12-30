# `@vesper-example/aura-web-kitchen-sink`

Self-contained `@vesper/aura-web` kitchen-sink state machine exercising every framework capability together:

1. Three-color (`Clean` / `Check` / `Dirty`) diamond push-pull `SignalGraph` with parity early cutoff;
2. Non-malleable 24-byte `AWB1` binary batch framing;
3. Static `<template>` registration, cloning, and cursor-hole binding (`OP_CLONE_TEMPLATE` + `OP_NAV_CURSOR`);
4. Patience LIS minimal-move keyed list reordering (`reconcile_keyed_children`);
5. Generational `(slot, generation)` ABA stale-event rejection;
6. Controlled `<input>` `edited_by_user` value resynchronization;
7. Streaming `O(K)` resumable SSR (`data-v` markers, `\u003c`-escaped JSON sidecar, and pre-Wasm early-event FIFO replay).
