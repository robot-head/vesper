# @vesper/tool-fetch

`vesper-fetch`, which `vesper fetch` runs when it is on `PATH`. It runs on Linux
and macOS.

```
vesper fetch [Loom.toml] [-o Loom.catalog.json] [--lockfile Loom.lock] [--state DIR]
vesper resolve --catalog Loom.catalog.json -o Loom.lock
```

`vesper fetch` reads the manifest's `[registries]`, verifies what they serve
with `@vesper/loom-sync` and writes the catalog that `vesper resolve --catalog`
selects from. A yanked release is in the catalog only when the lockfile holds
it. The state directory defaults to `$HOME/.vesper/registry`.
