# @vesper/lsp-server

The CLI and differential harness use the same Vesper session. `serve`
reads a framed stream and applies the request and notification gates from
`@vesper/lsp`. The server tracks open documents and calls
`@vesper/lsp-session` for publications and requests.

`serve_live` reads a client incrementally with `read_wait` and writes
frames with `write_all` from `@vesper-std/process`. The CLI calls
`serve_stdio` for standard input and output. Package-aware code actions
use the filesystem through `@vesper/cli-engine-commands`.

In [the differential tests](../../tests/self_host_lsp_core.rs), Rust
`serve_with` supplies the independent expected frames and session result.
The Vesper loop runs in memory and over pipes at different read sizes.
The timer test also compares background proof notifications.
