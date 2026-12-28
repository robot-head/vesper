# @vesper/lsp-server

The session loop of `vesper lsp`. It reads frames, answers refused bodies,
the request gate and the notification gate with
[`@vesper/lsp`](../vesper-lsp/README.md), and hands everything else to the
session seam of `@vesper/driver-engines`:

- `lsp_publish_diagnostics` answers the `textDocument/publishDiagnostics`
  params of an opened or changed document;
- `lsp_session_request` answers a request over the open documents with a
  result, an error object or a decline.

The CLI's override of `@vesper/driver-engines` answers both with
[`@vesper/lsp-session`](../vesper-lsp-session/README.md). The server stays up
when the session declines: a document it cannot analyze publishes a
`VESPER_ANALYSIS_UNAVAILABLE` warning, and a request is answered with error
`-32003`, "Checked source analysis is unavailable". Notifications for a
`Loom.toml` manifest are ignored.

A reply echoes the request's id as the client wrote it, a string or a number.

The server follows at most 32 open documents of at most 128 KiB each, and takes
messages of at most 2 MiB. It does not go on answering from text that is behind
the editor's:

- A document it refuses to open gets a `window/showMessage` that says why.
- A change it cannot apply closes the document, clears its diagnostics and
  shows a `window/showMessage` that asks the user to reopen the file. The
  formatting copy of a larger file stays if it took the change.
- A message over 2 MiB, up to the framing limit of 8 MiB, is skipped. It may
  have changed any document, so the server drops them all and says so.

`src/package_check.ves` runs `vesper check` as a child process over the open
buffers, for documents whose diagnostics the session cannot answer alone: those
of a package, and a file outside every package that is past the session's
analysis bounds. The check's report answers for them, so the editor shows what
a batch check shows.

An edit of only white space and comments starts no check while none is waiting
or running: the last check's diagnostics move with their tokens
(`src/trivia.ves`). Doc comments, `#!` lines and the header of inner doc
comments count as code, as does adding or removing a line break between two
tokens. A file that changes on disk without an open buffer is read by the next
check, so an edit of only white space and comments does not pick it up.

`src/quick_fix.ves` adds quick fixes to the answer of
`textDocument/codeAction`, in the live loop. The server keeps the params it last
published for each document and computes the fixes from those diagnostics and
the open buffer, for a client with literal code actions and versioned
`documentChanges`. A client without `publishDiagnostics.relatedInformation`
gets no fix for `E0307` or `E0313`, which edit the declaration.

`serve_live` reads its `Client` as bytes arrive and writes its frames itself,
with `read_wait` (`poll` on Unix, `PeekNamedPipe` on Windows) and `write_all`
of `@vesper-std/process`. `serve_stdio_native` serves standard input and
output, and is `vesper lsp`.

Hosts can register generated schema previews with `schema::register_view`
and pass the views to `serve_native_with_views` or `serve_stdio_with_views`.
The server returns empty lists for formatting, range formatting and code
actions on registered preview URIs. The input schema remains editable.
For a definition request, a registered
preview returns `null` if the requested version, preview text or open input
does not match the snapshot, or if no mapping covers the cursor. The editor
controls whether the virtual document accepts typing.

`src/mirrors.ves` keeps, for each open document, the recovery record the
session computes, packed with the documents the session reads.

The proof ledger keeps at most 4,096 `vesper.proofAudit` records; a command
past them is declined.
