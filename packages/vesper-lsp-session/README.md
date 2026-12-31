# @vesper/lsp-session

The `vesper lsp` session: the diagnostics and request answers for open
documents, over the Vesper checker. [`@vesper/lsp-server`](../vesper-lsp-server/README.md)
reaches it through the session seam of `@vesper/driver-engines`
(`lsp_publish_diagnostics`, `lsp_session_request`), which the CLI's override
answers. Each answer is a result, an error object, or a decline, which the
server answers without ending the session.

## Diagnostics

`publish_diagnostics` (`snapshot.ves`, `publish.ves`) builds the
`textDocument/publishDiagnostics` params of a document. It answers a document
that parses cleanly, passes the editor guards (`@vesper/editor-guard`), fits
the analysis bound and whose diagnostics pass the budgets: `checked` when it
has none, and otherwise the rendered diagnostics
([`@vesper/lsp-publish`](../vesper-lsp-publish/README.md)).

A document past the editor's budgets still publishes `checked` when the checker
finds nothing in it and checking it cannot grow a type exponentially
(`cannot_double` of `@vesper/editor-guard`). Such a document is bounded by the
lexer's and parser's limits. The checker reads one file alone, so it publishes
no diagnostics for such a document: they could name what its package supplies.

For any other document, `publish_unanalyzed` builds one
`VESPER_ANALYSIS_UNAVAILABLE` warning, so the document never reads as clean.

A document past the editor's budgets still publishes `checked` when the checker
finds nothing in it and checking it cannot grow a type exponentially
(`cannot_double` of `@vesper/editor-guard`). Such a document is bounded by the
lexer's and parser's limits. The checker reads one file alone, so it publishes
no diagnostics for such a document: they could name what its package supplies.

For any other document, `publish_unanalyzed` builds one
`VESPER_ANALYSIS_UNAVAILABLE` warning, so the document never reads as clean.

- `lsp_diagnostics_budget` (`budget.ves`): the count, byte, related-label and
  span budgets of a diagnostic list, with the resource reason. It declines on
  `E0143` and `E0144`, which need the sugar expansion's origins.
- `lsp_analysis_fits`: whether the metadata and type-node budgets provably
  hold for a document. The session declines a larger document rather than
  guess.
- `lsp_source_blake3`: the `source_blake3` of the `vesper` metadata object.

A document that fails to parse publishes `parse_error` with the syntax
diagnostics, followed by the semantic diagnostics of every function that
parsed intact (`scoped.ves`). The `recovery` metadata names
`analyzed_functions` and the `unavailable` spans (`damaged_function`,
`invalid_context`, ...). The recovery gate of `@vesper/lsp-features` decides
whether the damage is isolated; each intact function is then checked against
the validated context items (types, enums, effects). The recovery parser's
work allowance is counted exactly (a document that exhausts it gets
`complete_item_parse_unavailable`), while budgets over serialized values are
bounded from above by tokens and bytes, so a document that could reach them
is declined.

### Definition across files

The single-file checker does not judge a module that imports from another one,
so `textDocument/definition` in a document of a package first asks
`project_definition` (`project.ves`). It reads the written sources: a name a
`use` brings in, `Type::member`, and the field or method of `value.name`,
following the types that annotations, struct literals, return types, fields and
variant payloads write, including what a call returns inside `Option` or
`Result` when a pattern or `?` unwraps it. It runs again for each module the driver loads, from the
package and from its path dependencies. It does not follow a type it would have
to infer, such as a field declared with a type parameter. It reads no scoped
`use model`, so a method call goes to the first `impl` of the type that declares
the name.

In the live `vesper lsp` loop, `textDocument/hover` uses the same resolver when
the single-file checker cannot answer, and shows the header of the declaration.
`textDocument/documentSymbol` and `workspace/symbol` read the syntax alone, so
they answer for documents that import other modules.

### `sys module` documents

A `.vsys` document is read by the `.vsys` reader (`@vesper/vsys`), not the
Vesper checker. `publish_sys_module`
(`sys_module.ves`) reports the refusal the compiler would report for the file
on the host's target, or `checked` when the compiler accepts it. A refusal the
manuscript does not number has the code `E0115`.

`sys_module_request` (`sys_requests.ves`) answers these requests over the
declarations `@vesper/vsys` reads from a file (`module_outline.ves`):

- `textDocument/documentSymbol` lists the top-level declarations and the
  methods of `dynload` tables and interfaces, of every `@cfg`.
- `textDocument/hover` shows the declaration a name declares or refers to, its
  `///` comment, and what the reader computes for the host's target: the value
  of a constant or variant, the size and alignment of a `c struct`, or the
  offset of a field.
- `textDocument/definition` answers the name of the declaration in the same
  file that the word under the cursor refers to, or `null`.
- `workspace/symbol`, while a `sys module` document is open, lists the matching
  declarations of every open document: those `documentSymbol` lists for a
  `sys module` document, and the checker's for a `.ves` document.

A file the compiler refuses answers each with the `ANALYSIS_UNAVAILABLE` error
and its diagnostic. The other request methods below do not read `sys module`
documents.

### Definitions from `.ves` into `sys module` files

In the live `vesper lsp` loop, `textDocument/definition` on a name that a `.ves`
document imports from a `sys module` answers the declaration in the `.vsys`
file (`sys_imports.ves`). It reads the `use` declarations and the word under
the cursor, not the checker's result, so it answers while the package does not
check. The path is `sys::<module>` (after any `self`, `super` or `crate`), or
`@<package>::sys::<module>` for a dependency that the manifest names with a
`path`. The server finds the nearest `Loom.toml` above the document and reads
the file that `[vsys.<module>]` names, or the editor's text when that file is
open. A mapping's view type `MView` answers the mapping `M`. A name that a
`pub use` re-exports is not followed.

## Requests

`session_request` (`request.ves`) answers the requests the loop passed through
its gates:

| Request | Module |
| --- | --- |
| `textDocument/formatting`, `textDocument/rangeFormatting` | `formatting.ves`, over `@vesper/lsp-format` |
| `textDocument/documentSymbol`, `textDocument/definition`, `workspace/symbol` | `navigation.ves`; `definition` in a rejected document answers the `ANALYSIS_UNAVAILABLE` error with the diagnostics (`unavailable.ves`) |
| `textDocument/references` | `references.ves`, `members.ves` |
| `textDocument/prepareRename`, `textDocument/rename` | `rename.ves`, `members.ves` |
| `textDocument/hover` | `hover.ves` |
| `textDocument/completion`, `textDocument/inlayHint` | `lens.ves`, over the Lens request layer of `@vesper/lsp-features` |
| `textDocument/codeLens` | `lenses.ves` |
| `textDocument/codeAction` | `actions.ves`, `extract.ves` |
| `vesper/macroPreview` | `preview.ves` |
| `vesper/recoveryStatus` | `recovery_status.ves` |
| `vesper/signatureSearch` | `search.ves`, `query.ves`, `snapshot.ves` |
| `workspace/executeCommand` (`vesper.proofAudit`) | `command.ves`, `ledger.ves` |

A code action request with nothing to offer answers `[]`, whether or not the
document checks: clients ask on every cursor move.

### Extract function

A code action request over a non-empty selection, whose `context.only` allows
`refactor.extract.function`, offers to move the selected statements or
expression into a new function placed after the enclosing function or `impl`
block. A value the selection only needs some fields of is passed as a field
projection (`inout stats.{hits, total}`), the modes follow how the selection
uses each value, and the new function declares the effects the checker asks
for. An action is offered only when the checker accepts both the document and
the edited source; a selection that returns, breaks or uses `?` out of itself
has none. Neither does a selection in a function with a `use` of its own or an
attribute other than `@allow`, which can change what the moved code means.

A document in a package is checked together with the package, which takes as
long as two package checks or more, so it gets the action only for a request
the user made (`context.only`, or `triggerKind` 1), not for an automatic one.

### Find references

`textDocument/references` lists the uses of a local binding (a parameter, a
pattern binding or a generic parameter), of a top-level item (a function,
type, effect, trait or constant) or of a field, a method or an enum variant.

A local's uses come from its document. An item's uses come from every `.ves`
file under the package's `src`, including uses through `use` lists, aliases,
`module::item` paths and re-exports, with an open document read as the editor
holds it. Modules of other packages are not searched. The request reads
tokens and the syntax tree, so it does not need the package to check. For a
document outside `src`, or outside a package, only its own uses are listed.

For a field, method or variant, what a `value.name` belongs to is read from
the types the source writes: annotations, struct literals, `self` and the
result types of calls. A use whose type cannot be told that way, such as
`.name` on a loop binding or on a generic parameter, is left out.

### Rename

`textDocument/rename` renames what find references resolves: a local binding,
or an item, field, method or enum variant of this package.
`textDocument/prepareRename` answers null on aliases and on items of other
packages. A local's rename edits its document. The others edit every module
under the package's `src` that uses the name. A `{ name }` shorthand in a
struct literal or pattern keeps the side that is not renamed: renaming a local
writes `name: new`, and renaming a field writes `new: name`.

The request is refused, with the reason as its error message, when:

- The new name is not an identifier, is a reserved word, or does not start in
  the same case as the old one.
- The new name is already used in the local's top-level declaration, or, for
  an item, in any module the rename changes.
- A module that uses the name does not parse or cannot be read. A field,
  method or variant is refused only when such a module may hold a shorthand of
  the name.
- The item is `main`, or has an `@export` or `@link_name` attribute.
- The item is public and a file elsewhere in the repository imports it from
  this package. The repository is the nearest directory above the package that
  holds `.git`.
- The document is in no package and imports the item from another module.
- For a field, method or variant: any `value.name`, `Type::name` or bare
  variant of that name belongs to a type that cannot be told. The message
  names the first one.
- The method belongs to a trait or implements one.
- The new name is already a field or method of the type, or for a variant, a
  variant or item of a module that uses the old one.
- The member's type is public, or it is a method, and a file elsewhere in the
  repository that imports from this package uses it or may use it.

The rename does not run the checker. Uses in other repositories are not seen.

In the live `vesper lsp` loop, completion reads the `capability_ceiling` of the
document's `Loom.toml`. A method whose effects exceed it ranks last and its
detail says which effects the ceiling leaves out.

Completion and inlay hints work on a document the checker rejects: the module
is typed with its diagnostics kept, and the Lens request layer runs over that
partial world. A document whose typing is skipped, or that leaves a type
unknown, is declined.

`vesper.proofAudit` answers every outcome that needs no Lean run (a document
that is not open or changed since the argument's version, a buffer the checker
rejects, a semantic model that is not available, a function the extraction
does not define, a failed extraction) and records it in the proof ledger. A
command that would start a Lean job is declined.
