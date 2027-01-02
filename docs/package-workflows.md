# Interface comparison and offline package resolution

These commands connect the checked compiler and the Loom libraries. The [manuscript](manuscript/README.md) defines the language and platform requirements.

## Checked source interfaces

```sh
vesper emit examples/interfaces/v1.ves --emit interface --package @example/receipts -o /tmp/receipts-v1.vhir
vesper emit examples/interfaces/v2.ves --emit interface --package @example/receipts -o /tmp/receipts-v2.vhir
vesper semver /tmp/receipts-v1.vhir /tmp/receipts-v2.vhir --json
```

The move from `linear` to `copy` lets a caller do more with a `Receipt`. The comparison returns `minor`. Export `v3-breaking.ves` under the same package name and compare it with v2 to see why the extra `Fail[u32]` requirement gives `major`. Without version flags, `major` and `unknown` exit nonzero. With `--json`, the command still writes the report to standard output. Each `caller_witness` describes a caller or an obligation in words. [Chapter 12](https://vesper-lang.org/docs/chapter-12.html) works through the reports.

Export runs after checking and before optimization. A single file uses the namespace given by `--package` and includes builtins such as `std/core::effect::Fail`. Calling a prelude helper in a function body does not add the helper to the file’s exports. A directory uses its manifest and exports the package’s public declarations and root re-exports. A `sys` module contributes its public names only when its manifest entry sets `visibility = "pub"`. Compare like inputs. For a package release, export the whole directory both times. Mixing the two forms can report removed builtins. Both preserve checked grades and heap guarantees. The directory also supplies the package ceiling. A supplied name does not authenticate its owner.

The experimental `.vhir` JSON describes source contracts. A declaration can have a structured form or a normalized written signature, including for an effectful function argument or an enum with named payloads. An `unsupported` entry makes even a comparison with the same file `unknown`. Binary layout and calling conventions require separate evidence.

The interface records a public alias's expanded type and a public
constant's declared type. For integers and Booleans that a pattern can
name, it includes the folded value. A change from `3` to `1 + 2` keeps
the same value. A change to `4` can break an array length or a match
and requires a major release.

For a function with an input `n: u8`, the exporter writes
`Fuel @ <= 2 * n + 1` as `"ceiling":[1,2]`. This fits a caller's old
limit of 511 units. A limit of 510 fails at 255. The report includes a
caller with the old limit, which you can check with `--caller`. A
`Pulse` pair records work and span separately. With `Fuel @ exact`,
a change to the inferred cost can require a major release even when
the written signature stays the same.

A public `wire struct` includes its byte layout in the source interface.
The signature records the checked offsets, type and byte order of each
field, explicit padding, constant values, nested layouts, size and alignment.
Changing the magic bytes from `*b"VES"` to `*b"VEN"` reports `E0720`
even though both fields occupy three bytes.

To check an external schema, pass `--schema-baseline OLD` and `--schema-candidate NEW` together. Use a pair of OpenAPI 3.1 scalar contracts, AsyncAPI Kafka channel descriptions, Protobuf source files or Protobuf descriptor sets. The CLI checks the schema pair first. A rejected pair stops the command even when the version numbers allow a breaking source change.

For example, removing `uint64 id = 2;` from a Protobuf message requires
both `reserved 2;` and `reserved "id";` in its place. Later versions must
keep those reservations. Reusing either the name or the number gives
`E0720`, even with a major bump and `--abi` on the same command.

### Check an actual caller

For a breaking issue, look for `caller_source` next to `caller_witness`. The former is a generated Vesper client. It can keep a linear value live across a call, hold a field loan, install an old handler or supply a counterexample from a failed implication. A rejected `vesper publish` includes the examples in `details.release_report.comparison.issues`. Save one as `client.ves` to try the same source against both releases. Some obligations have only a description, including ones too large to print.

For example, narrowing `where (n & 1) == 0` to `where (n & 3) == 0` on a `u64` produces a caller that passes 2. With `Fuel @ <= n` on the function, that caller reserves two units. To check an increase in cost on a variable input, the generated caller keeps the old `where` condition. A checked word counterexample uses the same input values in the diagnostic and in the generated Vesper. A standalone `ensures` promise marked `proof_only_post` can weaken while both versions still compile with the caller. The report distinguishes this contract change from a rejection by the type checker.

A change to a default can break a call with no change to the function body. Suppose `count[r: eff = []]() -> u64 eff [r]` gets a default of `[Fail[u32]]`. A pure caller of `count()` gets `E0401`. A caller that writes `count[eff []]()` keeps its choice. When testing a type default, bind the result first with `let value = empty();`. An expected result type on the call itself can supply the argument by inference.

For the receipt example you can also write your own `client.ves`.

```vesper
fn main() -> u64 {
    let Receipt { id } = receipt(42);
    id
}
```

```text
vesper semver examples/interfaces/v2.ves examples/interfaces/v3-breaking.ves --caller client.ves --json
```

The command exports both libraries and checks the same caller against each.
For two source files it appends the caller to copies. For two package
directories it creates a downstream package, so the caller must import
the library. A caller can also import packages from the library’s
nonoptional local dependency graph. For example, a client that passes
`SeqSnap` can import it from `@vesper-std/collections`. Each check
uses that revision’s copy of the dependency. If the library drops it,
the caller keeps the baseline copy.

A rejected baseline or a failure outside the caller stops
the comparison. A rejection at the candidate call adds `SV-Caller`.
Here `caller_check` contains `E0401` and the byte span in `client.ves`.
A successful caller check covers only that use.

To tie the check to two saved interfaces, pass the `.vhir` files as the
positional inputs and supply `--source-baseline OLD --source-candidate NEW`.
Use the same `--package` as in the original file exports. A mismatch
between either export and its sources stops the command.

For a package with a target-specific source directory, pass the same
`--target` to `vesper emit --emit interface` and `vesper semver`. For example,
`vesper semver before after --target x86_64-pc-windows-msvc --caller client.ves`
uses `src-windows` where present and `src` otherwise, even on a Linux host.
The compiler selects the same source tree for the downstream check and
for a native build requested with `--abi`.

### Check a native library

Use the same library name and target for both releases.

```text
vesper build --lib --lib-name receipts --embed-abi old.ves -o old.o
vesper build --lib --lib-name receipts --embed-abi new.ves -o new.o
vesper semver --abi old.o new.o --json
```

Each library output is one relocatable object, even if you name it
`libreceipts.a` or leave off the extension. The command reads ELF, Mach-O
and COFF objects. Extract individual members before comparing archives.

The private record binds a source interface and native ABI to the object
bytes. The command verifies the digest and symbols and checks the recorded
target against the processor and object format. It then compares source
promises, exported signatures and ordered layouts. Parameter names do
not affect a positional call. Swapping two fields can yield `E0720` even
for identical source interfaces.
`abi_check.evidence` identifies what the command checked.

| Evidence | Inputs |
| --- | --- |
| `embedded` | Two objects with embedded records |
| `objects` | Two objects and the source pair that reproduces them byte for byte |
| `rebuilt` | Two source files or package roots built by the command |
| `manifests` | Two native JSON declarations, with no object verification |

To compare two native manifests, save each library's JSON with
`vesper build --lib --interface FILE`, then run
`vesper semver --abi old.json new.json --json`. Each function's
foreign libraries must occur in the manifest. Functions, constant
getters, runtime services and destructors share one set of link names.
A duplicate symbol, an invalid parameter passing mode or an inconsistent
layout gives `E0720` before the release policy can accept a version.

A producer can also describe an export in JSON.

```json
{
  "exports": [{
    "name": "total",
    "signature": "x86_64-linux/C/total(u64)->u64",
    "fields": "id,total",
    "model": "ReceiptV1",
    "size": 16,
    "alignment": 8,
    "offsets": [0, 8],
    "bound": 10,
    "exact": false
  }]
}
```

With two such lists, `vesper semver --abi old.json new.json --json`
checks every old name. Reducing the bound to 9 is compatible here.
Changing the offsets to `[8, 0]` gives `E0720`. The report contains
`compatible` and `diagnostics`. The producer supplies the identities
and layout. These lists cannot establish the source-level version bump,
so omit both version flags. Use the same format on both sides.

For objects without records, add `--source-baseline old.ves`,
`--source-candidate new.ves` and `--lib-name receipts`. For a cross-build,
supply the original `--target` too. To require both a saved source
comparison and a native comparison, use `vesper semver old.vhir new.vhir
--abi-baseline old.o --abi-candidate new.o`. Each embedded source
interface must match its supplied file. A record by itself does not
authenticate the builder or prove the behavior of the machine code.

### Release-version policy

```sh
vesper semver /tmp/receipts-v1.vhir /tmp/receipts-v2.vhir --old-version 1.0.0 --new-version 1.1.0 --json
```

Supplying both version flags checks whether the proposed release bump covers the actual interface classification. Patch requires at least a patch increase, Minor at least a minor increase, and Major a numeric major increase. Larger bumps are allowed. Unknown interface comparisons always fail, including across a major bump. Without the version flags, the command reports the comparison alone.

Release policy version 1 compares SemVer precedence, so changing build metadata alone is not an increase. It applies the same conservative numeric-component rules to `0.x`; there is no automatic exception for breaking pre-1.0 changes. Prerelease comparisons are explicitly unsupported by this policy. Invalid version strings and unpaired/duplicate flags are errors.

The versioned release report contains the comparison, required/actual bump, acceptance and policy issues. An accepted intentional major release may still require downstream migration: breaking witnesses and required reborrow adapters remain in the report. This does not make it source-compatible or publish the package, and it does not establish source identity, provenance or executable ABI compatibility.

## Package archives

```sh
vesper publish path/to/package --vpkg /tmp/package.vpkg
vesper publish path/to/package --store /tmp/cas -o /tmp/receipt.json --json
```

Given a directory, `vesper publish` reads its `Loom.toml`, runs `vesper check` on the package and builds its `.vpkg` source archive. Without `--registry` or `--url` (see [registry commands](#registry-commands)) it uploads nothing and needs no registry. `--vpkg` writes the archive, `--store` puts it into a local CAS directory as a source blob, and `-o` writes the receipt. The receipt has `status: "packaged"`, the package name and version, `source_id`, `archive_bytes`, the list of `files` and the `cas` record; the text output also lists every file, so read it to see what the archive holds.

With a release mode, a directory is also held to the SemVer gate:

```sh
vesper emit --emit interface path/to/package -o package.vhir
vesper publish path/to/package --initial
vesper publish path/to/package --baseline old-package.vhir --old-version 1.0.0
```

The interface holds the public items of the package's own modules and
its root re-exports. It names each item `<package>::<kind>::<name>`,
with the module path in `<name>`, as in `@scope/name::fn::module::item`.
A dependency's type keeps its defining package. The receipt adds
`interface_id`, `interface_mif` and `semver_gate`. With `--store` it also
keeps the interface blob. The next release takes this release's
`vesper emit --emit interface` output as its `--baseline`.

The exporter uses a written signature (`"declaration": "signature"`)
for traits, conformances, generators, aliases, constants and items with
trait bounds. Changing a signature requires a major release. Adding one
requires a minor release, except that a new conformance for every type
to an existing trait requires a major release. The interface marks
functions that cannot grow the heap, whether they write `eff []` or the
package's `capability_ceiling` omits `Alloc`. Losing that guarantee also
requires a major release.

When the exporter cannot represent a public contract, it records an
`unsupported` entry. A package with such an entry can publish with
`--initial`. A subsequent release with `--baseline` fails because the
comparison is unknown.

With `--solution <Loom.lock>`, a directory's snapshot is checked against its `Loom.toml` and the receipt holds its CycloneDX SBOM in `gates.sbom`. `--advisories` with `--audit-policy` audits that snapshot, refuses a release with findings and puts the report in `gates.audit`. `--olean-root` with `--olean-module` and `--theorem` replays those theorems in the Lean kernel and puts the report in `gates.proof_audit`. `--expected` with `--policy` and `--bundle` checks the builder quorum and puts the report in `gates.attestation`. The expected identity's `source_tree` is the id that `vesper cas put-tree --domain source` gives the unpacked archive. A directory reads its own `Loom.toml` and refuses `--manifest`.

`--as-published` makes `vesper check` and `vesper emit --emit interface` read a package directory as a registry release, as whoever depends on it reads it: its `path` dependencies are not followed, `@vesper-std/` dependencies come from the compiler's catalog, and every other dependency is the release that `Loom.lock` selects under `.vesper/sources/`. A test registry uses it to export a release's interface from the uploaded archive.

The archive is a `ustar` tar stream compressed with zstd. Its entries are regular files in byte order of their paths, with mode `0644` and zero modification time, owner and group, so the same files give the same bytes. `source_id` is `b3v1:source:blob:` followed by the BLAKE3 object hash of those bytes. An archive is at most 4 MiB, and 64 MiB unpacked.

Every regular file under the directory goes in, except:

- files that a `.gitignore` file or the repository's `.git/info/exclude` leaves out, including the `.gitignore` files above the package up to the repository root;
- `.git`, `.hg`, `.jj`, `.svn`, `.lake`, `.vesper` and `.DS_Store` entries, and `*.vpkg` files;
- `target` and `buck-out` directories and `bazel-*` links at the package root;
- directories with a `Loom.toml` of their own, which are separate packages.

The ignore files decide this on their own: git's index and global excludes file are not read, so a file that git tracks in spite of an ignore rule is left out. POSIX character classes such as `[[:digit:]]` in a pattern are refused.

Packing fails on a symbolic link or special file that is not left out, on a path that is not portable (a reserved character or device name, or one too long for a `ustar` header), and on two paths that differ only in ASCII case.

`@vesper/loom-vpkg` also reads archives. `decode` accepts only the canonical form, and `unpack_into` writes it into a directory that does not exist yet, leaving nothing behind on failure. Neither one checks the `source_id`: the caller compares it with the one it expects.

## A registry in a directory

`@vesper/loom-local` keeps a registry in a directory and serves it on 127.0.0.1. Unless `init` is given a public URL it makes a test registry, so that `vesper fetch`, publishing and yanking can be tried on one machine. A test registry's signing seeds are fixed and public, the seed of its test identity provider among them: anyone can sign what it signs and sign in as anyone, so it is for testing only. [A public registry](#a-public-registry) trusts none of them.

```sh
vesper build packages/vesper-loom-local -o loom-local --link-search <crypto> --link-search <warp-keys>
vesper build packages/vesper-tool-confine -o vesper-confine   # Linux; keep it beside the compiler
loom-local init /tmp/registry
loom-local publish /tmp/registry path/to/package
loom-local yank /tmp/registry @scope/name 1.0.0
loom-local serve /tmp/registry --port 8787
```

The build links `vesper_crypto_sys` and `vesper_warp_keys`, as [`@vesper/loom-fetch`](../packages/vesper-loom-fetch/README.md) does; `<crypto>` and `<warp-keys>` are the directories that hold them.

- `init` makes an empty registry and signs its TUF root into `root.json`. The root names a key of its own for the targets, snapshot and timestamp metadata, and only `init` reads the root key's seed: the registry runs on the daily keys and the signed root, as it would with the root key kept offline.
- `publish` packs a package directory as `vesper publish` does, exports the release's interface from the archive, holds it to the SemVer gate, and signs the index record, the transparency log and the TUF metadata. It runs the compiler that `VESPER_COMPILER` names, or the `vesper` beside the program or on `PATH`, under the `vesper-confine` that `VESPER_CONFINE` names or that sits beside the compiler. `--unconfined` runs the compiler with your own rights instead. The gate compares a release with the highest stable release below it that has its major number, and a prerelease is not compared. When a higher stable release with that major number is published, the new version has to be a patch of an earlier release with its minor number.
- `yank` withdraws a release: it logs and indexes its record again as yanked. New resolutions pass it over, a lockfile that holds it still fetches it, and the version stays taken. There is no way to take a yank back.
- `serve` answers on 127.0.0.1, on port 8787 unless `--port` names another, and prints the `[registries.default]` table for a consumer's `Loom.toml`. A new publication shows without a restart. The server holds the registry it has read, so what it publishes or yanks itself does not rebuild the registry from the whole journal. It reads the journal afresh after a command changes the directory, after a new root and in a new signing period.

`init DIR --kms RING` makes a registry whose daily keys are in the Google Cloud KMS key ring `RING`, `projects/P/locations/L/keyRings/R`, in place of the test seeds. The ring holds a signing key for each of `loom-metadata`, `loom-package`, `loom-countersign` and `loom-log`, each used at version 1: an ECDSA P-256 key with SHA-256 for `loom-metadata`, and Ed25519 keys for the others. The tool reaches them through `gcloud`, the one `VESPER_GCLOUD` names or the one on `PATH`, signed in as an account that may sign with the keys and read their public halves. It keeps what Cloud KMS gives in `DIR/kms`, so rebuilding the registry from its journal asks for nothing again. Keep that directory with the registry: an ECDSA signature differs each time it is made, so without it a rebuild serves other bytes under the same metadata versions. Without `--public-url` the root and witness keys are still the test ones, so such a registry is for testing too.

The commands above change the directory itself and ask for no token. The tool runs on Linux and macOS and takes one request or command at a time. Only Linux can confine the compiler, so publishing elsewhere needs `--unconfined`. It refuses a release whose interface the compiler cannot export.

### Publishing through the server

A served registry also takes uploads and yanks from accounts that hold a package:

```sh
loom-local grant /tmp/registry alice @scope/name
loom-local serve /tmp/registry &
export VESPER_ID_TOKEN="$(loom-local login alice)"
loom-local upload http://127.0.0.1:8787 path/to/package
loom-local yank http://127.0.0.1:8787 @scope/name 1.0.0 "a bad build"
```

- `grant` lets an account publish and yank one package. It writes a line to the `accounts` file in the directory.
- `login` prints an identity token for an account, good for 10 minutes, signed by the test identity provider. It asks for no password.
- `upload` packs a package directory and publishes it through the server, which holds it to the same checks as `publish`.
- `yank` with a URL withdraws a release and keeps the reason beside the journal entry.

Both `upload` and `yank` make a key for the one run. They exchange the identity token for a capability token that allows one action on one package for 15 minutes and is bound to the key ([RFC 9449](https://www.rfc-editor.org/rfc/rfc9449) DPoP), and prove possession of the key on every request. A yank also carries its reason as a statement signed with the key. The clients speak to an `https` URL, verifying the server against the system's root certificates, or to a test registry at `http://127.0.0.1`.

| Endpoint | Does |
| --- | --- |
| `POST /v1/auth/oidc/exchange` | Gives a capability token for an identity token |
| `POST /v1/auth/oidc/whoami` | Names the account of an identity token |
| `POST /v1/publish/begin` | Opens an upload |
| `PUT /v1/publish/upload/:id` | Takes the archive |
| `POST /v1/publish/commit` | Publishes it: 201, 409 for a taken version, 422 for a refused release |
| `POST /v1/packages/@scope/name/version/yank` | Yanks a release |
| `POST /v1/packages/@scope/name/owners` | Lists the accounts that hold a package, after adding or removing one |

The server refuses a proof it has taken before. It remembers each proof that came with a good token for as long as the proof could be taken, and forgets them when it stops.

An account keeps four uploads open: beginning a fifth gives up the oldest. A `Loom.toml` may be 64 KiB and the archives of one package 512 MiB together, and an upload may not hold files under `.vesper/`, `packages/vesper-std/` or `share/vesper/std/`. The journal keeps who published or yanked each release as their identity token named them: for GitHub, the repository and owner ids, the workflow, the commit and the run.

### Signing in from GitHub Actions

With `--github-keys`, and on a public registry always, the server takes [GitHub Actions identity tokens](https://docs.github.com/en/actions/concepts/security/openid-connect) in place of the test provider's, which it then refuses:

```sh
loom-local grant /tmp/registry owner/repository @scope/name
loom-local serve /tmp/registry --github-keys github-keys.json
```

`--github-keys` names a file or a URL that holds GitHub's key set. A public registry reads the one GitHub publishes, at `https://token.actions.githubusercontent.com/.well-known/jwks`, unless the option names another. The server reads the set at start, and does not start without a usable key. It reads the set again after an hour, and when no key of it signed a token, at most once a minute. A set that no read has replaced for a day is not trusted: exchanges answer 503.

The account a token signs in is the repository its workflow runs in, written `owner/repository`, so `grant` names that. The workflow needs the `id-token: write` permission, asks GitHub for a token with the registry's audience, and passes it to `loom-local upload` or `yank` in `VESPER_ID_TOKEN`. The [registry commands](#registry-commands) ask for the token themselves. The audience is a public registry's URL, such as `https://registry.example.org`, and `vesper-local-registry` on a test registry.

A token is taken when its RS256 signature verifies under a key in the set, its issuer and audience match and it is within its lifetime.

A grant is not enough on its own. A workflow may act on `@scope/name` only if the scope is its repository owner's GitHub name, ignoring case, so only workflows of GitHub's `acme` reach `@acme/...`. The first time it gives a capability token for a scope, the server writes the owner's numeric id to the `scopes` file in the directory, and from then on refuses an account of that name with another id. It also refuses a new scope that differs from a recorded one, or from `std`, only by case, `-`, `_` or the lookalikes `0 1 3 4 5 7` for `o l e a s t`. Names without a scope are refused. A GitHub name that starts with a digit has no scope it can use, because a scope starts with a letter.

## Registry commands

`vesper publish --registry`, `vesper add`, `vesper login`, `vesper yank` and `vesper owner` are what a package's users and authors run against a registry. `vesper-registry`, built from `packages/vesper-tool-registry` with the same libraries as `loom-local`, serves them from beside `vesper` or from `PATH`. It runs on Linux and macOS.

```sh
vesper publish path/to/package --registry default
vesper add @scope/name --effects Alloc
vesper login
vesper yank @scope/name@1.0.0 --reason "a bad build"
vesper owner add @scope/name owner/repository
```

`add @scope/name[@REQUIREMENT]` takes the registry from the `[registries]` table of `Loom.toml`, verifies what it serves as `vesper fetch` does, picks the newest release that meets the requirement and writes it into `[dependencies]`. Without a requirement it writes `^` and that version. `--effects` lists the capabilities granted to the dependency and `--features` the features requested. A release that asks for a capability that was not granted is refused and nothing is written, as is a grant outside the package's own `capability_ceiling`. A package forbids unsafe FFI unless its manifest says `forbid_unsafe_ffi = false`, and one that does takes neither a release that asks for foreign code nor one that turns the ban off. `--registry` names a registry, `--manifest` the file to edit and `--state` the registry state directory, `~/.vesper/registry` otherwise.

`publish`, `login`, `yank` and `owner` send requests to the registry's `api_url`, taken from `--url` or from `Loom.toml`:

- `publish PACKAGE_DIR` sends the package's `.vpkg` archive to the registry named by `--registry` or `--url`. `--registry NAME` reads the `[registries]` table of the package's own `Loom.toml`, or of the file `--manifest` names. The registry runs its own checks; none of the local release gates run.
- `login` checks that the registry accepts this job's identity and prints the account.
- `yank` withdraws a release. It requires a reason.
- `owner list`, `owner add` and `owner remove` show and change the accounts that may publish and yank a package. A package keeps at least one owner, and where the registry takes GitHub's tokens, an owner is a repository of the account that has the scope.

A registry signs in GitHub Actions workflows. In a job with `permissions: id-token: write` the commands ask the runner for an identity token for the registry's audience; `VESPER_ID_TOKEN` gives a token that is already at hand, such as one from a test registry. Nothing is stored. Anywhere else the commands say that they cannot sign in, and why.

## A public registry

A public registry is known by an `https` URL. Its daily keys are in a Cloud KMS key ring, its root key is kept on another machine, it has a witness key of its own, it takes GitHub Actions tokens alone, and it runs the compiler only confined. [`deploy/registry`](../deploy/registry/README.md) sets up a server for one.

`@vesper/loom-root` builds `vesper-loom-root`, which holds the offline half. Make the root key once, on the machine that keeps it:

```sh
vesper build packages/vesper-loom-root -o vesper-loom-root --link-search <crypto> --link-search <warp-keys>
vesper-loom-root key root.key
```

On the server, write what the root is signed over, carry that file to the machine with the key, sign, carry the root back, and make the registry:

```sh
loom-local root-request /var/lib/registry --kms RING              # server: writes root.request
vesper-loom-root sign root.key root.request root.json 2036-01-01T00:00:00Z   # offline
loom-local init /var/lib/registry --kms RING --root root.json --public-url https://registry.example.org
```

A public registry's metadata expires, so that an old copy of it stops being taken: `timestamp.json` is good for a day and the other documents for a week. `serve` signs them again as it runs, the timestamp each hour and the rest each day, each time with higher version numbers. A server that is down for more than a day serves metadata that clients refuse until it runs again. The root's expiry is the date `sign` was given.

`root.request` is the public half of the `loom-metadata` key and `root.json` is served to every client, so neither is secret. `root.key` is: whoever holds it can replace every key of the registry, and a root cannot be rotated, so a lost key or an expired root means a new registry that clients pin anew. `init` refuses a root that its own root key did not sign, that has expired, that trusts the test root key, or that does not name the ring's `loom-metadata` key.

`init` writes the witness key to `DIR/witness-key`, readable by its owner alone; keep it with the registry. `serve` listens on 127.0.0.1 and takes plain HTTP, one request at a time, so a web server that answers the public URL and ends TLS stands in front of it: it passes `POST` and `PUT` on and may serve `GET` from `DIR/public/` itself. That web server reads a request whole before passing it on, so it has to bound the size of a request, the time a client may take to send one and the connections one address may hold, as [`deploy/registry`](../deploy/registry/README.md#limits) does. A proof names the request under the public URL, so clients must use that URL. `publish`, `yank` and `grant` work on the directory as they do for a test registry.

## Running a program confined

```sh
vesper-confine [--read PATH]... [--write PATH]... [--env NAME]... [--cpu SECONDS] -- PROGRAM [ARG]...
```

`vesper-confine` (`@vesper/tool-confine`) runs a program on input that a stranger wrote. The program and every process it starts can read and run only what is under the `--read` paths, change only what is under the `--write` paths, open no socket, reach into no other process and see only the environment variables that `--env` names. They change no file's mode, owner, times or extended attributes, not even under a `--write` path. Of the files and sockets that `vesper-confine` was started with, they inherit only standard input, output and error. `--cpu` bounds the processor time of each process. `PROGRAM` is a path. If the program cannot be confined or started, the command exits with 125 and runs nothing.

It needs Linux with Landlock on x86-64 or AArch64. It does not bound memory or the number of processes, the program shares the host's kernel, and signals stay inside the confinement only on Linux 6.12 and later.

### Under gVisor

`vesper-gvisor` (`@vesper/tool-gvisor`) takes the same command line and runs the program inside [gVisor](https://gvisor.dev/), whose kernel, not the host's, answers its system calls. The program sees an empty file system holding only the `--read` and `--write` paths, has no network but a loopback of its own and gets only the `--env` variables. `runsc` inherits standard input, output and error and no other open file or socket. Paths under `/proc`, `/sys` and `/dev` are the sandbox's own. It does not bound memory or the number of processes.

```sh
vesper build packages/vesper-tool-gvisor -o vesper-gvisor
export VESPER_RUNSC=/path/to/runsc VESPER_CONFINE="$PWD/vesper-gvisor"
loom-local publish /tmp/registry path/to/package
```

It needs Linux and [`runsc`](https://gvisor.dev/docs/user_guide/install/), found through `VESPER_RUNSC` or in `/usr/local/bin` or `/usr/bin`. It runs `runsc` rootless with the `systrap` platform, so it needs no virtualisation; an unprivileged user needs user namespaces and `XDG_RUNTIME_DIR`. `loom-local` uses it for the compiler when `VESPER_CONFINE` names it.

## Checking SQL against migrations

Declare the inputs to `@sql` in the package that owns the query. The
[orders example](../examples/quarry-sql/Loom.toml) depends on `@vesper/sql`
and checks its root module against one migration.

```toml
[sql]
migrations = ["migrations/001_orders.sql"]
macro_emits_effects = []
```

List paths explicitly. For calls in other modules, add a `sources` array
such as `sources = ["src/read.ves", "src/reports.ves"]` in the same table.
The compiler snapshots the declared inputs and runs the Quarry component
in Loom's fuel-metered sandbox. Each package has its own catalog, including
when a library supplies a query to a program.

```console
vesper check examples/quarry-sql
vesper forge sql examples/quarry-sql
vesper run examples/quarry-sql
```

`forge sql` writes expanded Vesper to standard output. With several query
modules, pass a package-relative source path as the last argument. The
[SQL guide](../packages/vesper-sql/README.md) covers bind types, nullable
join results, tiled output, and querying a Quarry store snapshot.

## Generating protocol modules

`vesper check DIR`, a native `vesper build DIR -o PROGRAM`, `vesper run DIR`,
`vesper test DIR` and `vesper lint DIR` run the root package's `[[codegen]]`
steps before resolving imports of the generated modules. The package declares
which generator it needs. The build host supplies the locked version and the
admitted component. Packages without steps need no build context.

`vesper test` and `vesper lint` run the steps only for the package directory,
not for a file inside it. `vesper lint` reports on the authored files and leaves
out the generated modules. `vesper lint --fix` repairs the authored files the same
way and never writes a generated module. `--isolated` runs no steps. `vesper
lint` with no path runs them when the current directory is the package
directory.

### Declare the inputs and the generated module

For the [ledger schema](../tests/fixtures/loom-protocol-codegen/schemas/ledger.proto)
in `schemas/ledger.proto`, add the following tables to the application's `Loom.toml`.
Set `capability_ceiling = ["Alloc"]` under `[package]` and include
`@vesper-codegen/core` from `packages/vesper-schema-codegen` in the ordinary
`[dependencies]`. The generated codecs use its wire helpers. The generator itself
belongs only to the build graph.

```toml
[build-dependencies]
"@vesper-codegen/protobuf" = { version = "^0.1", wasm_step = true }

[[codegen]]
name = "rpc"
plugin = "@vesper-codegen/protobuf"
entry = "compile-proto"
mount_module = "gen::rpc"
inputs = [{ host = "schemas", guest = "/in/schema" }]
sources = ["/in/schema/ledger.proto"]
fuel_limit = 50000000
max_output_bytes = 65536
emits_effects = ["Alloc"]
options = { profile = "explicit-presence/1", emit = "types,chorus-client" }
```

The application can distinguish an explicitly supplied `false` from a missing
field. This `src/lib.ves` returns 42.

```vesper
use self::gen::rpc::Proto_ptest_prpc_pRequest;

pub fn main() -> u64 {
    let request = Proto_ptest_prpc_pRequest { field_value: Option::Some(false) };
    if request.field_value == Option::Some(false) { 42 } else { 0 }
}
```

The compiler mounts the guest's `mod.ves` in memory, validates any `mod.ves.map`
and rejects a conflict with an authored module or another step. It leaves
`src/` untouched.

### Supply the build context

Set `VESPER_LOOM_BUILD_CONTEXT` in the build environment to the absolute path of
a host-controlled TOML file. This file selects an executable and a writable
cache, so keep it outside the project and trust its author. Paths use absolute
POSIX syntax. Keep the cache separate from all input mounts. The runner links
the Wasmtime C API and needs its shared library on the loader's search path.
Build the runner from the repository root with the library directory for
your installation.

```sh
vesper build packages/vesper-loom-step --link-search /opt/wasmtime/lib -o /opt/build/bin/vesper-loom-step
```

For the ledger example, the context contains one release.

```toml
build_lock = "/opt/build/generators.lock"
runner = "/opt/build/bin/vesper-loom-step"
cache = "/var/cache/loom/service"

[[release]]
name = "@vesper-codegen/protobuf"
version = "0.1.0"
component = "/opt/build/components/protobuf.wasm"
artifact = "<full artifact blob ID>"
```

Use the full ID printed by
`vesper cas put-blob /opt/build/components/protobuf.wasm --domain artifact --store /var/cache/loom/service`
for `artifact`. The ID checks the exact component bytes. The host is responsible
for deciding which releases to admit. The separate build lock is a Loom
[solution](#offline-resolution) whose roots include each generator's name and
requirement. A minimal lock for this example contains one selected package.

```json
{
  "schema_version": 1,
  "roots": [{"name": "@vesper-codegen/protobuf", "version": "^0.1"}],
  "packages": [{"manifest": {"package": {
    "name": "@vesper-codegen/protobuf", "version": "0.1.0", "edition": "2026"
  }}}]
}
```

The scheduler verifies every request before starting the first guest. It invokes
`vesper-loom-step run --cache DIR --request FILE --out DIR` in a private workspace.
The runner snapshots each mounted directory twice and requires matching source
trees. On a cache miss the guest reads private copies with networking denied.
The cache key covers the component, invocation, guest mount names, source trees,
options, determinism settings, sandbox limits, and the runner and library bytes.
On Linux, Loom reads the executable mappings from `/proc/self/maps`. If the host
cannot measure the mapped files, the runner executes the step without reading
or publishing a cached result. On a hit the runner verifies the stored tree
and rechecks output limits.

### Check the result

The compiler checks every generated declaration on both fresh runs and cache
hits. Each step's `emits_effects` must fit the package ceiling. Heap growth needs
`Alloc` in both lists, even for a function with no written effect row or one
that calls a handwritten helper. An explicit `eff []` still forbids allocation.
Foreign effects, script headers, unsafe foreign blocks and private prelude
cells remain prohibited. Raw `Shared` handoffs need `SyncRaw` in both lists.

Run `aspect acceptance test-loom-protocol-codegen` for a complete build with
Protobuf, OpenAPI and AsyncAPI. The [acceptance task](../.aspect/loom-protocol-acceptance.axl)
builds the components, prepares their lock and context, checks the package,
and runs the [application](../tests/fixtures/loom-protocol-codegen/consumer.ves).
It expects exit status 42. It also tests rejected grants, changed inputs,
invalid locks and outputs that collide with authored modules.

## Offline resolution

```sh
vesper resolve examples/loom/Loom.toml --catalog examples/loom/catalog.json -o /tmp/Loom.lock --json
```

The catalog supplies local manifest/version metadata; the command selects concrete versions and validates the returned solution with `@vesper/loom-calculus`. No registry queries, downloads, builds, macros or package code execute. The root manifest defaults to `Loom.toml`; `--catalog` is required. `--features a,b` requests root features and `--max-decisions N` bounds search. Only `-o` writes a lockfile; otherwise the command reports its result without writing one.

Successful JSON output is `{"status":"resolved","solution":...}`. Solver errors use `{"status":"error","error":...}` and exit nonzero. Search-budget exhaustion is distinct from an unsatisfiable graph. File/argument parsing errors are reported on stderr. The output lockfile is a schema-versioned exact `Solution` snapshot containing manifests, selected features and system versions. It is not a signed registry lockfile or a trusted artifact derivation.

Lockfiles are written via a temporary file and atomic replacement after successful resolution and serialization. Staging names have a fixed short prefix independent of the destination filename, so a valid maximum-length output name remains usable. A resolution or temporary-write failure leaves an existing lockfile intact. As with the standalone calculus, capability checks validate declared metadata, not actual compiler-body authority. Package-qualified authority analysis and provenance verification remain separate integration gates. Unsupported optimization/attestation/vetting policies fail closed rather than being reported as enforced.

The resolver uses bounded deterministic backtracking. It goes back one choice at a time, so when a search uses up its budget it searches once more with the same budget, choosing the dependency with the fewest matching versions first. The second search can select other versions than an unbounded first one. A budget error names the package of the last conflict. The resolver has no CDCL or Max-SMT engine, no performance targets and no external trust services.

## Read-only locked resolution

After creating a solution snapshot with `resolve -o`, check it without resolving again:

```sh
vesper resolve examples/loom/Loom.toml --catalog examples/loom/catalog.json --locked --lockfile /tmp/Loom.lock --json
```

`--locked` reads `Loom.lock` in the current working directory by default; `--lockfile` chooses another input path. It never writes or replaces the snapshot, and a missing snapshot is an error. It cannot be combined with `-o` or `--max-decisions`, and `--lockfile` requires `--locked`.

Validation checks the current root manifest and requested features, every selected manifest's exact metadata against the local catalog, native versions, and the complete dependency/capability graph. It recomputes the reachable feature closure from the request rather than trusting features embedded in the snapshot. Extra roots, unused packages/native selections and injected features are rejected. A valid older selection remains pinned when the catalog gains newer versions; no search is performed.

Successful JSON output is `{"status":"locked","solution":...}`. Invalid or stale snapshots return an error with kind `locked_mismatch`, distinct from a failed search's `unsatisfiable`. Invalid catalog/manifest inputs and unsupported policy remain `invalid_input` and `unsupported_policy`. Structured validation errors use the existing `{"status":"error","error":...}` envelope with zero search decisions. Argument, file and JSON parsing errors go to stderr. Failed validation leaves all files untouched.

Locked validation checks consistency with supplied local metadata. It does not authenticate that metadata, verify package source bytes, audit compiler authority, execute builds or establish provenance. The snapshot format is the experimental exact `Solution` DTO described above.

## Guarding declared permissions during resolution

```sh
vesper resolve examples/loom/Loom.toml --catalog examples/loom/catalog.json \
  --baseline /tmp/Loom.lock -o /tmp/Loom.lock --json
```

`--baseline` is an opt-in guard on a fresh resolution. The existing snapshot is read and validated first; the candidate is resolved normally, then compared before any output is written. Both graphs must have the same nonempty root identities. Successful guarded JSON includes `upgrade` alongside `status: "resolved"` and `solution`; ordinary resolution without the flag is unchanged. `--baseline` cannot be combined with `--locked`.

The guard rejects added required capabilities, widened package/dependency ceilings and relaxing `forbid_unsafe_ffi`, including grants on edges whose current target is pure. It compares each reachable package, so moving `Net` from one dependency to another is detected even if the root's total remains unchanged. Typed capability identities are compared exactly. Reductions and new pure dependencies are allowed; native-version changes alone do not count as authority changes. Unreachable selections do not grant authority, but both entire snapshots must still pass structural validation.

A rejected comparison exits nonzero, returns `capability_escalation` or `upgrade_mismatch` plus the structured upgrade report in JSON mode, and preserves existing output bytes. Invalid baseline graphs produce `invalid_baseline`; file/JSON parsing errors use stderr. The guard checks the proposed result rather than searching for an older alternative. It has no override flag.

This checks declared local metadata, not compiler-body authority, interface SemVer, source provenance, version progression or binary ABI. A caller-supplied baseline is not authenticated. The command performs no builds, package code or tests; it is not an automatic update or publish policy.

## Inspecting the package graph

```sh
vesper graph /tmp/Loom.lock
vesper graph /tmp/Loom.lock --package @example/math --invert --json
vesper graph /tmp/Loom.lock --dot > /tmp/loom.dot
```

`graph` reads `Loom.lock` by default and validates the entire snapshot before displaying it. No catalog, source compiler, search or build execution is involved. Use `resolve --locked` first when you need to check that the snapshot still agrees with a current manifest/catalog.

The default view includes all reachable packages and native requirements. `--package @org/name` follows that package's dependency closure; adding `--invert` follows its dependents instead. Cycles terminate and shared dependencies appear once. Native requirements of the displayed packages remain visible. Unknown or unreachable focus packages are errors. Unreachable package/native selections in an otherwise valid snapshot are reported separately and excluded from the graph.

Text output shows versions, features, declared ceilings, required capabilities and dependency constraints. Required capabilities are the calculus's conservative union of declared metadata across the complete reachable graph; filtering the view does not recalculate them over a smaller subgraph. They are not an audit of compiler-body authority.

`--json` emits a schema-versioned report with `status: "graph"`, `basis: "declared_metadata"`, the direction/focus, original snapshot roots, visible package/native nodes and edges, and unused selection lists. Dependency records retain their original `dependent`/`dependency` identities in both directions. `--dot` emits deterministic Graphviz DOT with distinct Vesper/native node identities; `--invert` reverses its arrows. The two output flags are mutually exclusive.

Invalid snapshots and unknown focus packages produce nonzero exits with structured errors in JSON mode. Arguments, file reads and JSON parsing errors use stderr. No output files are created or rewritten by this command; use shell redirection to save its output. Report schema 1 is an inspection format, not an interface fingerprint, authenticated SBOM or provenance certificate. Graph inspection does not enforce resolver trust or optimization policy.

## CycloneDX inventory export

```sh
vesper sbom /tmp/Loom.lock > /tmp/vesper-bom.json
```

`sbom` emits CycloneDX 1.6 JSON by default; its input defaults to `Loom.lock`. It validates the complete snapshot before producing any output and includes only reachable Vesper/native components and their direct dependencies. Shared dependencies appear once, cycles remain graph edges, and every dependency reference resolves to an emitted component. Valid unused selections are disclosed in metadata properties.

Deterministic generic Package URLs preserve Vesper namespaces, reserved `std/*` identities, native identity domains and SemVer build metadata. The document records active features, declared/required capability metadata, edge budgets, FFI policy and native requirements as namespaced properties. Free-form license text is preserved without claiming SPDX-expression validation. No random UUID, timestamp, fabricated source hash or installed-system inventory is added.

This is a standard-format inventory of supplied declarations, not an authenticated source SBOM, CVE scan, ABI check or compiler authority audit. Native identities still use the local catalog's SemVer model, not Debian/RPM versions. Generation performs no network calls, builds, code execution or file writes. Invalid snapshots, malformed JSON and option errors exit nonzero on stderr without a partial BOM. Use `resolve --locked` beforehand to check current manifest/catalog consistency.

Interface schema version 1 uses language-semantics version 2 for checked integer arithmetic (`vesper.arith.checked/1`). An export with language-semantics version 1 (wrapping arithmetic) compares as Unknown, even against another such export. Changing the version field does not change its semantics; export the source again.
