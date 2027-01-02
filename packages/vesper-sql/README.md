# Tiled SQL queries

`@sql` checks a SQL literal against local migrations and generates an
operator for a region-backed `TiledSeq`. The compiler runs the checker
offline. At execution time a query can use a `BufferPool` snapshot of
Quarry PAX leaves or borrow columns that the application already decoded.

Run the [small example](../../examples/quarry-sql/src/main.ves) from the
repository root with a shipped compiler.

```console
vesper check examples/quarry-sql
vesper run examples/quarry-sql
vesper test examples/quarry-sql
vesper forge sql examples/quarry-sql
```

The program returns zero when it finds the two orders worth at least 1,000
cents for tenant 7. Their sum is 2,250 cents. Change the threshold in
`main.ves` to filter different rows. Change the type of `total_cents` in
[the migration](../../examples/quarry-sql/migrations/001_orders.sql) to
see the bind type diagnostic.

`vesper check examples/quarry-sql --json` reports a failed query at
the original `@sql` token. If the Vesper checker rejects a generated
operation, its diagnostic covers the query expression or its enclosing
`let` binding. Errors in surrounding code retain their original byte
offsets, even after a multiline query. DDL errors identify the migration
file and its one-based position in the byte-sorted input list. For example, a
second `CREATE TABLE orders` in the first migration reports
`@sql migration #1 migrations/001_orders.sql: duplicate table orders`.

The [orders test](../vesper-quarry-sql-probe/data/orders.ves.in) includes
the column buffers, the tenant capability and a call guarded by
`Isa::supported[Baseline128]()`. The query spans two full tiles and a tail.
The [pinned example](../vesper-quarry-sql-probe/data/pages.ves.in) runs
the same query over sealed 16 KiB pages. It includes the manuscript's
`fetch_org_revenue` function, cross-page versions, a full 1,024-row
reservation and errors on the last page.

## Declare the inputs

A package next to `packages/vesper-sql` can use this `Loom.toml` fragment.

```toml
[dependencies]
"@vesper/sql" = { version = "^0.1", path = "../vesper-sql" }

[sql]
migrations = ["migrations/001_orders.sql"]
sources = ["src/main.ves"]
macro_emits_effects = []
```

Adjust the dependency path to the location of the runtime. List each SQL
file explicitly. The compiler sorts paths by bytes and rejects duplicates,
links, absolute paths, parent components and undeclared settings. Migration
names have the form `migrations/<name>.sql` where the stem contains ASCII
letters, digits, hyphens or underscores. Unlisted migrations have no effect.
The optional `sources` list names modules under `src/` that contain calls.
It defaults to `src/lib.ves` if present and `src/main.ves` otherwise.
Each listed module must contain a call. `macro_emits_effects` defaults to
the empty row and cannot grant capabilities. For a package with several
sources, `vesper forge sql PACKAGE src/orders.ves` checks all of them and
prints the expansion of the selected file.

For example, [`001_orders.sql`](../vesper-quarry-sql-probe/data/migrations/001_orders.sql)
defines the types and nullability of all five columns.

```sql
CREATE TABLE orders (
    order_id U64 NOT NULL,
    org_id U64 NOT NULL,
    total_cents I64 NOT NULL,
    created_epoch_s U64 NOT NULL,
    customer_ref TEXT NOT NULL
);
```

## Query a snapshot

For a Quarry `Store`, add `@vesper/sql-store` and `@vesper/sql-pax` to
the caller's dependencies. Use the store adapter before entering the
query region. Only this setup step needs the store's `Ffi[QuarryOs]`.

```vesper
let pool = @vesper/sql-store::from_table(inout store, in "orders")?;
let (result, pool) = query(sink pool);
```

For joins, `from_store(inout store, in names.as_slice())` takes a list
of table names as strings. It reads the catalog and walks the selected
B+Trees at a single visible timestamp. The owned snapshot excludes
buffered writes and commits awaiting durability. A later commit, flush or
store close leaves it intact. See the [store example](../vesper-quarry-sql-probe/data/store.ves.in)
and its [query module](../vesper-quarry-sql-probe/data/store_query.ves.in).
The acceptance test exercises the same query on a simulated device and
a file-backed store. It checkpoints the store, releases its lock, reopens
the database and reads the recovered snapshot after closing the files.
Both devices return 11 rows totaling 220 cents before the change and 10
rows totaling 710 cents after the flush.

### Supply pages directly

Add `"@vesper/sql-pax" = { version = "^0.1", path = "../vesper-sql-pax" }`
under `[dependencies]` to read Quarry pages. Use
`@vesper/sql-pax::snapshot(timestamp)` to create an in-memory snapshot.
Call `begin_table` with the table name and a comma-separated list of
column names in physical order, then `add_leaf` for each page of that
table in key order. For example, the orders schema uses
`"order_id,org_id,total_cents,created_epoch_s,customer_ref"`. The page
header carries type tags. The table binding supplies the names.

Page admission checks the directory, key order, offsets, heap ranges,
type tags and scalar encodings. A row's first version at or before the
snapshot timestamp determines its visibility. A tombstone hides older
versions even if they are on the next leaf. The caller supplies complete
leaf runs for the desired tables, including versions needed for that
snapshot. The provider does not open files or acquire transaction locks.

Declare `BufferPool` in the query function's effect row to use this path
for every relation. A call to `with_buffer_pool` returns both the result
and the snapshot, which can serve another query.

```vesper
use @vesper/sql-pax::{BufferPool, Snapshot, with_buffer_pool};

fn query(sink pool: Snapshot) -> (Result[(i64, u32), DbError], Snapshot) {
    with_buffer_pool(sink pool, || {
        if Isa::supported[Baseline128]() {
            handle Fail[DbError] in {
                fetch_org_revenue[Baseline128](OrgReadCap { org_id: 7 }, 10)
            } with {
                return value => value,
                raise(err, _) => Result::Err(err),
            }
        } else {
            Result::Err(DbError::SqlUnsupportedIsa)
        }
    })
}
```

The generated operator checks names and type tags against the catalog.
It acquires one linear `PagePin[SharedPin]` at a time and checks CRC32C
before reading values. It releases each pin on success and failure.
For one table the region holds just the referenced columns of one leaf,
sized for the largest visible leaf in the run. Each pass pins a page
once and releases it before filtering that page in 16-row tiles. The
first pass checks the inputs and counts matches before a write can
occur. If the result is nonempty and fits, a second pass over the
immutable snapshot materializes the matches.
A [join over two tables](../vesper-quarry-sql-probe/data/paxjoins.ves.in)
stages the referenced columns in the region so it can revisit both sides.
Allow space for those columns, masks and join state in addition to the
destination. Frame installation and indexing take place outside the query.
`pin_count` and `fix_count` expose the outstanding and cumulative counts.

## Query a decoded page

```vesper
use @vesper/sql::{DbError, InlineStr};

struct Orders {
    order_id: ChunkSeq[u64],
    org_id: ChunkSeq[u64],
    total_cents: ChunkSeq[i64],
    created_epoch_s: ChunkSeq[u64],
    customer_ref: ChunkSeq[InlineStr],
}

copy struct OrgReadCap {
    org_id: u64,
}

tiled(16) copy struct TenantOrderSummary {
    hot order_id: u64,
    hot org_id: u64,
    hot total_cents: i64,
    hot created_epoch_s: u64,
    cold customer_ref: InlineStr[32],
}

fn fetch_org_revenue[P: IsaProfile](
    in orders: Orders,
    org_grant: OrgReadCap,
    min_cents: i64,
) -> Result[(i64, u64), DbError] eff [Isa[P]] {
    Region::scoped(128 .kib(), |cap q_arena| {
        let mut rows = TiledSeq::with_region[TenantOrderSummary](in q_arena, 1024);
        let sum = @sql(r#"SELECT order_id, org_id, total_cents, created_epoch_s, customer_ref
                          FROM orders
                          WHERE org_id = :org_grant.org_id AND total_cents >= :min_cents"#)
            .fetch_into_tiles[P](in q_arena, inout rows)?;
        Result::Ok((sum, rows.len()))
    })
}
```

Without the `BufferPool` effect a table name refers to the caller's
decoded PAX columns. The field names are the lower-case SQL column names.
The operator borrows the referenced `ChunkSeq` buffers and checks that
they have equal length. It reads just one column length for a constant
projection. Supplying the page, selecting the transaction snapshot and
releasing any page pins belong to the caller. The macro opens no database
and holds no page pins on this path.

A bind is a lexical place such as `:min_cents` or `:auth.grant.org_id`.
Declare its type on the function parameter, local or module constant.
The checker also infers the type of a typed literal or the `i64` value
from an [earlier fetch](../vesper-quarry-sql-probe/data/bounds.ves.in)
ending in `?`. Declare projected records and the output row in the same
module as the call. Repeated occurrences share a typed capture. Use the
exact case of the Vesper name each time. For example, a parameter named
`minCents` is written `:minCents`. Mixing `:minCents` and `:mincents` in a
query fails because SQL would treat them as the same parameter.
The SQL lexer distinguishes a bind from text inside a quoted SQL literal.
Use Vesper's raw identifiers for names that are keywords. For example,
`:if` reads a parameter named `r#if` and `AS match` writes a field
named `r#match`.

| SQL | Column element and output field |
| --- | --- |
| `U64` | `u64` |
| `I64`, `BIGINT` | `i64` |
| `F64`, `DOUBLE` | finite `f64` |
| `BOOL`, `BOOLEAN` | `bool` |
| `TEXT` | `InlineStr` from `sql_text(in value)` |
| `BYTES`, `BLOB` | `InlineBytes` from `sql_bytes(in bytes)` |

Wrap nullable values in `Option`. The inline constructors return `None`
when the payload exceeds 32 bytes. The checked row and bind declarations
also accept `InlineStr[32]` and `InlineBytes[32]`. Text and byte comparisons
use byte order and length, including embedded zeroes. For raw UTF-8 input,
`validated_text(in bytes)` rejects malformed sequences and oversized values
without allocating. Read a text cell with `text.len()` and
`text.bytes().byte(index)`.

## Result and failure behavior

Use the [Quarry dialect](../vesper-quarry/README.md#grammar). The output
is a local `tiled(16) copy struct` with exactly the projected fields in
order, including aliases. Write `hot` or `cold` on each field. At least one
non-null scalar must be hot. Nullable cells, text and bytes must be cold.
An outer join adds `Option` on the side that can be missing. A `WHERE`
predicate does not remove that requirement. If a `FULL OUTER JOIN` makes
every selected column nullable, project a presence flag as well. The
[full join example](../vesper-quarry-sql-probe/data/joins.ves.in) selects
`a.order_id IS NULL AS missing_order` into `hot missing_order: bool`.
The key is non-null in the orders table, so the flag identifies a
missing order.

Allocate a mutable destination with `TiledSeq::with_region` in the fetch
arena and give it a literal or constant reservation. Keep that owner in
place for the scope. Assignments, swaps and exclusive loans to other
functions could invalidate the reservation and are rejected. Successive
fetches can append to the same destination. The method returns
`Result[i64, DbError]`. On success it appends matching rows in scan order.
A projected `i64` named `total_cents` produces the wrapping sum of its
non-null values. Other projections return the number of appended rows.
The sum of an empty input is zero. A direct `let value = @sql(...).fetch_into_tiles[...](...)?;`
in the region body returns a failure as the region's result, so a failure
does not exit across the region boundary.

`TiledSeq.len()` returns `u64`. For a region returning a
`Result[(i64, u32), DbError]` directly from the function, the success
tail `Ok((sum, rows.len()))` after that binding also accepts a `u32`
count when the literal reservation fits in `u32`. The expansion then
converts the count using that bound.

The operator checks column lengths, float values, scratch reservations,
work bounds and available output space before the first write. A failed
fetch leaves existing rows intact. `DbError` distinguishes
`SqlInvalidColumns`, `SqlNonFinite`, `SqlScratchFull`, `SqlWorkLimit` and
`SqlOutputFull`. The page provider can also return `SqlCorruptPage`,
`SqlPageUnavailable` or `SqlInlineOverflow`. The example reports
`SqlUnsupportedIsa` if its selected profile is unavailable. The region
and the initial destination reservation must themselves fit.

Numeric scan comparisons use the chosen ISA profile, masked loads and a
16-bit selection mask per tile. The operator combines non-null numeric
predicates with bitwise `AND`, `OR` and `NOT`. Nullable predicates use
SQL three-valued logic. The [join planner](../vesper-quarry-sql/src/schedule.ves)
uses `@vesper/egraph` to identify aliases of the same physical columns.
For a self-join it reads the union of the columns needed by the aliases
once, then filters each alias with an independent mask. The
[pinned self-join](../vesper-quarry-sql-probe/data/paxjoins.ves.in)
checks that both sides read a single leaf with one pin.

The planner considers legal orders of up to six adjacent inner joins
at a time. It prefers connected joins and scans with more filters.
The first scan and outer joins stay in place. A join can move only if
all bindings required by its `ON` and residual filters remain available.
The left-deep join retains row positions in region storage, applies
`ON` before null extension, then applies residual filters. Each input and
intermediate stage accepts up to 10,000 rows. A query can compare up to
1,000,000 candidate pairs. See [outer joins](../vesper-quarry-sql-probe/data/joins.ves.in),
[scalar types](../vesper-quarry-sql-probe/data/scalars.ves.in) and
[capacity checks](../vesper-quarry-sql-probe/data/bounds.ves.in).

## Build and inspect

Use `vesper check PACKAGE` on the saved package and `vesper build PACKAGE -o PROGRAM`
for a native executable. A package that uses decoded columns or an in-memory
page snapshot can also target WASI. For example, build and run the orders
query with the same compiler and a local Wasmtime installation.

```console
vesper build examples/quarry-sql --target wasm32-wasip2 -o orders.wasm
wasmtime run --invoke 'main()' orders.wasm
```

The exported `main()` returns zero when the result matches the expected
count and sum. For a Preview 3 consumer, use
`--target wasm32-wasip3` and run the component with
`wasmtime run -W stack-switching=y -W component-model-async=y -S p3 --invoke 'main()' orders.wasm`.

The native compiler runs the Forge guest during the build. The resulting
component executes the generated scan without reading the migrations.
The file-backed store adapter needs the native Quarry OS bridge.

`vesper forge sql PACKAGE` prints the expansion
when the package has a single SQL source. It writes nothing to the source
tree. A Vesper library can declare `[sql]` on its own. Programs that depend
on the library, directly or transitively, use the library's migrations for
its queries. Each package has a separate catalog. Use `forge sql` on the
package that owns the query. SQL builds cannot combine a `[[codegen]]` root
or unsaved editor overlays with expanded sources. `vesper fmt` preserves the
SQL literal. The compiler, `vesper lint` and `vesper test` use the expanded
code and report locations in the file you wrote. A diagnostic in a generated
scan points to its query. Automatic lint fixes are disabled for these
packages.

The shipped compiler locates `vesper-loom-step` and `vesper-quarry-sql.wasm`
beside its executable. A developer build can point `VESPER_SQL_TOOL_DIR` at
an absolute directory containing both. Only the trusted launcher reads
this setting. The package cannot select the component, runner or mounts.

To build the compiler and its SQL tools together, run
`bazel build //:vesper_shipped //:vesper_tools`. The executable is
`bazel-bin/shipped/vesper` on Linux. The `//:quarry_sql_guest` target uses
the native compiler's `wasm32-wasip2` backend with `--entry loom_step` and
`VESPER_WASM_SANDBOX_WIT` set to
[`sandbox.wit`](../../crates/vesper-loom-sandbox/wit/sandbox.wit).
For a bootstrap build, `//:quarry_sql_bootstrap` builds the same package
and world with the Stage 2 compiler under Wasmtime.

The [launcher](../vesper-sql-build/src/sandbox.ves) snapshots the source
and declared migrations into a private directory. It calls
`vesper-loom-step --proc-macro` with the entry `sql` and exactly two paths,
`/in/source.ves` and `/in/migrations.txt`. The three-string guest adapter
requires the `proc-macro` step kind and an empty token list. It rejects
build scripts, derive macros and extra arguments before reading any files.
Loom runs the [guest](../vesper-quarry-sql/src/guest.ves) as a fuel-metered WASI
component with read-only `/in`, a fresh `/out`, no network and no ambient
filesystem. The limits are 250 million fuel units per module, 256 KiB of
source, 128 migrations totaling at most 1 MiB, 64 KiB per migration,
64 calls per source, 1 MiB of expanded text and a 256 KiB source map
per source. Expanded text is limited to 8 MiB across the package graph.

The guest emits `expanded.ves` and `origins.bin`. The
[map validator](../vesper-sql-contract/src/origins.ves) checks that the
intervals cover both byte streams in order, end at character boundaries
and match the snapshot wherever bytes were copied. The compiler checks
the generated code in the caller's ownership and effect context. It
uses a map for diagnostics only when the file identity and expanded
bytes match.

Run `aspect acceptance test-quarry-sql` to check the installed guest,
diagnostics and executable results. The suite checks the query return
values both natively and under Wasmtime. The [mask test](../vesper-quarry-sql-probe/data/masks.ves.in)
checks all 65,536 possible selections of a 16-row tile and each tail
length, using the baseline profile and available AVX profiles.
The [join test](../vesper-quarry-sql-probe/data/oracle.ves.in)
compares every output cell to the row executor for inner, left, right
and full joins and a [chain of outer joins](../vesper-quarry-sql-probe/data/join-chain.sql).
Each query runs on 512 inputs with duplicate keys, nulls and unmatched
rows.

The suite also checks the emitted page scan as a standalone module. It
removes a release, duplicates it and makes it conditional on a valid
checksum. The ownership checker must reject each variant at the pin.

On Linux x86-64 the
[allocation probe](../vesper-quarry-sql-probe/data/allocations.ves.in)
counts calls to `malloc`, `calloc` and `realloc` in the emitted object.
Snapshot construction must exercise the counters. The scan, including
the handler and its region, must leave them unchanged on success, output
overflow and checksum failure.

On Linux, set `VESPER_SQL_AARCH64_SYSROOT=/usr/aarch64-linux-gnu` to
run the mask, join, pinned page and store tests under `qemu-aarch64`
as well. This needs `aarch64-linux-gnu-ld` and the AArch64 C runtime
and development files in the sysroot. The store test compares the data
and WAL files byte for byte across the two architectures.

## Measure the check

Run the [benchmark](../vesper-quarry-sql-probe/src/main.ves) from the
repository root. The first two commands use Wasmtime with fuel accounting
and a budget for the entire benchmark. The last two run it natively.

```console
bazel build //:quarry_sql_benchmark_wasm
wasmtime run -W fuel=25000000000 bazel-bin/quarry-sql-benchmark.wasm
vesper build packages/vesper-quarry-sql-probe --simple -o /tmp/sql-bench
/tmp/sql-bench
```

Each sample reports mean nanoseconds per check across 100 trials.
Use the median of the 11 samples after 20 warmups. Each trial
replays [one migration](../vesper-quarry-sql-probe/data/migrations/001_orders.sql)
into an empty catalog. The statement reads five columns of one table,
binds one `u64` tenant and one `i64` threshold and compares both.

- `ddl_and_plan` measures replay, bind discovery, parameter declarations,
  SQL type checking and optimization.
- `ddl_and_check` starts at the call in a tokenized Vesper module. It
  replays the DDL, decodes the literal, resolves the captures, checks
  and plans the SQL and validates the destination tile. Compare this
  measurement to the manuscript's 100 µs check target.
- `ddl_and_operator` performs the same check and emits the operator
  for that call. The module is already tokenized.
- `ddl_and_tokenize` replays the DDL and measures preparation of the
  source module, including lexing and matching delimiters. It stops
  before checking a call.
- `ddl_and_expansion` starts with source bytes and includes lexing the
  whole orders module, checking the call and writing the expansion.

Measure the installed `vesper forge sql PACKAGE` command separately for
end-to-end time, including process startup, input staging and Wasmtime
instantiation.
