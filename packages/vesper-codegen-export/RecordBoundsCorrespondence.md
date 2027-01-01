# Embedded ABI record length bounds

`src/record.ves::recover` first checks the header interval, then reads
the two length words and checks the resulting payload intervals before
checking the digest and copying either declaration. The two checks use
`src/record_bounds.ves` directly.

`RecordBoundsCorrespondence.lean` imports the compiler's Lean extraction
of that module. It characterizes header acceptance exactly in natural
arithmetic, and characterizes payload acceptance exactly when the
payload base is no greater than the end (established by the header
guard). Together they prove that the two nonempty half-open payload
intervals are adjacent, contained within the record, and computed
without unsigned wraparound. The specialized header theorem uses the
record V1 format's 25 magic bytes, 32 digest bytes and two 8-byte length
fields. It proves the actual offset arithmetic for both length words
and the start of the payload.

This proves bounds for the decoded length words, not the code that
decodes the words, the digest comparison, the JSON/ABI contents, symbol
coverage, artifact identity, release provenance or machine-code
correspondence. The wrapper and the magic/payload constants are reviewed
source dependencies rather than extracted here.

## Replay

Run from the repository root with the Vesper CLI and Lean 4.37.1 on PATH,
using an empty scratch directory for generated artifacts:

```sh
work=$(mktemp -d)
vesper emit packages/vesper-codegen-export/src/record_bounds.ves --emit lean \
  -o "$work/RecordBoundsExtracted.lean"
cp packages/vesper-codegen-export/RecordBoundsCorrespondence.lean "$work/"
(cd "$work" && lean -o RecordBoundsExtracted.olean RecordBoundsExtracted.lean \
  && LEAN_PATH=. lean RecordBoundsCorrespondence.lean)
vesper test packages/vesper-codegen-export --filter record
```

The proof includes concrete controls for reversed and truncated header
intervals, empty declarations, oversized or wrapping length requests,
and the highest representable end. Removing the nonzero native length
guard from the extracted source makes both the universal payload
theorem and its zero-length control fail.
