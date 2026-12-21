# @vesper/shot-core

Code card rendering for `vesper-shot`, as SVG and PNG.

The SVG and PNG paths share a display list and shaped advances. Source offsets
are UTF-8 byte positions in logical order. Titles, labels and individual code
tokens each resolve their own implicit direction. Keeping those boundaries
prevents RTL strings and comments from moving adjacent code.

JetBrains Mono 2.304 is the primary face. Arabic, Hebrew, Devanagari and Thai
runs use the corresponding Noto Sans Regular faces. The renderer loads only
the faces a card uses. All five share a 1000-unit em. The SVG writer preserves
the original text and can embed the same fonts with `--embed-font`.

The shaper targets these bundled fonts and their OpenType features. It does
not implement explicit Unicode embedding and override controls or every
script in the Unicode database. The CLI reports unsupported shaping scripts.

## Data sources

The four `data/noto-sans-*.ttf.b64` files contain the unmodified TrueType
files from Debian `fonts-noto-core` version `20201225-2`, encoded as single
lines of padded base64. Their SIL Open Font License is in
`data/noto-sans-OFL.txt`. JetBrains Mono has its own license in the same
directory.

Regenerate the bidi, joining and mirroring ranges with
`aspect maintenance shot-unicode -- /path/to/unpacked/UCD` using the
[Unicode 17.0.0 database](https://www.unicode.org/Public/17.0.0/ucd/).
The data license is in `data/unicode-license.txt`.

## Regression checks

`aspect acceptance test-shot-cards` builds the Vesper fixture client and
checks glyphs, byte clusters, advances and positions. It renders each card
twice in both themes, compares complete SVG files and checks the pixels
of independently decoded PNGs at 1× and 4×. The multilingual glyph
references use HarfBuzz with kerning disabled, numeric glyph IDs and
UTF-8 clusters.

Set `VESPER_BLESS_SHOT=1` to regenerate the SVG and pixel goldens for an
intended rendering change. Update `KEY_CONTEXT` in the shot tool when the
rendering changes invalidate cached cards.

`aspect acceptance measure-shot -- transaction.vsp` reports the uncached
render time, dimensions and byte count for SVG and for PNG at 1×, 2× and
4×. It takes a file name from `tests/fixtures/shot`. The default
`wal_txn.vsp` example exercises the compiler's handling of an incomplete
snippet. When the compiler declines its query, the task reports the error
and stops without recording a timing.
