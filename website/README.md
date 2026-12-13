# Vesper documentation site

[vesper-lang.org](https://vesper-lang.org/) is a static site. The homepage introduces the language, the guides walk through small programs, and the reference publishes the Typst manuscript in HTML and PDF. Examples run locally in a web worker using the Stage 2 build of [@vesper/tour](../packages/vesper-tour).

## Build and check

Install Git LFS, [Aspect](https://github.com/aspect-build/aspect-cli/releases/tag/v2026.47.12), Wasmtime 51.0.1, Typst 0.15.1, and Node.js 22 or newer. The site has no npm dependencies.

From the repository root, run the following commands.

```sh
aspect ci fetch-stage2-seed
cd website
npm run build:wasm
npm run build
npm run check
```

Serve `website/dist/` with a static HTTP server. Use localhost or HTTPS for the clipboard API. Rerun `npm run build` after editing pages. Rebuild the Wasm module only when the compiler changes. To use a prebuilt module, set `VESPER_TOUR_WASM` to its path relative to `website/` or to an absolute path.

The [Aspect build](../.aspect/website.axl) recreates `dist/`, exports the HTML specification from [web.typ](../docs/manuscript/web.typ), and copies the published PDF, example downloads, and browser assets. The [Pages workflow](../.github/workflows/website.yml) also typesets and validates the PDF before deployment.

## Write a page

- Edit [index.html](index.html) for the introduction, shared layout, and sidebar order. Each sidebar link corresponds to an HTML fragment under [pages](pages/) except the introduction. Examples and Playground use the same layout and appear in the top navigation.
- Start a guide with one `h1` and a `p` with class `lead`. Give each `h2` a unique, stable `id` for the page outline and search results. Write links relative to the published page without a leading slash.
- Wrap listings in `<pre><code>…</code></pre>`. Add `data-file="name.ves"` to the `pre` for a named Vesper listing. Add `data-output="42"` for a runnable example whose expected value is 42. Escape HTML characters in the code.
- Add moves to [redirects.txt](redirects.txt) with the old path and destination separated by a space. Keep fragments on the destination where appropriate.

## Maintain the chapter pages

Chapters 1–12 have individual pages and a [reading guide](pages/specification.html). The build takes each title and chapter body from the same Typst export as `docs/reference.html`. It promotes section headings for the page outline and indexes the text of each section once. Cross-references to later chapters and appendices open the full edition.

Edit the [chapter introductions](pages/docs/) to help readers find a rule or follow an example. Start each introduction with a `p` of class `lead` and link to every numbered section. Use the original labels from [content.typ](../docs/manuscript/content.typ). For example, section 6.5 uses `#ch-fission-5`. Links from a chapter to a guide use a relative path such as `../effects.html`.

The tests compare each chapter with the full edition and check introduction links, search targets, the sitemap, runnable examples, and browser compiler regressions. The language and library specification lives in [docs/manuscript](../docs/manuscript/) and requires owner review for changes.

## Assets

Inter and JetBrains Mono are served locally. Their SIL Open Font License files are in [fonts](fonts/). The canonical project marks in [brand](brand/) are shared with the specification and compiler tests.
