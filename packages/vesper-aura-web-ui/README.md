# `@vesper/aura-web-ui`

Accessible, dual-target component library built on `@vesper/aura-web` (manuscript Chapter 40, §40.7–§40.11). Every component renders both streaming `O(K)` resumable server-side HTML (`SsrTreeBuilder` + `\u003c`-escaped JSON resume sidecars) and incremental binary `AWB1` WebAssembly DOM batches (`WebDomSession`).

## Modules

- `tokens.ves`: Perceptual Dawn and Dusk neutral ramps, 4-pixel spatial rhythm, nested corner-radius math (`nested_radius`), and WCAG 2.2 AA contrast verification (`palette_is_wcag_aa_compliant`).
- `primitives.ves`: `mount_app_shell` / `ssr_app_shell`, `mount_surface_card`, `mount_badge` / `ssr_badge`, `mount_kpi_stat` / `ssr_kpi_stat`, and accessible `mount_meter_bar` (`role="progressbar"`).
- `controls.ves`: `mount_button` / `ssr_button`, paired `<label>` + controlled caret-preserving `mount_text_field` / `ssr_text_field`, `mount_switch` (`role="switch"`), `mount_segmented_control`, and `mount_tabs` (`role="tablist"`, `aria-controls`).
- `collections.ves`: Dense 36-pixel `mount_sidebar_nav`, Patience-LIS minimal-move `mount_data_table` / `reorder_data_table_rows`, `mount_alert_banner`, and focus-restoring `mount_modal_dialog` (`OP_FOCUS_NODE`).
