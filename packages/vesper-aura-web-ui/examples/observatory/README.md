# `@vesper-example/aura-web-observatory`

**Vesper Observatory** is a multi-view cluster consensus and write-ahead log telemetry application built on `@vesper/aura-web-ui` and `@vesper/aura-web`.

It composes `mount_app_shell`, `mount_sidebar_nav`, `mount_alert_banner`, `mount_kpi_stat`, `mount_surface_card`, controlled `mount_text_field`, `mount_segmented_control`, Patience-LIS `mount_data_table`, `mount_meter_bar`, `mount_tabs`, and focus-restoring `mount_modal_dialog` across both streaming `O(K)` resumable SSR (`render_observatory_ssr`) and incremental binary `AWB1` WebAssembly frames (`mount_observatory`, `observatory_sort_by_latency`, `observatory_set_filter_and_modal`).
