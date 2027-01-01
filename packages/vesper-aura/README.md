# @vesper/aura

Bounded keyed Aura view reconciliation and the transactional retained-backend
contract (manuscript §40.3), as a Vesper package. A view is a flat keyed tree
of `Container`, `Text`, `Button` and `Input` nodes with typed properties and
event subscriptions. The package validates it against budgets (nodes, children,
depth, properties, subscriptions, text, patches), plans a sparse patch list
against the mounted tree, and keeps widget, property-slot and subscription
identities stable across reorder and reparent. A change of kind replaces the
widget. A backend reports each change event it delivers with
`reconciler_edited`, and the next plan then writes that field's `Value` even if
the view's is unchanged.

| Module | Contents |
| --- | --- |
| `src/view.ves` | Tree decoding and validation, budgets and faults |
| `src/plan.ves` | The patch planner over the old and new trees |
| `src/session.ves` | `Reconciler`: revision, identities, close state, commit checks |
| `src/recording.ves`, `src/apply.ves` | `Recorder`, a deterministic retained backend that applies patches to widget, slot and subscription state, with injected rejection |
| `src/sim.ves` | Simulated focus order, event dispatch and the WCAG audit |
| `src/slots.ves`, `src/widgets.ves`, `src/codes.ves`, `src/util.ves` | Slot tables, widget kinds, codes shared with the native backends |
| `src/winui.ves` | The WinUI 3 projection, shown by `examples/kitchen-sink` |
| `src/builder.ves` | `View`, a keyed tree of stacks, labels, buttons and inputs built by calls, and `encode_view`, its form as the words every backend reads |
| `src/sim_ui.ves` | `SimAura`, a simulated desktop behind the `UiThread` effect, for UI tests without a display (manuscript §40.6) |

A test that makes a `SimAura` presses keys, reads accessibility trees and closes
windows, and `vesper test --sim-ui <FILE|DIR>` runs such tests under every order
their pending events can arrive in, up to 4096 orders under one fault position.
A test with more orders than that passes on the ones tried and says
`delivery orders bounded`. `examples/sim-notes` is an application written over
the `UiBackend` trait with its tests.

Native backends built on this core:

- GTK 4: [`@vesper/aura-gtk`](../vesper-aura-gtk/README.md).
- SwiftUI on macOS: [`@vesper/aura-swiftui`](../vesper-aura-swiftui/README.md).
- WinUI 3 on Windows: `winui-probe` and `examples/kitchen-sink` in this
  package.

`tests/goldens/aura` holds recorded calls into the package with the results each
must return, and `mutants.json` beside it lists the source edits the replay must
catch. Run it with `aspect acceptance test-goldens`.
