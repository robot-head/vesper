# @vesper/ignis-vulkan

Device-free logic of the Ignis Vulkan backend, written in Vesper: texture formats with their Vulkan values, planes, aspects and copy sizes (`format.ves`), and PAM golden images with strict decoding and channel diffs (`golden.ves`). The unit tests are `format_tests.ves` and `golden_tests.ves`.

```
vesper test crates/vesper-ignis-vulkan/vesper/core
```

`aspect ci test-vulkan-anvil` runs them in the Ignis Vulkan (lavapipe) workflow.
