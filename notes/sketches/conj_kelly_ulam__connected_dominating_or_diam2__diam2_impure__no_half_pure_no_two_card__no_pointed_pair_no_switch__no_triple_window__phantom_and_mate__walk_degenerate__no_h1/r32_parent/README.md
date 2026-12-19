# Parent baseline reproduction

At 16:35 UTC on 2026-12-15 the unchanged builder source was reproduced:

```sh
cd lean && lake env lean Recon/Scratch/<frozen no_h1 step>/r32_build.lean
```

Exit 0, no compiler diagnostics (`build-reproduce.log` is consequently empty).
The Scratch source and `r32_build/source.lean.txt` matched SHA-256
`6efe71c7dbf7c4db71c107bbe33d70469df7c78d1ffccc705e8f60b76fbe3bb1`.
This is local compiler evidence, not a gate submission or checked increment.

## Later recovered sources

The December 18 intermediate source (`second-stop.lean.txt`) was preserved and
reproduced with exit 1 at the logged elaboration error. It is not final evidence.
The December 18 final source was recovered on December 19 as `third-stop.lean.txt`,
matching the final thinker archive with SHA-256
`2a9c645912af94ff5c5b2b538e536dcbb5649fd6b6c39ba19670a5b7d84d4a3e`.
Its parent reproduction exited 0 with no diagnostics (empty
`third-stop-compile.log`). The earlier reach-only checkpoint also exited 0.
Independent review later reproduced both successful final sources and the failed
anchor goal; see `../r32_review/reproduce.log`. No recovery compile was a gate call.
