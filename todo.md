# Palomar Submission TODO

Everything in the repository is prepared, verified on **Lean `v4.36.0` + Mathlib `v4.36.0`**, and pushed to `main`:

- `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`), `lean/lakefile.toml`, and `lean/lake-manifest.json`
- `lean/Challenge.lean` (144 lines, Mathlib-only, 6 headline theorems)
- `lean/Solution.lean` (zero `sorry`, delegates to `Verified.lean`)
- `lean/comparator.json` (verified with `lake comparator`: `Lean default kernel accepts the solution. Your solution is okay!`)
- `lean/formalization.yaml` (validated against `v0.4` schema; arXiv `2609.18369`, Astra 6.3, maintainers Yizhe Zhu & Simon Coste, `review.status: author-verified`)
- Root `LICENSE` (`Apache-2.0`)

## Final step: Submit on Palomar

1. Grab the 40-character commit SHA:
   ```sh
   git rev-parse HEAD
   ```
2. Go to https://palomar-registry.org and start a new submission:
   - **Repository:** `https://github.com/yizhezhu093/spectral-edge-directed-er-lean`
   - **Commit SHA:** the 40-character SHA from step 1
   - **Subdirectory:** `lean`
3. Wait for Palomar's automated `lake comparator --paranoid` (Lean kernel + `nanoda`, `con-ron`, etc.) and faithfulness review to complete.
