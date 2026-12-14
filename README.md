# The spectral edge of sparse directed Erdős–Rényi graphs

Simon Coste and Yizhe Zhu

[Read the paper (PDF)](manuscript/spectral-edge.pdf)

This repository contains the manuscript and a Lean 4 proof of **Theorem 1
and its spectral-edge corollary**. The paper studies matrices with independent Bernoulli
entries of parameter $d/n$ for fixed $d>1$. Its main theorem identifies
the support of the limiting empirical spectral measure with the closed
disk of radius $\sqrt d$.

## Reading the proof

- [LaTeX source](manuscript/main3.tex), [bibliography](manuscript/refs.bib)
  and [figures](manuscript/figures).
- [Paper-facing Lean statements](lean/Manuscript.lean) and
  [equation-by-equation proof map](lean/ProofMap.md).
- [Lean build instructions](lean/README.md) and
  [historical kernel replay transcript](lean/kernel-replay.log).

## Formal result

Start at [Verified.lean](lean/Verified.lean). For fixed real $d>1$,
`SpectralEdge.Verified.results` proves existence of the deterministic
limiting law, its exact support and maximum radius, convergence of every
fixed nonleading eigenvalue modulus to $\sqrt d$, and positive limiting
lower bounds on the fraction of eigenvalues outside each smaller disk.
`Verified.unique_limit` proves uniqueness and `Verified.spectral_edge`
uses the paper's one-based indexing.

The manuscript and the [finite-matrix proof](lean/FiniteProof.md)
use regularized log determinants, finite tree neighborhoods, and the
two-radius comparison in Section 6. The text cites known inputs that
Lean proves, including the [small singular value estimate](lean/WindowGuide.md).
The audit covers the formal results, not every sentence in the paper.
See [scope](lean/ProofMap.md#boundaries) and the
[historical statement and axiom audit](lean/verified-audit.log).

## Build

With a TeX distribution that includes latexmk and BibTeX, from the
repository root:

```sh
cd manuscript
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main3.tex
```

The output is `manuscript/build/main3.pdf`. For Lean, start at the
repository root with `elan` installed (the toolchain is Lean `v4.36.0`,
specified in [lean-toolchain](lean/lean-toolchain), with Mathlib tag `v4.36.0`
in [lakefile.toml](lean/lakefile.toml) and exact revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` pinned in
[lake-manifest.json](lean/lake-manifest.json)):

```sh
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true VerifiedAudit.lean
lake env lean -DwarningAsError=true --run KernelCheck.lean Verified
lake env lean -DwarningAsError=true ProgressAudit.lean
lake env lean -DwarningAsError=true ManuscriptAudit.lean
```

**Historical note (earlier Lean 4.19.0 environment):** The saved log
transcripts in `lean/` (`kernel-replay.log`, `verified-audit.log`,
`progress-verification.log`, `manuscript-verification.log`, `verification.log`,
and `pattern-verification.log`) are historical records from the earlier
Lean 4.19.0 / Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` build (which
used `lake update` before the current `lake-manifest.json` was committed); they
are retained for reference and are not a claim of continuous-integration
coverage.
