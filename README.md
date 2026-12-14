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
  [kernel replay transcript](lean/kernel-replay.log).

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
[statement and axiom audit](lean/verified-audit.log).

## Build

With a TeX distribution that includes latexmk and BibTeX, from the
repository root:

```sh
cd manuscript
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main3.tex
```

The output is `manuscript/build/main3.pdf`. For Lean, start at the
repository root with elan installed:

```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true VerifiedAudit.lean
lake env lean -DwarningAsError=true --run KernelCheck.lean Verified
lake env lean -DwarningAsError=true ProgressAudit.lean
lake env lean -DwarningAsError=true ManuscriptAudit.lean
```

The toolchain is Lean 4.19.0. The mathlib commit is pinned in
[lakefile.toml](lean/lakefile.toml). The saved transcripts record the
local checks; they are not a claim of continuous-integration coverage.
