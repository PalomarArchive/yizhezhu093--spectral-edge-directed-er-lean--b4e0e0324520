# The spectral edge of sparse directed Erdős–Rényi graphs

Simon Coste and Yizhe Zhu

This repository contains the LaTeX manuscript and a **partial Lean 4
formalization**. The paper studies matrices with independent Bernoulli
entries of parameter $d/n$ for fixed $d>1$. Its main theorem identifies
the support of the limiting empirical spectral measure with the closed
disk of radius $\sqrt d$.

## Reading the proof

- [Manuscript](manuscript/main3.tex), [bibliography](manuscript/refs.bib)
  and [figures](manuscript/figures).
- [Paper-facing Lean statements](lean/Manuscript.lean) and
  [equation-by-equation proof map](lean/ProofMap.md).
- [Lean build instructions](lean/README.md) and
  [manuscript audit transcript](lean/manuscript-verification.log).

The Lean development constructs the directed Poisson tree recursion,
proves the small-moment and two-radius estimates, and derives disk support
and the fixed-index spectral edge under explicit hypotheses. It does not
yet verify the whole paper. In particular, the operator and Brown-measure
identifications and external random-matrix convergence inputs are not
derived here. See [the scope of verification](lean/ProofMap.md#boundaries).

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
lake env lean -DwarningAsError=true ManuscriptAudit.lean
```

The toolchain is Lean 4.19.0. The mathlib commit is pinned in
[lakefile.toml](lean/lakefile.toml). The saved transcripts record the
local checks; they are not a claim of continuous-integration coverage.
