# The spectral edge of sparse directed Erdős–Rényi graphs — Lean sources

**Scope.** This is a partial formalization, not certification of the entire paper.
It accompanies the local direct-comparison revision of main3.tex (SHA-256
b9a86e10492cda139c4e58c1b51ca40e9ad98ca159f6bbd908b0296f023081de).
The direct proof in Section 6 replaces maximization by a three-point identity.
No claim about the published or Overleaf version is made here.

## Reading the development

Start with [Manuscript.lean](Manuscript.lean) and [ProofMap.md](ProofMap.md)
for the route taken by the paper. The audit file ManuscriptAudit.lean prints
the types, remaining hypotheses and axiom dependencies. SpectralEdge.lean
checks the separate finite-matrix route. PatternAudit.lean covers the auxiliary
counting argument.
All theorem names below are in namespace SpectralEdge.

* TreeSpace.lean, TreeDegree.lean, TreeCauchy.lean, TreeLimit.lean and
  TreeData.lean construct a two-sided Poisson tree, prove the almost-sure
  degree bound and convergence of finite-depth iterations, and couple
  messages at two different radii on that same tree.
* Resolvent.lean gives the root Schur calculation and the restored-edge
  identity. LocalCompare.three_gaps and LocalCompare.bound compare three
  assignments. Joint.Data.pair_zero, ordinary_zero and gain implement the
  cancellation and the comparison in Section 6, including the factor 2.
  Variation.lean bounds the transfer cost by elementary log inequalities.
* Balance.bound proves the finite-η weight count used to rule out a
  two-point limit. The paper and Lean use the same Laplace inequalities;
  the paper extracts a weakly convergent subsequence on the compactified
  half-line, while Lean takes a cluster point of the transforms. TreeSpace.moments needs only the
  parameter restrictions d > 1 and 0 < r < √d. TreeSpace.growth gives
  strict growth for any two positive ordered radii with the smaller below
  √d, whenever both radial limits exist.
* MeanGreen.conclusions is an alternative conditional **matrix** result. It uses the
  actual product Bernoulli law (d/n clipped at 1 for finitely many small
  n), the characteristic roots with multiplicities, and the shifted
  singular values. Indices start at zero, so index 1 is the second largest
  modulus. The proof gives disk support, convergence at every fixed
  nonleading index, a positive proportion outside each smaller radius,
  and the lower bound exp(-d) on the zero atom.
* CouplingLimit.finite_limit checks convergence of the finite-depth pair
  formula. CouplingLimit.from_finite shows how to use a probabilistic
  matching at fixed depth and a deterministic approximation on the matched
  event. LocalGreen.layers controls the difference of two finite resolvents
  by 1 / (η² ∑ₗ 1/Kₗ), with Kₗ bounding the crossing row and column sums.
* MeanGreen.all_rays lets the matrix proof start at positive radii only.
  The proof in DerivativeBridge.lean uses Jacobi's formula, the finite
  resolvent estimate and a reference shift to recover the regularized
  potential. NoHole.lean uses local harmonicity off the support and
  secant slopes. This route bypasses the paper's Brown-measure
  identification; it does **not** formalize that identification.
  Some modules also contain alternative conditional interfaces. Their
  general hypotheses are not additional assumptions of TreeSpace.growth.

## What remains unproved

The paper-facing result Manuscript.support assumes weak convergence,
the upper edge, rotation invariance, and convergence to the radial CDF at
its continuity points. See ProofMap.md for the exact proof boundaries.
The different assumptions of MeanGreen.conclusions are listed next.
The code prints their definitions so the quantifiers can be inspected.

1. ModelEdge.Weak: convergence in probability of the actual empirical
   eigenvalue measure to a deterministic probability measure.
2. ModelEdge.Upper: the second-modulus upper bound in probability.
3. Regularized.ShiftInputs: for almost every shift, weak convergence of
   the empirical singular law and control of the small-singular-value
   logarithmic tail (LogLimit.WeakShift and ModelMoment.SmallLog).
4. MeanGreen.PositiveTrace: convergence of the expected bounded paired
   resolvent observable at each positive radius, positive regularization
   and unit complex direction. CouplingLimit.paired_trace reduces this to
   local matching and error estimates. A general estimate is not a
   construction of the matching for the Bernoulli model.

The first three include substantive external random-matrix results. The
fourth is a matrix-to-tree argument. No assertion that these inputs have
been discharged is implied by the kernel axiom report.

## Reproduction

Lean 4.19.0, mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b.
In this directory, using elan and Lake with network access to fetch the
pinned dependencies:

    lake update
    lake exe cache get
    lake build
    lake env lean -DwarningAsError=true ManuscriptAudit.lean
    lake env lean -DwarningAsError=true SpectralEdge.lean
    lake env lean -DwarningAsError=true PatternAudit.lean

The source modules were checked individually using the local pinned
toolchain and compiled mathlib dependencies. The saved manuscript-verification.log,
verification.log and pattern-verification.log are the respective checks
against those compiled modules, not a fresh network-based Lake install.
No compiled objects are shipped. A successful axiom audit concerns the
formal statements, not every assertion in the prose.
