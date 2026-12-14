# The spectral edge of sparse directed Erdős–Rényi graphs — Lean sources

**Result.** [Verified.lean](Verified.lean) contains an unconditional Lean 4
proof of Theorem 1 and the spectral-edge corollary for each fixed real
d > 1. The paper and Lean both pass from finite Bernoulli matrices to
a Poisson tree at fixed regularization and then recover radial mass
from differences of logarithmic potentials.

The accompanying revision of main3.tex has SHA-256
d07207b15dc4d45127f19912e66c48f7b2a883fa294131ac97a6b0a89352a420.
Section 6 uses the one-root comparison and the compactification in
[Reciprocal.lean](Reciprocal.lean). [ProofMap.md](ProofMap.md) explains
the shorter arguments used in the text of Sections 2, 4 and 5.

## Reading the development

Start with [Verified.lean](Verified.lean) and [VerifiedAudit.lean](VerifiedAudit.lean).
The [historical verified audit](verified-audit.log) prints the main statements and
their axiom dependencies from the earlier Lean 4.19.0 build. See [ProofMap.md](ProofMap.md) for the paper
and the older, modular interfaces in [Manuscript.lean](Manuscript.lean). The audit file ManuscriptAudit.lean prints
the types, remaining hypotheses and axiom dependencies. SpectralEdge.lean
checks an earlier finite-matrix interface. PatternAudit.lean covers the auxiliary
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
  two-point limit. Reciprocal.limit_recursion and Reciprocal.masses give
  the shorter compactified reciprocal argument now in §6.6. The original
  transform proof is retained as an independent route. TreeSpace.moments needs only the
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
  increments. The unconditional proof uses Envelope.direction and
  Envelope.derivative, which keep the upper limit at the reference
  shift. NoHole.lean gives a separate harmonicity argument.
  Some modules also contain alternative conditional interfaces. Their
  general hypotheses are not additional assumptions of TreeSpace.growth.

## Verification status

The only mathematical assumption in `Verified.results` is 1 < d.
`Verified.theorem_one` applies to any deterministic weak limit.
`Verified.limiting_measure` proves existence, `Verified.unique_limit`
proves uniqueness, and `Verified.spectral_edge` uses j ≥ 2.
The actual Bernoulli laws are used throughout. The early sizes n < d
are clipped at probability one, with no effect on the limit.

* [WindowLaw.lean](WindowLaw.lean) proves the formerly missing small-log
  estimate (see [the argument](WindowGuide.md)). The construction uses
  a simultaneous initialization over principal blocks, a two-stage walk
  and a total variation comparison. [WindowBridge.lean](WindowBridge.lean)
  assembles the estimates; its initialization assumption is discharged
  by [Initialization.lean](Initialization.lean).
* [RadialCDF.lean](RadialCDF.lean) proves the radial CDF identification
  and the message criterion; [ManuscriptRotation.lean](ManuscriptRotation.lean)
  proves rotational invariance. [BoundedWeak.lean](BoundedWeak.lean)
  supplies the bounded continuous complex test functions for weak convergence.
  See [the potential argument](FiniteProof.md).
* [TraceTheorem.lean](TraceTheorem.lean) proves the paired resolvent
  limit by counting finite neighborhoods, using a matching kernel and
  estimating the inverse on the matched tree. It requires no assumed
  local convergence.
* [ActualUpper.lean](ActualUpper.lean) proves the second-modulus upper
  bound from fixed-length trace estimates, the second moments of
  reciprocal characteristic coefficients and a disk injectivity argument.
* [WeakLimit.lean](WeakLimit.lean) derives weak convergence from
  ModelMoment.SmallLog. [Concentration.lean](Concentration.lean) controls
  the regularized log determinant under a single-entry resampling.
  [SelectSamples.lean](SelectSamples.lean) extracts matrices on events of
  nonvanishing probability. [ESDCluster.lean](ESDCluster.lean) and
  [LogUnique.lean](LogUnique.lean) identify the weak limit by its log
  potential modulo constants.
* [EnvelopeLimit.lean](EnvelopeLimit.lean) uses convergence of radial
  increments, not convergence of shifted singular-value laws. The
  radial CDF follows by taking two secants around a continuity point,
  and strict growth follows from the two-radius comparison.

The manuscript cites the established upper edge, weak convergence
and logarithmic tail estimate. These are not extra assumptions of
the verified results. See [ProofMap.md](ProofMap.md) for the correspondence
and differences in the presentation of individual estimates.

## Reproduction

The current environment is Lean `v4.36.0` (see [lean-toolchain](lean-toolchain)),
with Mathlib `v4.36.0` in [lakefile.toml](lakefile.toml) and exact Mathlib
revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` pinned in the committed
[lake-manifest.json](lake-manifest.json). In this directory, using `elan` and
Lake with network access to fetch the pinned dependencies without overwriting
the manifest:

    lake exe cache get
    lake build
    lake env lean -DwarningAsError=true VerifiedAudit.lean
    lake env lean -DwarningAsError=true --run KernelCheck.lean Verified
    lake env lean -DwarningAsError=true ProgressAudit.lean
    lake env lean -DwarningAsError=true ManuscriptAudit.lean
    lake env lean -DwarningAsError=true SpectralEdge.lean
    lake env lean -DwarningAsError=true PatternAudit.lean

For the Palomar challenge/solution check, `lake build` also builds
`Challenge` and `Solution` (default targets in `lakefile.toml`), which can be
checked against `comparator.json` with `lake comparator`.

### Historical environment and transcripts (Lean 4.19.0)

The earlier development and the saved `.log` transcripts in this directory
(`kernel-replay.log`, `verified-audit.log`, `progress-verification.log`,
`manuscript-verification.log`, `verification.log`, and
`pattern-verification.log`) are historical records from Lean 4.19.0 and
Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` (where reproduction
previously began with `lake update`).

The historical [kernel replay](kernel-replay.log) rechecked the safe declarations of
the 237 project modules transitively imported by Verified (including the
root), against the external imports. It rejects project axioms and
shares the kernel environment across modules. This is a replay in the
Lean kernel, not a third-party proof checker. The remaining files are
audits, alternate entry points, and auxiliary results.

Those historical transcripts were produced by checking the source modules
against the local pinned Lean 4.19.0 toolchain and compiled mathlib
dependencies, not a fresh network-based Lake install. No compiled objects are
shipped. A successful axiom audit concerns the formal statements, not every
assertion in the prose.
