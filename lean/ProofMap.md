# Manuscript / Lean correspondence

Local main3.tex SHA-256: b9a86e10492cda139c4e58c1b51ca40e9ad98ca159f6bbd908b0296f023081de.
Equation numbers refer to the accompanying 25-page revision.

The central statements to read first are **Manuscript.comparison**,
**Manuscript.support** and **Manuscript.corollary**. The last two are
conditional. The types, including the unproved inputs, are printed in
manuscript-verification.log. All declarations are in namespace SpectralEdge.

## Notation

* A paper radius r corresponds to r in TreeSpace and s = r² in Cavity.
  The regularization η is always strictly positive before a limit.
* TreeSpace.regular d r η is the mean of the pair weight computed by the
  canonical Poisson recursion. The paper identifies that mean with the
  regularized radial CDF in (4.1). The formal identification with the
  infinite operator's regularized Brown measure is not supplied.
* In the two-radius law, false means the first radius, true the second.
  In branch lists the Boolean has a separate use: the first list refers
  to the active coordinate. Reversal exchanges physical in/out directions
  at a primed coordinate and preserves joint law at both radii. This is
  not a pathwise assertion of equality of the two entries on a fixed tree.
* In a local weight vector, none is unused weight, some 0 the pair edge,
  and some (i+1) an ordinary edge. The paper numbers its eigenvalues
  from 1; ModelEdge.radius uses index 0 for the largest modulus.

## Proof checks

**Sections 3–4.** Resolvent.root_inverse and root_message give the signs in
the two-by-two inverse and the top-left message. TreeSpace.recursion and
TreeSpace.pair_mean work with the canonical tree construction. For (4.5)–
(4.7), Cavity.cap is ψ_t; Law.u and Law.y are u_η(t) and y_η(t).
Cavity.compound_poisson_cap, Law.mean_deficit, Law.deficit_upper and
Cavity.edge_criterion implement the Poisson identity, the two bounds and
the equivalence at a continuity point.

**Section 5.** Cavity.Law.laplace_bounds and mean_comparison give (5.2)
and (5.3). Law.lower_y gives κ = (dα−1)b/[dα(1+b)]. Cavity.noncollapse
uses β = κ/(4d), δ = β/t and η₀ = κ/(2t). They depend on d and r, not η.

**Sections 6.1–6.5.** The pair, edge restoration and budget formulas
use Resolvent.occupancy, pair_weight and feasibility. In (6.10) the
tangent gap is unchanged by adding the linear terms p log r + m log η
used by LocalCompare. The three gaps give the difference of gradients.
Joint.Data.pair_zero and ordinary_zero use exchangeability at the two
radii, implemented by the Poisson selection identity. The paper sums
the two endpoint contributions by mass transport. Each endpoint costs
at most t² + t^(1+α)p^(−α)/(2α); adding gives (6.7), exactly the scalar
inequality Manuscript.comparison, using E p(t) = F + t(1−F). The
pre-division constant C in (6.9) corresponds to C′ = C/(2 log(r₂/r₁))
in §6.1. The two radii are fixed before η tends to zero.

**Section 6.6.** Equation (6.15) is Profile.Along.lower and upper, and
(6.16) is Profile.Along.endpoints. The paper extracts weakly convergent
laws on [0,∞] so their bounded continuous tests converge at every fixed
t > 0. Lean extracts a simultaneous cluster point of the transforms via
a filter. Both use u(0+) = a, u(∞) = b, y = 1 − exp(−du). The proof
never assumes uniqueness of a limiting message distribution.

Balance.bound is the finite-η count after (6.19), with the incoming
and outgoing sums interchangeable in law. When a = b, the paper uses
convergence of bounded test functions continuous off the non-atom 1.
EscapeBounds and NoEscape prove the same vanishing contributions by
bounding them by differences of transforms. Profile.uniform_small_ball
takes the vanishing thresholds 1/(n+1), equivalent to 1/k for k ≥ 1.
Profile.uniform_bounds and TreeSpace.moments give (6.8) with the same
positive exponent for the message and the inverse pair weight.

**Theorem 1 and the corollary.** Manuscript.annular_gain and
Radial.disk_in_support pass from strict growth at continuity points to
disk inclusion. ModelEdge.outer gives the reverse inclusion using
weak convergence and the upper edge. Manuscript.support also proves
attainment of the outer radius. Manuscript.corollary includes every fixed
nonleading modulus and the positive-proportion assertion.

## Boundaries

The manuscript-facing result requires ModelEdge.Weak, ModelEdge.Upper,
Radial.rotational and Manuscript.RadialLimit. The last two here are
properties needed from the Brown-measure and tree identification, not
the conclusion of the disk theorem. No new axioms stand in for these
assumptions. Neither the full unbounded-operator argument of Sections 2–4
nor the complete pattern enumeration, moment determinacy and
Brown-measure identification of Section 7 are formalized.

The alternative MeanGreen.conclusions has different explicit hypotheses.
It is not a proof of the missing identifications in the paper. Likewise
Pattern.Tests.corrected_limit proves the counting rule **given** the
stated tests and multiplicity, not a construction of local couplings.
