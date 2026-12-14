# Manuscript / Lean correspondence

[main3.tex](../manuscript/main3.tex) SHA-256: aa74a1be78851407eb5fb30e89912fbb341f3f0d0263d7ad004d2ff049628811.
Equation numbers refer to the 22-page version. The main statement is
[Verified.results](Verified.lean), with its type and axiom dependencies in
[verified-audit.log](verified-audit.log). The only parameter hypothesis is
$1<d$. Names below are in namespace `SpectralEdge`.

## Section 1: model and conclusions

The law is a product over all ordered pairs, including loops. The paper
starts at $n\ge\lceil d\rceil$; Lean clips the Bernoulli parameter at 1
for the irrelevant smaller sizes. The characteristic roots are counted
with multiplicity. The paper orders moduli from 1, and `ModelEdge.radius`
starts at 0.

- The deterministic limit in Section 1 is constructed by
  `Verified.limiting_measure` and unique by `Verified.unique_limit`.
  `ModelEdge.complex_tests` covers bounded continuous complex tests.
- (1.1) uses `ModelEdge.actual_upper` and `ModelEdge.outer`. The upper
  bound is proved in [ActualUpper.lean](ActualUpper.lean), not assumed.
- (1.2)–(1.3) are `Verified.theorem_one` for any such weak limit.
  `Verified.results` combines the construction with these conclusions.
- The lower bound on the proportion in the proof of the corollary and
  (1.5) are included in `Verified.results`. `Verified.spectral_edge`
  gives (1.5) at every fixed one-based index $j\ge2$. The same bundle
  gives (1.6) via `ModelEdge.zero_atom`.
- (1.7) follows from `Manuscript.annular_gain`; `Radial.disk_in_support`
  then uses rotational invariance. The entry point is
  [Manuscript.lean](Manuscript.lean), whose radial hypotheses are discharged
  in [Verified.lean](Verified.lean).

## Section 2: finite potentials

(2.1)–(2.5) use the log of the absolute determinant, **positive** sign.
`Envelope.val`, `mean` and `upper` in [Envelope.lean](Envelope.lean)
are the regularized potential, its expectation and its upper limit.
`Envelope.limit_ae` is Proposition 3; see Section 7 below.

For (2.6)–(2.9), [GreenBounds.lean](GreenBounds.lean) uses the lower
left entry $-\operatorname{Re}(vG_{j',j})$ in `BlockGreen.paired`.
`radial_average`, `paired_bound` and `paired_lipschitz` give the finite
average and bounds. The order of limits is fixed: first $n\to\infty$
at each $\eta>0$, then $\eta\downarrow0$.

## Section 3: finite tree recursion and radial derivative

- [TreeDefs.lean](TreeDefs.lean) starts the boundary message at
  $1/\eta$, not the message of an isolated pair. (3.1)–(3.2) are the
  root calculation in `Resolvent.root_inverse`, `Resolvent.root_message`
  and `Star.msg`.
- For (3.3), paper depth $h$ corresponds to $m+1$ in
  [TreeGreen.lean](TreeGreen.lean). The maximum is over the two child
  counts separately, as in `TreeGreen.degree`. The paper packages the
  linear depth weights into a cutoff matrix. `TreeGreen.match_bound`
  propagates the estimate for the paired entry along branches; it does
  not need a bound for every entry. [TreeDegree.lean](TreeDegree.lean)
  gives the almost-sure linear envelope. The paper also uses (3.3) to
  see convergence of truncated messages; [TreeCauchy.lean](TreeCauchy.lean)
  and [TreeLimit.lean](TreeLimit.lean) prove this using contraction of
  log messages.
- (3.4)–(3.8) are `TreeSpace.recursion`, `TreeSpace.regular` and
  `TreeSpace.pair_mean`. The two lists in the tree describe the active
  and opposite coordinates. Reversing arrows swaps physical in/out
  lists at a primed coordinate and preserves joint law at both radii,
  not equality of the messages on each tree.
- (3.10) is `Neighborhood.trace_limit` in [TraceTheorem.lean](TraceTheorem.lean).
  The paper uses breadth-first exploration for the fixed-depth coupling;
  Lean counts finite neighborhoods. For (3.11), `MeanGreen.increment`
  integrates the limit. `Envelope.direction` and `Envelope.derivative`
  prove radiality and (3.9). No convergence of the individual regularized
  potentials at fixed $\eta$ is required.

## Sections 4–5: radial mass and nondegeneracy

[TreeMono.lean](TreeMono.lean) proves Lemma 7 using the fixed-$\eta$
half-moment and the comparison (6.7); the comparison does not use (4.1).
`Manuscript.rotation` uses `LogKernel.unique`, with the same difference
of circular means at $r$ and $r/2$ as in Proposition 8.
[RadialCDF.lean](RadialCDF.lean) uses (4.2)–(4.3) on either side of
a continuity radius to prove (4.1), `Manuscript.radial_limit`.

Here $s=r^2$ in [Cavity.lean](Cavity.lean). (4.4) is
`Verified.criterion`; (4.5)–(4.7) correspond to `Cavity.cap`,
`Cavity.compound_poisson_cap`, `Cavity.Law.mean_deficit` and
`Cavity.Law.deficit_upper`. For (5.1)–(5.3), `Cavity.Law.laplace_bounds`,
`Cavity.Law.mean_comparison` and `Cavity.Law.lower_y` give
$\kappa=(d\alpha-1)b/[d\alpha(1+b)]$.
`Cavity.noncollapse` uses $\beta=\kappa/(4d)$, $\delta=\beta/t$,
$\eta_0=\kappa/(2t)$, with all three independent of $\eta$.

## Section 6: comparing two radii on the same tree

For (6.1)–(6.6), [Star.lean](Star.lean) gives `restore`, `pair_rule`
and `sum_rule`. In a local vector `none` denotes unused weight,
`some 0` the pair, and `some (i+1)` an ordinary edge; the Boolean
index in the joint law chooses the first or second radius.

For (6.10)–(6.13), [Exchange.lean](Exchange.lean) uses the Poisson
selection identity for both radii. The ordinary weight difference is
symmetric and the log-message difference antisymmetric in the deleted
endpoint vectors. The paper adds both endpoints, making the pair terms
cancel pathwise. `Joint.Data.pair_zero` and `ordinary_zero` implement
cancellation in expectation. The linear terms in the local objectives
do not affect the three tangent gaps in `LocalCompare.three_gaps`.
[Variation.lean](Variation.lean) bounds the cost and
`Joint.Data.gain` gives (6.7) after using
$\mathbb E p_o(t)=F_\eta(r_1)+t(1-F_\eta(r_1))$.
The coefficient $2\log(r_2/r_1)$ is retained in (6.9).

For (6.14)–(6.18), [Reciprocal.lean](Reciprocal.lean) proves the
compactified reciprocal recursion and endpoint masses. The alternate
`Profile.Along.endpoints` uses Laplace transforms. `Balance.bound`
counts incident weights at positive regularization before any limit.
The paper uses bounded functions continuous off the non-atom 1;
[NoEscape.lean](NoEscape.lean) uses differences of transforms.
`Profile.uniform_small_ball`, `Profile.uniform_bounds` and
`TreeSpace.moments` yield (6.8). The two radii and the transfer $t$
are fixed before sending $\eta\downarrow0$ in (6.9).

## Section 7: removing the regularization

- (7.2) is the bottom-window estimate. [WindowGuide.md](WindowGuide.md)
  describes its proof for the Bernoulli model; `Plant.heavy_window`
  and the transfer in [WindowLaw.lean](WindowLaw.lean) give
  `Plant.small_log`, (7.1). The paper cites Sah, Sahasrabudhe and Sawhney
  and shows how to control cancellation in the window.
- (7.3)–(7.7) give the regularization error in probability and the
  two distinct clipping arguments for (2.5). The lower bound uses a
  liminf of the expected clipping loss; the upper bound controls the
  positive part on an exceptional event. See [EnvelopeLower.lean](EnvelopeLower.lean),
  [EnvelopeUpper.lean](EnvelopeUpper.lean) and [EnvelopeLimit.lean](EnvelopeLimit.lean).

## Boundaries

The manuscript and the formal proof use finite matrices, not the Brown
measure of an unbounded operator. The text cites the known upper bound,
weak convergence and singular-value estimates. The corresponding inputs
are proved in Lean; [FiniteProof.md](FiniteProof.md) also describes
the weak-limit construction in [WeakLimit.lean](WeakLimit.lean).
The verification concerns the stated formal results, not a literal
check of every sentence or the numerical figure. Older conditional
interfaces and alternate arguments are retained alongside the final proof.
