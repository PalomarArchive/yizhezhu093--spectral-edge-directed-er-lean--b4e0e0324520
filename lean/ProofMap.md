# Manuscript / Lean correspondence

[main3.tex](../manuscript/main3.tex) SHA-256: d07207b15dc4d45127f19912e66c48f7b2a883fa294131ac97a6b0a89352a420.
Equation numbers refer to the 17-page version. The main statement is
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

(2.1)–(2.2) use the log of the absolute determinant, **positive** sign.
In [Envelope.lean](Envelope.lean), `Envelope.val`, `mean` and `upper`
are the regularized potential, its expectation and its upper limit.
The paper obtains the ordinary limit in (2.3) from the known shifted
singular-value law and the second-moment bound (2.4). It uses (2.6)
and the Hermitization lemma for (2.5). Lean needs neither convergence
of the shifted laws nor the ordinary limit in (2.3):

- [WindowGuide.md](WindowGuide.md) describes the small-singular-value
  estimate for the Bernoulli model. In [WindowLaw.lean](WindowLaw.lean),
  `Plant.heavy_window` and the transfer to `Plant.small_log` control
  the lower tail of the logarithm.
- [EnvelopeLower.lean](EnvelopeLower.lean) and
  [EnvelopeUpper.lean](EnvelopeUpper.lean) compare the upper limit
  with the unregularized potential. [EnvelopeLimit.lean](EnvelopeLimit.lean)
  proves the almost-everywhere conclusion (2.5) as `Envelope.limit_ae`.

For (2.7)–(2.10), [GreenBounds.lean](GreenBounds.lean) uses the lower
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
  prove radiality and (3.9). The Lean argument needs only the increments at
  fixed $\eta$; the paper uses the limit already obtained in (2.3).

## Sections 4–5: radial mass and nondegeneracy

The paper proves Lemma 7 by Cauchy–Binet and subharmonicity.
[TreeMono.lean](TreeMono.lean) gives the stronger strict monotonicity
at fixed $\eta$ using (6.7), as explained after the proof of Lemma 12.
Neither proof needs (4.1). `Manuscript.rotation` uses `LogKernel.unique`;
the paper cites uniqueness of the logarithmic potential.
[RadialCDF.lean](RadialCDF.lean) uses the two secants in (4.2)–(4.3)
to prove (4.1), `Manuscript.radial_limit`. In the paper monotonicity
extends convergence of the potentials to every positive radius, so
the intervals can share the endpoint $r$.

Equation (4.4) is `Verified.criterion`. The paper uses the elementary
event bounds in (4.5). [Cavity.lean](Cavity.lean) uses
`Cavity.Law.mean_deficit` and `Cavity.Law.deficit_upper` instead.

For (5.1)–(5.4), both arguments compare a bounded mean of the message
with the same mean of its Poisson sum. The paper uses $x\wedge1$
and a union bound; Lean uses `Cavity.cap`, $1-e^{-tx}$, and
`Cavity.compound_poisson_cap`. With $s=r^2$, both start from
`Cavity.capped_message` and obtain the lower bound
$\kappa=(d\alpha-1)b/[d\alpha(1+b)]$. In the paper $b=1-\alpha s$.
In `Cavity.Law.lower_y` it is the exponential cap of that quantity,
with $t=1/(1-\alpha)$. The constants in `Cavity.noncollapse` and in
(5.4) need not agree; both are uniform in $\eta$.

## Section 6: comparing two radii on the same tree

For (6.1)–(6.6), [Star.lean](Star.lean) gives `restore`, `pair_rule`
and `sum_rule`. In a local vector `none` denotes unused weight,
`some 0` the pair, and `some (i+1)` an ordinary edge; the Boolean
index in the joint law chooses the first or second radius.

For (6.10)–(6.13), [Exchange.lean](Exchange.lean) uses the Poisson
selection identity for both radii. The ordinary weight difference is
symmetric and the log-message difference antisymmetric in the deleted
endpoint vectors. Both proofs work at a single root.
`Joint.Data.pair_zero` and `ordinary_zero` implement cancellation in
expectation. The term $(\log r)w_{e_0}$ in the local energy is linear
and makes no contribution to the three tangent gaps in
`LocalCompare.three_gaps` (6.13).
[Variation.lean](Variation.lean) bounds the cost and
`Joint.Data.gain` gives (6.7) after using
$\mathbb E p_o(t)=F_\eta(r_1)+t(1-F_\eta(r_1))$.
The coefficient $2\log(r_2/r_1)$ is retained in (6.9).

For (6.14)–(6.18), [Reciprocal.lean](Reciprocal.lean) proves the
compactified reciprocal recursion and endpoint masses. The paper conditions on
both Poisson counts; the alternate `Profile.Along.endpoints` uses
Laplace transforms. `Balance.bound`
counts incident weights at positive regularization before any limit.
The paper uses bounded functions continuous off the non-atom 1;
[NoEscape.lean](NoEscape.lean) uses differences of transforms.
`Profile.uniform_small_ball`, `Profile.uniform_bounds` and
`TreeSpace.moments` yield (6.8). The two radii and the transfer $t$
are fixed before sending $\eta\downarrow0$ in (6.9).

## Boundaries

The manuscript and the formal proof use finite matrices, not the Brown
measure of an unbounded operator. The text cites the known upper bound,
weak convergence and shifted singular-value results. Lean proves the
upper bound and the small-singular-value estimate for this model;
it constructs the weak limit without requiring convergence of the
shifted laws. See [FiniteProof.md](FiniteProof.md) and
[WeakLimit.lean](WeakLimit.lean).
The verification concerns the stated formal results, not a literal
check of every sentence or the numerical figure. Older conditional
interfaces and alternate arguments are retained alongside the final proof.
