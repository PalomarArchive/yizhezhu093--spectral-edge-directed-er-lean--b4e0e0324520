# From the matrix model to the radial identity

There are two different limits. The regularization parameter $\eta$
stays positive while $n$ tends to infinity. The logarithmic tail is
needed for the subsequent limit $\eta\downarrow 0$.

Write $L_{n,\eta}(z)=\frac1{2n}\sum_i\log(s_i(A_n-zI)^2+\eta^2)$.
For a unit complex number $v$, differentiate $L_{n,\eta}(rv)$ in $r$.
Jacobi's formula expresses this derivative as a normalized resolvent
trace. At positive $\eta$ the inverse is bounded. To pass to the
tree, compare the inverse at a root to its truncation on a matching
finite neighborhood, control the truncation error by a sum over
levels, then take the depth to infinity. See [TreeGreen](TreeGreen.lean),
[TraceTheorem](TraceTheorem.lean), [DerivativeBridge](DerivativeBridge.lean).

For $r>0$ the limit of the expected derivative is

$$
\frac{1}{r}\,\mathbb E\frac{r^2}{r^2+U_\eta V_\eta}
=\frac{1}{r}\,F_\eta(r).
$$

Here $U_\eta,V_\eta$ are the two independent sums in the root recursion.
The derivative does not identify an additive constant. The proof
first controls differences between shifts, not the individual
potentials. For the absolute normalization it uses the upper limit

$$
\ell_\eta(r)=\limsup_n\mathbb E\,L_{n,\eta}(rv).
$$

[Envelope.direction](Envelope.lean) shows that the result is independent
of $v$: the increment from $0$ has a limit, and the term at $0$ is bounded.
[Envelope.derivative](Envelope.lean) proves $r \ell_\eta'(r)=F_\eta(r)$.

For fixed $\eta$, resampling entries bounds fluctuations about the
mean. After removing the regularization using the [window
estimate](WindowGuide.md), differences of unregularized log potentials
identify the same deterministic function almost everywhere. On any
sequence of events whose probabilities stay bounded away from zero
one can select realizations with this property. The outer eigenvalue
estimate supplies tightness, including control of the possible single
outlier's contribution. Any two subsequential measures so obtained have
log potentials equal up to a constant almost everywhere. They are equal:
[LogUnique](LogUnique.lean) uses circular averaging and an approximate
identity to cancel that constant. Applying the selection argument to
a purported failure of weak convergence proves convergence in probability.
See [SelectSamples](SelectSamples.lean), [ESDCluster](ESDCluster.lean),
[WeakLimit](WeakLimit.lean).

Once the limit $\mu$ is fixed, [EnvelopeLimit](EnvelopeLimit.lean) gives
the absolute normalization for planar almost every $z$:

$$
\ell_\eta(|z|)\ \longrightarrow\ \int \log|z-w|\,d\mu(w).
$$

Rotating $z$ yields the same limiting potential, hence the same measure.
Circular averaging gives the one-dimensional function
$J(r)=\int\log\max(r,|w|)\,d\mu(w)$.
For $0<a<b$ one has

$$
\mu(\{|w|\le a\})\leq
\frac{J(b)-J(a)}{\log b-\log a}
\leq\mu(\{|w|\le b\}).
$$

This follows by checking the integrand for $|w|\le a$, $a<|w|<b$,
and $|w|\ge b$. Choose two such intervals, one on each side of a continuity
radius $r$, with endpoints at which the potentials converge. The
mean value theorem in the logarithmic radius identifies each
regularized secant with $F_\eta$ at an interior point of its interval.
Monotonicity of $F_\eta$ bounds its value at $r$ between the two
secants. Pass to $\eta\downarrow0$ first, then shrink the two
intervals to $r$. The result is $F_\eta(r)\to\mu(\{|w|\le r\})$. This is the input
used in the comparison of Section 6. There is no differentiation
of an almost-everywhere limit.
