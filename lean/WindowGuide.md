# Reading the finite-matrix argument

This guide explains the extra argument used in the Lean development to
obtain the input about small singular values. It is not a formalization
of all the results in the papers cited below.

## What has to be shown?

Let $A$ have independent $\mathrm{Ber}(d/n)$ entries and write
$s_1\geq \dots \geq s_n$ for the singular values of $A-zI$.
For almost every fixed $z$ we need the following: given $\delta,b>0$,
we can choose a fixed $0<\alpha\leq b$ so that, for
$w=\lfloor\alpha n\rfloor+1$,

$$
\Pr\left(\max_{|J|=w}\sum_{i\in J}-\log s_i>\delta n\right)\to0.
$$

The maximum is attained at the bottom $w$ indices. The formulation
with subsets avoids any dependence on how the singular values are
listed. This is the statement called `Bottom.window`.
The exceptional set includes every eigenvalue of every finite zero-one
matrix; this countable set must be excluded because Lean sets
$\log 0=0$. [Bottom.lean](Bottom.lean) deduces the lower logarithmic
tail estimate by padding a shorter index set to length $w$ and controlling
the cost of the extra indices by a second moment.

The strategy comes from Ashwin Sah, Julian Sahasrabudhe and Mehtaab
Sawhney, [The limiting spectral law for sparse iid matrices](https://arxiv.org/abs/2310.17635v2),
especially their expansion estimates, the intermediate singular-value
argument and the walk in §§8, 12–13. The auxiliary sampling scheme,
initialization proof, numerical constants and organization of the
estimates here differ. There is no import of a formal version of their theorem.

## How the window moves

At dimension $m$ and height $j$ the window contains the singular
values numbered $m-j-w+1,\ldots,m-j$ (one-based). Its cost is

$$
-\tfrac12\log\!\left(\prod_{i=m-j-w+1}^{m-j}s_i^2\right).
$$

For example, at $m=9,w=3,j=2$ the window is $5,6,7$.
After one column and one row have been added, interlacing alone allows
us to keep $5,6,7$, now at height $3$. A successful pair of projection
tests instead permits $7,8,9$, now at height $1$, for a controlled
increase in cost. At height zero, the row test alone keeps the window
at the bottom. See [SVSlide](SVSlide.lean), [SVTests](SVTests.lean)
and [SingularWalk](SingularWalk.lean). The loss accounts for the
norm of the newly exposed entries as well as for the projection size.
Each entry is exposed only once; [PlantCharge](PlantCharge.lean)
charges the sum of these squared norms to the whole matrix.

## Why a favorable ordering is allowed

Reserve $H=\lfloor\log^2 n\rfloor$ uniformly sampled vertices for the
end. An entry incident to this set now has probability
$\sqrt{\log n}/n$ of being one. The modified law **averaged over this
random set** is close in total variation to the original law
([HeavyTV](HeavyTV.lean)). This statement is not made for a fixed set.

Before these last $H$ steps, expose $N$ selected ordinary vertices.
A clipped change of density writes the original Bernoulli row law as
a mixture, with a positive probability of obtaining a row dominated
in law by twice the product law at parameter $D/n$. Here domination
means an inequality for the probabilities of **all events**, not
coordinatewise stochastic domination. The tags select candidates
with both the row and the column of this kind. The number $N$ can
be a sufficiently small fixed fraction of $n$. See
[PlantClip](PlantClip.lean), [PlantMerge](PlantMerge.lean) and
[PlantCount](PlantCount.lean).

Conditional on the tags and the remaining base entries, fresh arrays
are independent. The initial principal block is data-dependent. This
is why the starting estimate must hold simultaneously for all large
principal blocks. Conditioning on a global expansion event would also
invalidate the independence argument. Instead, a projection test is
waived if its spread hypothesis fails. On the simultaneous regularity
event all required hypotheses hold. The exceptional event is charged
once, outside the conditional estimate.

## Starting the walk without estimating a least singular value

For $r=|z|>0$, every $m\times m$ matrix $B$ has a phase $|v|=1$ for which

$$
|\det(B-rvI)|\geq r^m.
$$

Indeed, the modulus of $\prod_i(r-u\lambda_i(B))$ at $u=0$ is $r^m$,
so it is at least that large at some $|u|=1$; take $v=u^{-1}$.
This gives a lower bound on the regularized potential at one phase.
To compare it to the desired phase, integrate the difference of the
two radial derivatives. On a neighborhood which is a tree, deleting
vertices preserves the tree description at the surviving root. The
resolvent comparison only needs bounds on the original levels.
This permits a single error estimate for all restrictions, without
a union bound over exponentially many subsets.

For fixed $\eta>0$ and all principal blocks of order $m\ge n/2$,
the starting estimate is

$$
\frac{1}{2m}\sum_i \log(s_i(B-zI)^2+\eta^2)\geq \log |z|-1.
$$

A singular value at most $\eta=\exp(-R-1)$ contributes at most $-R$
to the sum with the factor $1/2$ included. The sum of the positive
contributions is bounded by the squared Frobenius norm. First take
$R$ large enough that there are fewer than $\gamma n$ such small
singular values. Then choose the window sufficiently short. At height
$j\geq \gamma n$ all the values in the window exceed $\eta$, so the
initial cost is at most $w(R+1)$.

## Two mechanisms for spread

An exposure can fail if the relevant projection of the new column
or row is too small. A small-ball estimate is useful only if many
columns of the projection are large on coordinates that are still
random. The argument works first on the graph, and only then restricts
to the fixed core.

* For a large rank, the total squared norm of the rows of the projection
  equals its rank. Each squared norm is at most one. This supplies many
  starting coordinates; a unique-neighbor argument increases the
  number to a fixed fraction of $n$. See
  [ProjectedSpread](ProjectedSpread.lean).
* Even at rank one there is an entry of modulus at least $1/n$.
  Fix its column. Outside an exceptional null set of shifts,
  every zero-one matrix of size $k$ has an inverse estimate at $z$
  with loss at most $\exp(B k^3)$ in the norms used here.
  This advances small sets until the preceding expansion estimate
  applies. For the rectangular block one row is missing: either the
  new vertex is absent from the small set or there is a usable row
  other than that vertex. This distinction is essential. See
  [Separation](Separation.lean), [SmallSeed](SmallSeed.lean),
  [SeedPrice](SeedPrice.lean) and [EndProjection](EndProjection.lean).

Put $L=\lceil(\log n)^{7/4}\rceil$. In the first $N$ exposures the
test at height $j$ is used only when $t<N-L$ and $j>(N-t)/16$.
The threshold is $\exp(-F\sqrt{n/j})$. For the last $H$ vertices it
is $\exp(-F\sqrt n)$, even at height zero. One constant $F$ works
in both estimates. The first-stage losses sum on the scale
$\sqrt{nN}$; the last-stage losses cost $O(H\sqrt n)=o(n)$.
A missed test in the pause can increase the height by at most one.

## Where the quantifiers enter

For the prescribed $\delta$ fix $F$ and an energy constant $C$,
then take $\varepsilon$ small enough that

$$
\big(3+\log(10^6(C/\varepsilon+4C))+16F\big)\varepsilon\leq\delta.
$$

Choose $N$ with $N\leq\varepsilon^2 n$ but $\lfloor N/8\rfloor\ge
\gamma n$ for some **fixed** $\gamma>0$. Only now choose $\alpha$
using the initial width for this $\gamma$ and $\varepsilon$. Thus
$\alpha$ need not be uniform in $z$ or $\delta$, but does not depend on
$n$ or the realization. At terminal height zero, the bound applies to
every set of the prescribed size. [HeavyWindow](HeavyWindow.lean)
averages over the reserved vertices; [WindowTransfer](WindowTransfer.lean)
then returns to the iid model.
