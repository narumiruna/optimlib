# Small SDP margins with data-dependent subspaces

Use the [full grid and the original margins](sdp-diagonal-shifts.md)
$f=f_P$ or $f_D$. Put $d=n(n+1)/2$ and assume $2\le m<d$, $W\ge2$.
The [fixed-subspace bound](sdp-subspace-margins.md) needs a subspace
chosen before sampling. Here either witness may be close to a rational
subspace selected **after seeing the whole draw**. The restriction is
on its dimension and height, not on the selection rule.

Choose a deterministic $B\ge\max(16,2^n,m,W^m)$ with
$\sum_i\|A_i\|_{\rm op}\le B$ at every draw. In the primal case assume
$B^{-1}\le\|b\|_\infty\le B$; in the dual case assume
$\lambda_{\min}(A_0)\le-B^{-1}$. Use

$$
\epsilon=B^{-160},\qquad \tau=B^{-60}.
$$

For the dense rational encoding of
[Tang and Lim, (1)–(2)](https://arxiv.org/pdf/2612.27844#page=2)
with $b\ne0$ or $A_0\not\succeq0$, respectively, use [`DenseSDP.full_grid_data_bounds`](../Optimlib/Cone/PositiveSemidefinite/DenseMargin.lean)
with $B=2^{10N}$.

## The two witnesses

On a draw with $|f|\le\epsilon$, take any maximizer $(\bar t,\bar x)$
of the margin and any minimizer $(\bar Y,\bar u)$ in the corresponding
minimax identity for $f_+$. Omit unused terms, setting $\bar t=0$ in the
primal case and $\bar u=0$ in the dual case. As in the
[normalized witness API](sdp-subspace-margins.md#two-witnesses-at-the-same-draw),
put

$$
\mu=\|\bar x\|_\infty,\quad \nu=\operatorname{tr}\bar Y,\quad
x=\bar x/\mu,\quad Y=\bar Y/\nu,\quad u=\bar u/\nu .
$$

Then $\mu\ge1/(2B^2)$, $\nu\ge1/(4B^2)$, $\|x\|_\infty=1$,
$Y\succeq0$, $\operatorname{tr}Y=1$ and $\|A(Y)-ub\|_1\le4B^2\epsilon$.
Use either of the following vectors $v$ in its indicated dimension $p$:

- $v=x$, $p=m$;
- $v=\operatorname{coef}(Y)$, $p=d$, listing the diagonal and twice the
  strictly upper triangular entries. Use [`SymmetricMatrix.coef` and
  `inner_upper_coef_eq_trace`](../Optimlib/Cone/PositiveSemidefinite/Coefficients.lean)
  for these coordinates and the pairing with the undoubled upper triangle.

All distances below are Euclidean in these coordinates. For a rational
subspace $E\subset\mathbb R^p$ write $s=\dim E$ and let $h(E)$ be the
[height](rational-subspace-count.md), the volume of an integer basis
of $E\cap\mathbb Z^p$.

## Low height: count both the witness parameters and the subspace

**Proposition 1.** Fix either type of vector, $1\le s<m$ and $D\ge1$.
The probability of $|f|\le\epsilon$ and the existence of witnesses and
a rational $s$-dimensional $E$ with $h(E)\le D$ and
$\operatorname{dist}(v,E)\le\tau$ is at most

$$
n^{O(m)}D^p W^{-(m-s)}.
$$

For the vector case, choose a [maximizer](#the-two-witnesses).
Apply [`sdpPrimalMarginOn_lower_of_approx` or
`sdpDualMarginOn_lower_of_approx`](../Optimlib/Cone/PositiveSemidefinite/MarginTransfer.lean)
with the normalized vector's distance bound. Use the `_general` versions
for a different tolerance. The specializations [`primal_transfer` and
`dual_transfer`](../OptimlibTest/MatrixSubspace.lean) give
$f_E\ge-B^{-56}$ and $f\le B^{-56}$.
For a fixed real subspace, apply [`SymmetricGrid.primal_subspace_le` or
`SymmetricGrid.dual_subspace_le`](../Optimlib/Cone/PositiveSemidefinite/VectorSubspace.lean)
for the [bound](sdp-subspace-margins.md) $n^{288m}W^{-(m-s)}$.

For the matrix case, fix a real $s$-dimensional subspace $E$ before
sampling. Use [`SymmetricGrid.primal_matrix_event_le` or
`SymmetricGrid.dual_matrix_event_le`](../Optimlib/Cone/PositiveSemidefinite/MatrixSubspace.lean)
for the bound $n^{11m} W^{-(m-s)}$. Supply the operator norm bound
for all draws and, in the primal case, $B^{-1}\le\|b\|_\infty$.
The event requires $|f|\le\epsilon$ and a minimizer for $f_+$ whose
trace-normalized coefficient vector is within $\tau$ of $E$. If you
already have a trace-one matrix satisfying the residual and distance
bounds, use `expect_le_of_near_matrix` instead.

- Convert a distance bound with [`HeightRange.approximates_iff_distance_le`](../Optimlib/Analysis/HeightRange.lean).
- Use [`SymmetricMatrix.exists_diagonal_fit_le`](../Optimlib/Cone/PositiveSemidefinite/DiagonalFit.lean)
  for the error estimate, or `exists_diagonal_fit` for the strict $1/2$ threshold.
- Use [`SymmetricGrid.diagonal_predictions`](../Optimlib/Cone/PositiveSemidefinite/DiagonalPrediction.lean)
  to obtain the prediction rule for a fixed diagonal index.

For a subspace selected after sampling, [`adaptive_matrix_primal` and
`adaptive_matrix_dual`](../Examples/TangLim2026.lean) give
$n^{13m}W^{-(m-s)}$ for the matrix case when $1\le D<\sqrt{2}$.
For a general $D$, use [`RationalSubspace.expect_bounded_le_of_count`](../Optimlib/Analysis/HeightUnion.lean)
with the fixed-subspace estimate and a count of at most
$H\binom ps$ subspaces. Set $H=CD^p$ for the bound above.
For any real $D\ge1$, take $C$ from
[`RationalSubspace.exists_height_count_bound`](../Optimlib/Analysis/HeightCount.lean).
See the [counting guide](rational-subspace-count.md) for the required rank bounds.

```sh
lake env lean -DwarningAsError=true OptimlibTest/MatrixSubspace.lean
lake env lean -DwarningAsError=true Examples/TangLim2026.lean
```

In particular, for any fixed $0<\eta<1$, the event that **either** vector
admits such an approximation with

$$
s+p\log_W h(E)\le(1-\eta)m
$$

has probability at most $n^{O(m)}W^{-\eta m}$ together with $|f|\le\epsilon$.
For each $s$ use $D=W^{((1-\eta)m-s)/p}$, skipping $D<1$. For
$W\ge n^{C_\eta}$ the bound is at most $W^{-\eta m/2}$. The union over
subspaces is the finite-output principle of
[Dwork et al., Theorem 9](https://arxiv.org/pdf/1506.02629#page=8);
it is the height count that controls its cost here.

## High cost: the precision needed by the translation argument

**Proposition 2.** Take $\xi=10^{-3}$. For sufficiently large $n,m$
and $W\ge n^{C_0}$ with $C_0$ sufficiently large, the probability of
$|f|\le\epsilon$ and the existence of a pair of witnesses for which
**both** vectors have distance greater than $\tau$ from every rational
subspace of cost

$$
\log_W h(E)+0.03\dim E<\xi m
$$

is at most $W^{-\xi m/2}$. Include the zero subspace with height one.

*Proof.* This is the translation argument in
[Tang and Lim, Lemma 5, Case 1, §§4.1–4.3](https://arxiv.org/pdf/2612.27844#page=5).
We check the precision substitutions, not the other cases of that lemma.

Choose one qualifying pair at every draw in the event. For any two
such draws $U,U'$, primes denoting the second draw, the unnormalized
product estimates [(84)](https://arxiv.org/pdf/2612.27844#page=16)
and [(140)](https://arxiv.org/pdf/2612.27844#page=28) give

$$
(x')^\top(A_U-A_{U'})(Y)
\le \frac{2\epsilon}{\mu'\nu}\le16 B^4\epsilon .
$$

Indeed the omitted term on the left before division is the trace
product of two positive semidefinite matrices. This inequality holds
in both orders, as required for their (19).

In their (20), use $\tau$ in place of $R^{-T}$. For every subspace
used before the stopping cost $\xi m$, the two projection lengths
exceed $\tau$. The normalizing factors in (23)–(24) dominate those
lengths. Thus the error $R^{-8T}$ in (37) can be replaced by

$$
16B^4\epsilon/\tau^2=16B^{-36}\le B^{-35}.
$$

The group construction and rounding in (25)–(34) and
[Appendix C](https://arxiv.org/pdf/2612.27844#page=21) use the normalized
projections and the grid width, not $R$ or $T$. With their $H=W^{1/100}$
the integer in (25) satisfies $q\le H^{26m}$, whence
$q^2\le W^{0.52m}\le B$. Thus the error is at most $B^{-34}/q^2$,
negligible compared with both $H^{61}/q^2$ and $H^{72}/q^2$.
These are the separation and spacing comparisons in
[Lemma 8, (39) and the next display](https://arxiv.org/pdf/2612.27844#page=8).
The other error terms are unchanged. The same disjoint translates
and the count (40)–(43) now give the stated bound. $\square$

## The remaining range

Fix $\eta=1/2$. Outside the two events just bounded, **every** witness
pair at a draw with $|f|\le\epsilon$ has at least one vector within
$\tau$ of a rational subspace satisfying

$$
1\le s< m/30,\qquad
\frac{m/2-s}{p}<\log_W h(E)<10^{-3}m-0.03s.
$$

Use [`remaining_range`](../Examples/TangLim2026.lean) with the set of
all normalized witness pairs at the draw. Supply the exclusions of the
two events separately. The conclusion applies to **every** pair in
the set. For other pairs of Euclidean vectors with norms above $\tau$,
use [`HeightRange.remaining_range_of_pairs`](../Optimlib/Analysis/HeightRange.lean).
This is a necessary condition on the remaining draws, not a bound on
their probability.

The gap is the cost of selecting a subspace of intermediate height.
For example, for $x$ the count has a factor $D^m$, but Proposition 1
saves only $W^{m-s}$. [Tang and Lim, (44)–(45)](https://arxiv.org/pdf/2612.27844#page=9)
pay the height cost with stronger concentration estimates at several
precisions. A [record-based choice of subspace](sdp-record-precision.md)
in the [paired count](sdp-paired-count.md) covers all heights at
$O(N\log m)$ bits.
At linear precision the [budget bound](sdp-precision.md#a-cost-budget)
further requires any remaining witness pair to increase in approximation
cost between every indicated pair of scales. These are written arguments,
not Lean formalizations.
