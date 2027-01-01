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
[normalization argument](sdp-subspace-margins.md#two-witnesses-at-the-same-draw),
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

*Proof.* First fix $E$. In the vector case let $w$ be the projection
of $x$ onto $E$. Replace $\bar x$ in the margin by $\mu w$, keeping
$\bar t$. The norm of the change in $\bar x$ is at most $\tau$.
The minimum eigenvalue decreases by at most $B\tau$ and the primal
linear term by at most $mB\tau$. Divide the new tuple by its infinity
norm, which is at least $1-\tau$. This gives

$$
f_E\ge-\frac{\epsilon+mB\tau}{1-\tau}\ge-B^{-56},\qquad f\le B^{-56}.
$$

The [fixed-subspace proposition](sdp-subspace-margins.md) bounds the
probability for this $E$ by $n^{O(m)}W^{-(m-s)}$.

In the matrix case project $\operatorname{coef}(Y)$ onto $E$ and let
$M$ be the symmetric matrix with these projected coefficients. Then
$\|M-Y\|_F\le\tau$. Record an index $a$ with $Y_{aa}\ge1/n$.
Thus $M_{aa}\ge1/(2n)$. Put $G=M/M_{aa}$ and $w=u/M_{aa}$.
Since $\|A_i\|_F\le\sqrt n\|A_i\|_{\rm op}\le\sqrt n B$,
Cauchy–Schwarz gives

$$
\begin{aligned}
|\langle A_i,G\rangle-wb_i|
&\le 2n\big(4B^2\epsilon+\|A_i\|_F\|M-Y\|_F\big)\\
&\le 2n(4B^2\epsilon+\sqrt n B\tau)<1/2 .
\end{aligned}
$$

For each fixed index $a$, reveal all grid entries except $(U_i)_{aa}$
for $1\le i\le m$. With $C_i=A_i-(U_i)_{aa}E_{aa}$ known, the predictions
$wb_i-\langle C_i,G\rangle$ recover all $m$ missing integers by rounding.
They use $s-1$ affine coordinates for $\operatorname{coef}(G)\in E$
with $G_{aa}=1$, and at most one more for $w$. An empty slice contributes
nothing. The [integer counting rule](sdp-subspace-margins.md#a-counting-rule-for-integer-entries)
gives the same probability bound as for $x$, including the $n$ choices
of $a$. We never condition on the witnesses or on the selected index.

The [dimension-uniform count](rational-subspace-count.md) bounds the
number of choices of $E$ by $C\binom ps D^p$. Since $p\le n^2$ and
$s<m$, the binomial coefficient is at most $n^{2m}$. Sum the fixed
bounds over these choices. $\square$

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
