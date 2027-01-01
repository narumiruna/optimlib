# Full-grid SDP margins at O(N log m) bits

Use the [dense rational input and independent full grid](sdp-paired-count.md).
Write $d=n(n+1)/2$, $W=2^\ell$, $N=F_{\rm data}+md\ell$. Each of
the $md$ random upper-triangle entries is uniform on the integers from
$0$ to $W-1$. Take $f=f_P$ with $b\ne0$ or $f=f_D$ with
$A_0\not\succeq0$.

**Theorem.** There are absolute positive constants $c,C_0,C_1,m_0$
such that for $m_0\le m<d$ and $W\ge n^{C_0}$,

$$
\Pr\{|f|\le 2^{-q}\}\le W^{-cm},\qquad
q=\lceil C_1 N\log m\rceil .
$$

Here $\log$ without a subscript is natural. This is a written bound
on sufficient precision. It is not an end-to-end Lean proof, an
improvement to a solver's proven running time, or a bound of $O(N)$.

The [previous proof](sdp-log-precision.md) gives a factor
$(\log m)^{1+\eta}$ for fixed $\eta>0$. Setting $\eta=0$ in that proof
would remove the slack between successive scales. Instead we change
how we choose the approximating subspace. For the new cost, the
least-dimensional minimizers on each side are nested. A given dimension
can then occur with only one selected subspace on that side. We use this fact to find a range of precisions
where fewer tests suffice. Large dimensions already pay for more tests
through the height count.

## Parameters and the two costs

Set $z=\log m$, $H=\log z$ and take $m_0$ sufficiently large. Put

$$
a=m/H,\qquad R=2^{3\lceil CN/a\rceil},\qquad K=\xi m,\qquad
\sigma=\frac{\log(z/H)}{z},\quad p=1+\sigma,\quad \alpha=1/p,
$$

$$
T=\lceil 2B(2K)^p\rceil,\qquad \epsilon=R^{-8T/3}.
$$

We take $0<\xi\le 10^{-3}$ sufficiently small and $B,C$ sufficiently
large, all absolute. In particular $H\ge2$, $K\ge2$, $0<\sigma\le1$,
$\sigma\ge H/(2z)$ and $m^\sigma=z/H$. Thus

$$
\log_2 R\ge 3Cd\ell,\qquad T\log_2 R=\Theta(Nz).
$$

It suffices to bound the event $|f|\le\epsilon$. The [normalization
and translation bounds](sdp-paired-count.md#what-changes-in-the-precision-proof)
apply: the first inequality controls the grid and dimension factors,
and $T\log_2 R/N\to\infty$ absorbs the $2^{O(N)}$ normalization loss
for both margins. For each draw in this event fix a normalized witness
pair, with $\|x\|_\infty=1$ and $Y\succeq0$, $\operatorname{tr}Y=1$.

For $v=x$ or $v=\operatorname{coef}(Y)$, use the [original cost](sdp-precision.md#a-cost-budget)

$$
C(E)=\log_W h(E)+0.03\dim E,\qquad
F_v(s)=\min_{\operatorname{dist}(v,E)\le R^{-s}}C(E),\qquad
F(s)=\min_v F_v(s).
$$

Here $E$ is rational in the corresponding Euclidean coordinates, and
$h(E)$ is the covolume of $E\cap\mathbb Z^j$ in $E$, with $j=m$ or
$d$ and $h(0)=1$. The matrix coordinates double off-diagonal entries.
If $F(T)\ge K$, use the [high-cost translation case](sdp-precision.md#size-and-transfer-estimates)
with bound $W^{-\xi m/2}$. Henceforth $F(T)<K$.

For the choice of scale only, use a penalty instead of a distance
constraint. For integers $1\le s\le T$ put

$$
G_{v,s}(E)=C(E)+\tfrac12\log_W\!\left(1+R^{2s}\operatorname{dist}(v,E)^2\right),
\qquad G(s)=\min_{v,E}G_{v,s}(E).
$$

Use [`ApproximationProfile.F_attained` and `G_attained`](../Optimlib/Analysis/ApproximationProfile.lean)
for the two minima, and `F_monotone` and `G_monotone` for monotonicity.
[`RationalSubspace.finite_height_le`](../Optimlib/Analysis/FiniteHeight.lean)
gives finiteness. For a count at fixed positive rank, use
[`RationalSubspace.exists_height_count_bound`](../Optimlib/Analysis/HeightCount.lean).
Since $\|v\|\ge1/\sqrt n$, the penalty for
$E=0$ exceeds $2K$. With $\nu=\log_W\sqrt2\le10^{-5}$ we have

$$
0.03\le G(s)\le F(s)+\nu\le K+\nu\le2K. \tag{1}
$$

Use `G_le_F_add` for the upper comparison and `G_bounds` with the
zero-subspace exclusion for the lower bound and the distance estimate.
For a winner $E$ the required tolerance is
$\operatorname{dist}(v,E)\le W^{2K}R^{-s}\le R^{-(s-1)}$.
We do not need the two minima to agree.

## Nested minimizers

Fix one $v$. At each $s$ choose a minimizer of $G_{v,s}$ of least
dimension. These subspaces increase by inclusion with $s$.

To see this, use the inner product with matrix

$$
P_s=I-\frac{R^{2s}vv^\top}{1+R^{2s}\|v\|^2}.
$$

It is positive definite. In an orthonormal basis of $E$ the determinant
of its restriction is

$$
\frac{1+R^{2s}\operatorname{dist}(v,E)^2}{1+R^{2s}\|v\|^2}
$$

by the rank-one determinant formula. Thus $G_{v,s}$ is the logarithm
of the covolume for this inner product, plus the dimension term and a
constant independent of $E$.

In any fixed inner product the covolumes obey
$h_P(U\cap V)h_P(U+V)\le h_P(U)h_P(V)$. Extend a lattice basis of the
intersection to bases on both sides, which is possible by saturation.
The combined basis, with the common part taken once, generates a
finite-index sublattice of the lattice in $U+V$. The volume gained by
appending the extra vectors of $V$ to the basis of $U$ is at most the
volume gained by appending them to the common part: each successive
orthogonal distance can only decrease. This proves the inequality.
Since dimension is modular, $G_{v,s}$ is submodular.

Use [`PenalizedMinimizer.mixed_le`](../Optimlib/Analysis/PenalizedMinimizer.lean)
with the same-scale submodularity inequality at $s$ to obtain, for $t\ge s$,

$$
G_{v,s}(U\cap V)+G_{v,t}(U+V)\le G_{v,s}(U)+G_{v,t}(V). \tag{2}
$$

For the [Topkis comparison](https://eml.berkeley.edu/~fechenique/lecture_notes/echenique_MCS.pdf#page=30),
use `IsChoice.le`, `IsChoice.unique` and `IsChoice.eq_of_finrank_eq`.
These require least-dimensional minimizers and same-scale
submodularity; the latter is not yet proved in Lean here.

## Selecting a record

Use [`RecordSelection.exists_selected`](../Optimlib/Analysis/RecordSelection.lean)
for the numerical selection step below. Supply (1), monotonicity, the
rank bounds and equal costs for charged times on the same side with
the same rank. The theorem does not establish these hypotheses for the
SDP witnesses. Its running maximum is

$$
M_0=0,\qquad M_t=\max_{1\le s\le t}s/G(s)^p.
$$

By (1), $M_T\ge2B$. Put $\chi(r)=\min(2B,\max(B,r))$. Charge time $t$
the amount $\chi(M_t)-\chi(M_{t-1})$. The charges sum to $B$. Every positively charged
time $A$ is a strict record with

$$
B\le M_A=A/G(A)^p\le 3B.
$$

Indeed $M_{A-1}<2B$ and the increase is at most $1/G(A)^p\le0.03^{-2}$
by monotonicity. Assign each such time to a winning side, breaking ties
in a fixed order and using the least-dimensional minimizer on that side.
Write $e=\dim E$, $D=h(E)$ and $\beta=C(E)$. In particular

$$
0.03e\le\beta=\log_W D+0.03e\le2K,\qquad A\ge B\beta^p,\qquad
F(s)\ge\beta(s/A)^\alpha-\nu\quad(1\le s\le A). \tag{3}
$$

The last inequality uses $s/G(s)^p\le M_A$, not an assumption on the
shape of either original cost. The approximation at this record has
error at most $R^{-(A-1)}$ by (1).

If some charged time has $e\ge z/H$, take it. Otherwise group the
charges by side and dimension. At least one group has total charge at
least $B/(10eH)$: otherwise the sum is bounded by

$$
\frac{2B}{10H}\sum_{1\le j<z/H}1/j\le\frac{2B}{10H}(1+\log z)<B.
$$

Take the **last** charged time $A$ of this group. At its first charged
time the same $E$ wins by (2), so $G$ is already at least $\beta$.
Consequently if $s\le A$ and $G(s)<\beta$, all this group's charges
occur after $s$. They sum to at most $\chi(M_A)-\chi(M_s)\le M_A-M_s$,
even if other groups also receive charges between $s$ and $A$. Thus

$$
s/G(s)^p\le M_s\le M_A-B/(10eH)\le(1-\delta_0)M_A,
\qquad \delta_0=1/(30eH).
$$

Combining the cases $G(s)<\beta$ and $G(s)\ge\beta$ and using
$u^\alpha\ge u$ on $[0,1]$ gives the extra estimate for small dimension:

$$
F(s)\ge\beta\min\{1,s/((1-\delta_0)A)\}-\nu. \tag{4}
$$

In particular a whole interval before $A$ is available at essentially
full cost. The record values and charges need not be encoded. The two
scale grids below depend only on $A,e,D$, the side and the input sizes.
The alphabet exponents also use the [already counted minor](sdp-paired-count.md#counting-the-labels-as-independent-observations)
$K_0$, which determines the alphabet.

## What the two counts require

First check the complementary basis needed to split the grid.
[Tang and Lim, Lemma 10](https://arxiv.org/pdf/2612.27844#page=17)
assumes a minimizer of the constrained cost. Its short-basis estimate
for the lattice in $E$ holds for every rational subspace. For the
complementary basis in (91a)–(91b), the proof uses minimality only to
rule out a rational superspace $E'\supseteq E$ with $C(E')<C(E)$.
Use [`PenalizedMinimizer.cost_le_of_le`](../Optimlib/Analysis/PenalizedMinimizer.lean)
for the comparison $C(E)\le C(E')$ under penalized minimality.

Since $e\le2K/0.03<m<d$, the proof gives the same complementary basis
with entries bounded by $W^{0.08}$ and smallest singular value at least
one. Choose it using only $E$, before the independent grid tests. This
justifies [Lemma 11](https://arxiv.org/pdf/2612.27844#page=18) and the
inverse bounds in both tests without assuming $F_v(A)=\beta$.

Use the [shared fitted models and row bound (1)](sdp-log-precision.md)
and the [paired count](sdp-paired-count.md). We specify all changes to
their schedules. Denote the base of the fits by $R_*$ and the selected
precision in this base by $P$. Require $R_*^{-P}\ge R^{-(A-1)}$ so the
projection and normalized product errors still fit. The forward and
reverse tolerances are $R_*^{-s_i+40}$ and $R_*^{-P+s_i+2g_i+40}$.
Write $u_i'$ for the fraction of $\beta$ guaranteed by the forward
cost estimate, $u_0'=0$, $u_L'=1$. The tests need

- forward and reverse fresh probabilities at most $W^{-\phi_i}$ and
  $W^{-\psi_i}$, with $\phi_i=\beta u_i'+0.04$ and
  $\psi_i\ge\beta(1-u_{i-1}')+0.03$;
- at most $W^{\beta(1-u_i')+0.001}$ labels per forward interval of
  length ten times the tolerance, and at most one at the last stage.

For both claims the relevant integer cost indices are
$\lfloor s_i-41\rfloor-1$ and $\lfloor P-s_i-2g_i-41\rfloor-1$ in base
$R_*$. Use [Tang and Lim, Lemma 12](https://arxiv.org/pdf/2612.27844#page=18)
with its $0.06$ extra exponent and [(125)–(129)](https://arxiv.org/pdf/2612.27844#page=26)
with the $0.025$ gap for a nontrivial label interval. The latter proof
uses only the height and the approximation to $E$, not its optimality
for a constrained minimum: in (129) the upper exponent is
$\beta-F_Y(\text{cost index})-0.025j$ for difference rank $j\ge1$.
The larger allowance $D\le W^{2K}$ still fits the distance estimate
(128), since $d\ge m$ and $\log_2 R\ge3Cd\ell$. When $R_*=R^\lambda$,
cost index $t$ means the original $F(\lambda t)$. In the matrix case
$E$ is admissible at every such index, so $F_Y(\lambda t)\le\beta$.

For alphabet size $Q$ use $b_*=\log_W Q\le\beta-0.029e$. At intermediate
stages take $q_i^*=b_*-\beta(1-u_i')-0.001$ if this is at least $0.001$,
and zero otherwise. Put $q_0^*=0$, $q_L^*=b_*$. Use the [rounding and
removal of duplicate exponents](sdp-log-precision.md#a-schedule-with-a-logarithmic-number-of-stages),
keeping $q_L^*$ exact. As there, $L=O(\log m)$ suffices for separation.
The preceding inequalities give (4) of that proof after rounding, with
$0.028$ for paired vector tests, $0.039$ at the last forward test and
$0.026$ per extra matrix position.

## Large dimension: retain the power schedule

If $e\ge z/H$, use $R_*=R$, $P=A-1$ and the [power grid](sdp-log-precision.md#a-schedule-with-a-logarithmic-number-of-stages)
with exponent $p$, replacing its selected precision by $P$. Thus
$s_i=Pu_i$ for $i<L$, $s_L=P-100$, and

$$
\kappa=\min(1/4,1-2^{1-p},2^{1-\alpha}-1),\quad
g_i=(\kappa/2)P\min(u_i,1-u_i),\quad u_i'=u_i^\alpha,
$$

$$
\psi_i=\beta(1-u_i-2g_i/P)^\alpha+0.04.
$$

Here $L=O((1+\log\log(2+\beta))/\sigma)=O(z)$ and $\kappa\gg H/z$.
Since $P\ge B\beta^p/2$, the first interior scale exceeds $500$ for
large absolute $B$. For (3) the forward and reverse cost indices differ
from $Au_i$ and $A(1-u_i-2g_i/P)$ by at most $151$, including the
endpoints. The loss is at most
$\beta(151/A)^\alpha+\nu\le(151/B)^\alpha+\nu<0.001$. The [chord
inequalities](sdp-coefficient-budgets.md#reserving-room-for-large-coefficients)
give the required pairing unchanged.

The distinguished variable count is $k=O(e+1+a)$, since fixed matrices
of weight above one have total weight $O(a)$. In this case

$$
kL=O(em),\qquad O(a/\kappa)=O(mz/H^2)=o(em).
$$

The latter is the entire exponent cost of the large fixed coefficients
by [(5) of the logarithmic proof](sdp-log-precision.md#charging-large-fixed-entries-uniformly).
Unlike that proof we only need this cost to be small compared to $em$,
not to $m$.

## Small dimension: use the interval before the record

If $e<z/H$, put

$$
\delta=\delta_0+10^{-4}/\beta,\quad L=\lceil4/\delta\rceil,\quad
\lambda=\lfloor\delta A/1000\rfloor,\quad R_*=R^\lambda,\quad
P=\lfloor(A-1)/\lambda\rfloor.
$$

We have $0<\delta<1/10$, $L=O(eH)=O(z)$, and
$\delta A\ge10^{-4}B\beta^{p-1}\ge 3\cdot10^{-6}B$ by (3).
Thus $\delta A/2000\le\lambda\le\delta A/1000$ for large $B$.
Replacing $\delta_0$ by $\delta$ on the right in (4) costs at most
$\beta(\delta-\delta_0)/(1-\delta_0)<0.0002$: the difference between
the two clipped lines is largest at $s=(1-\delta)A$.

Use a uniform grid in the new base, without a coefficient reserve:

$$
s_i=\left\lfloor\frac{(1-\delta)A\,i/L+\delta A/4}{\lambda}\right\rfloor,
\qquad g_i=0,\qquad u_i'=i/L,\qquad
\psi_i=\beta(1-(i-1)/L)+0.04\qquad(1\le i\le L).
$$

The grid is increasing since $L\le5/\delta$. In particular $s_1\ge249$
and $P-s_L\ge 748$. For every $i$ the two cost indices satisfy

$$
\begin{aligned}
\lambda(s_i-42)&\ge (1-\delta)A\,i/L+\delta A/4-43\lambda
                 \ge (1-\delta)A\,i/L,\\
\lambda(P-s_i-42)&\ge (1-\delta)A(1-i/L)+3\delta A/4-43\lambda-1
                 \ge (1-\delta)A(1-(i-1)/L).
\end{aligned} \tag{5}
$$

The last comparison uses $1/L\le\delta/4$. Thus (4) gives both cost
bounds with loss less than $0.001$. In particular $F_Y$ at the last
forward cost index is at least $\beta-0.001$ in the matrix case. The
last threshold need not equal $P-100$: [pivot truncation and the two
column estimates](sdp-paired-count.md#two-factorizations-and-a-common-count)
use $s_L\le P-100$, and label uniqueness was just checked separately.
The initial pivot still exceeds $R_*^{-s_1}$. Both tolerances decrease
in their test orders, and $s_i+g_i$ and $s_i+2g_i$ increase.

For clarity, the scale change applies only to the low-cost counts, not
to translation or witness normalization. We have $P\lambda\le A-1\le T$;
use the normalized error bound $R_*^{-P}$ and the regularizations with
$P$ in place of the selected precision. Every occurrence of $T$ in the
[column error estimate (4)](sdp-paired-count.md#why-each-direction-removes-a-parameter)
can also use $P$, since $P-s_i\ge100$. All dimension, random grid and
label bounds remain valid with the larger base. The residual transfer
in the row bound still uses mesh error $W^{-4m}$. Keep $tA_0$ exact.

Recompute the weights in base $R_*$. If $z_j$ is the largest absolute
fixed entry of matrix $j$, let $w_j^*=\log_{R_*}z_j$ for $z_j>R_*$ and
zero otherwise. Let $k_{\rm exc}$ count the positive weights. The sum
of the numerator bit lengths gives

$$
k_{\rm exc}\le \frac{N}{\log_2 R_*}\le \frac{m}{3CH\lambda},\qquad
\frac{\beta}{\lambda}\le\frac{2000\beta}{\delta A}=O(eH/B).
$$

For the second estimate use $\beta^{1-p}\le 1/0.03$. The [vector and
matrix row models](sdp-coefficient-budgets.md#four-row-models) and the
[shared label and column fits](sdp-log-precision.md#sharing-the-fitted-variables)
therefore use $k=O(e+1+k_{\rm exc})$ distinguished variables and
$kL=O(em)$. Here $eH<z\ll m$. With $g_i=0$ retain all exceptional
matrices in the reverse and label fits. The forward fits retain only
those with $w_j^*>P-s_i$. The loss is at most a constant times
$k_{\rm exc}(\beta+1)$, by summing the increments in each test. Since
$\beta\ge0.03$, this is $O(em/(CB))$, with an absolute implied constant.
No factor of $L$ occurs in this exponent.

## Summing the probabilities

For either schedule the [shared row bound](sdp-log-precision.md#a-row-bound-with-linear-dependence-on-the-number-of-stages)
now costs $n^{O(kL)}\exp(O(ML))\le n^{O(em+J)}$ per application:
$M=O(m+J)$, $L=O(\log m)$, $m<n^2$ and $kL=O(em)$. Here $J$ is the
[projected position count](sdp-paired-count.md#two-factorizations-and-a-common-count)
for the matrix case and zero for the vector case. The pivot and minor
counts fit the same prefactor since $r^2\le2J$ for the retained matrix
pivots and $L^2=O(m)$. In particular there is no loss exponential in
$d$ when $n\gg m$ and $J$ is small.

The [vector and matrix summations](sdp-log-precision.md#total-probability)
use the rounded inequalities above. In the vector case $D^m$ costs
$m(\beta-0.03e)$ against at least $m(\beta+0.028)$ before losses.
In the matrix case the first $m$ positions cost at most $mb_*$ against
$m(\beta+0.039)$, and each further position saves at least $0.026$.
The other exponent losses are $O(e\beta)$ and the fixed-coefficient
costs just estimated. Count $A\le T=O(m^2)$, $e$ and the side, and
at most $W^{4K}$ values of $D^2$. In particular we do not count flags,
penalty values, or histories of the running maximum. As before take
unconditional unions over the records and use the uniform conditional
bound on the second grid after fixing the first. Apart from the
$n^{O(em+J)}$ factor the resulting exponent of $W$ is bounded by

$$
-0.026em-0.026(J-m)_++O(e\xi m)+O(em/(CB))+o(em).
$$

Choose $\xi$ small, then $B,C$ large, followed by $C_0,m_0$ large.
All constants above are absolute. Since $J\le m+(J-m)_+$, the grid
hypothesis absorbs the prefactor, including the comparison and Gaussian
averaging constants. Adding the high-cost event gives $W^{-cm}$ for
some $c>0$. Finally $-\log_2\epsilon=O(N\log m)$, as required. $\square$

## Related results

- [Tang and Lim, Lemma 5 and (16a)](https://arxiv.org/pdf/2612.27844#page=4)
  use the constrained costs and one global minimum of a score. Their
  [Lean score comparison](https://github.com/TTYmath/SDPFeasibility_Lean/blob/0c41fec78ee01ededc0bfe4387f330e11d06c3a5/SmoothedSDP/Scales.lean#L45)
  and [paired exponents](https://github.com/TTYmath/SDPFeasibility_Lean/blob/0c41fec78ee01ededc0bfe4387f330e11d06c3a5/SmoothedSDP/Scales.lean#L262)
  use the eighth root. Here the constrained costs still control fresh
  rows, but a different cost selects a record, and (4) is needed when
  the dimension cannot absorb the original number of stages.
- [Breuillard and de Saxcé, Lemma 2](https://arxiv.org/pdf/2101.04055#page=7)
  and [Proposition 1](https://arxiv.org/pdf/2101.04055#page=8) obtain
  a filtration from a single submodular function on subspaces. Here
  the metric changes with $s$. The inclusion in (2) uses decreasing
  differences between two costs, not just submodularity at each scale.
- [Echenique, Theorem 43 and Corollary 45](https://eml.berkeley.edu/~fechenique/lecture_notes/echenique_MCS.pdf#page=29)
  and [MathEconLib's formal comparison](https://github.com/matheconlib/matheconlib/blob/830ae6b911fd687c33b2ab08622a62d09da98cd5/MathEconLib/ComparativeStatics/MilgromShannon.lean#L181)
  cover the monotone choice once the order hypotheses hold. They do not
  supply the metric identity, the harmonic sum over records, or the
  estimates on precision and the number of fitted parameters.
