# Full-grid SDP margins with a logarithmic precision overhead

Use the [paired-count hypotheses](sdp-paired-count.md). In particular
$d=n(n+1)/2$, $W=2^\ell$, $N=F_{\rm data}+md\ell$ is the dense binary
input length, and all $md$ random upper-triangle entries are independent
uniform integers from $0$ to $W-1$. Use $f_P$ with $b\ne0$ or $f_D$
with $A_0\not\succeq0$.

**Theorem.** Fix $0<\eta\le1$. There are positive constants
$c,C_0,C_1,m_0$ depending only on $\eta$ such that, for
$m_0\le m<d$ and $W\ge n^{C_0}$, either margin satisfies

$$
\Pr\{|f|\le2^{-q}\}\le W^{-cm},\qquad
q=\left\lceil C_1N(\log m)^{1+\eta}\right\rceil .
$$

Unsubscripted logarithms are natural. For example, $O(N\log^2 m)$
bits suffice with absolute constants. This is a written proof, not a
Lean formalization or a bound on the time to solve the SDP. It does
not establish $O(N)$ bits. A [different choice of subspace](sdp-record-precision.md)
reduces the sufficient precision to $O(N\log m)$ with absolute constants
under the same hypotheses.

The [previous theorem](sdp-paired-count.md) allows any fixed positive
power of $m$. Substituting a vanishing exponent there is not valid:
the constants in the row count and the grid hypothesis would change.
Here we allow $L=O_\eta(\log m)$ stages. We first reduce the cost of
counting candidates at these stages, then show how to share parameters
between them. Both changes are needed to keep $C_0$ independent of $m$.

## A row bound with linear dependence on the number of stages

Use the [fitted-row hypotheses](sdp-coefficient-budgets.md#counting-only-the-parameters-of-a-row-test)
with $1\le M\le n^2$ rows, $W\ge2$, sufficiently large $m<d$ and the
following changes:

1. Use $L=O_\eta(\log m)$ stages. The positive tolerances $\rho_i$ need
   only be nonincreasing. Keep $p_0=1$, $1/2\ge p_1\ge\cdots\ge p_L\ge W^{-m}$.
   If $L>1$, assume $p_{i-1}/p_i\ge (L+1)^4$ for every $i$.
2. The fits for each successful sample use **one** tuple of $O(M)$
   variables, with at most $k$ distinguished variables. At stage $i$
   all its row functions together use a fixed subset of at most $d_i$
   variables. These subsets need not be nested. Retain the polynomial
   degree bounds and the denominators in distinguished variables only.

As before, target residuals have magnitude at most $\rho_L/4$ on the
sample; with the targets frozen, a fresh row passes at $5\rho_i$ with
probability at most $p_i$. The affine coefficients of the stage-$i$ fits,
including the constants, differ from the targets by at most $R^{-10}\rho_i$.
The augmented rows have norm at most $R$, where $R\ge W^m$.
The probability of such a fit is at most

$$
n^{O(kL)}\exp(O(ML))\prod_{i=1}^L(p_i/p_{i-1})^{(M-d_i)_+}. \tag{1}
$$

Constants in the two prefactors are uniform for the stated size and
degree bounds. The argument also works conditionally on independent
data. We give the changes to [Tang and Lim, Lemma 14](https://arxiv.org/pdf/2612.27844#page=23).

### One domain and one list of candidates per selection

Let $a_{ij}$ be the affine coefficient vector for row $j$ at stage $i$.
Use a box, a positive lower bound on the squared product of all
denominators, and **one inequality per row**:

$$
\sum_{i<L}\frac{\|a_{i+1,j}-a_{ij}\|_2^2}{\rho_i^2}\le R^{-12}
\qquad (1\le j\le M).
$$

The left side at a fit is at most $4LR^{-20}\le R^{-12}$ since
$L=O_\eta(\log m)$ and $R\ge 2^m$, independently of $M$. The support
is finite, so choose the box and denominator bound to preserve one tuple
per successful outcome. After clearing denominators this domain has
$O(M)$ inequalities with
degrees $n^{O(1)}$ in the distinguished variables and $O(1)$ in the
others. The transfer error at an augmented row is at most
$R^{-5}\rho_i\le W^{-4m}\rho_i$. The finest fit passes (113), since its
error on any possible row is at most $R^{-9}\rho_L$.

In [the multiplier count (122)](https://arxiv.org/pdf/2612.27844#page=25),
clear each sampled or auxiliary test using **its own** denominator.
At induction step $i$ even the coarser tests use stage $i$ functions.
The active row gradients therefore span at most $d_i$ dimensions. The
independent-gradient argument selects at most $d_i$ row occurrences.
There are $2^{O(M)}$ choices of active domain constraints. The multiplier
system has $O(M)$ variables, of which at most $k$ are distinguished.
The same two-degree Bézout estimate gives $n^{O(k)}\exp(O(M))$
candidates per choice of the selected rows, including domain choices.
Use simultaneous shifts and a common limiting subsequence as in the
fitted-row proof. In particular no factor for the size of the support
of unselected rows occurs.

### Fewer auxiliary rows at coarser tolerances

Use [(115)–(117)](https://arxiv.org/pdf/2612.27844#page=23) with mesh
error $W^{-4m}$ and mesh denominator $M_{\rm mesh}=\lceil1/p_L\rceil$.
Since $M_{\rm mesh}\le 2W^m$, we still have $2LW^{-4m}<1/M_{\rm mesh}$
and $LW^{-4m}<1$. Transferring an upper test from scale $i$ to $i-1$
needs only $\rho_i\le\rho_{i-1}$:
the slack increases by one mesh error. The probability $b_{ih}$ of
failing a lower test at scale $h\le i$ bounds the upper pass probability
by $b_{ih}+p_h$, and $b_{i-1,h}\le b_{ih}$ for $h<i$ at the transferred
point.

Instead of $i\lceil2M/p_h\rceil$ auxiliary rows at each $h\le i$,
use, for $t=i-h$,

$$
w_t=(t+1)^2,\qquad
N_{ih}=\left\lceil\frac{4M}{p_h}\left(2-\frac{1}{t+1}\right)\right\rceil,
\qquad N_{h-1,h}=0.
$$

Then $N_{ih}p_h\le9M$. If $0\le g_h\le M$ rows have been selected
from this group, then

$$
N_{ih}-N_{i-1,h}-g_h\ge M/(w_t p_h). \tag{2}
$$

Use [`AuxiliaryRows.increment` and `count_mul_le`](../Optimlib/Analysis/AuxiliaryRows.lean)
for (2) and the count bound. Supply the separation and probability
bounds as `AuxiliaryRows.Schedule`. The separation condition does not
apply when $L=1$.

In [(118)](https://arxiv.org/pdf/2612.27844#page=24) use the weight
$\prod_{h\le i}(1-b_{ih})^{N_{ih}}$ in the supremum and call the
result $P_i(I)$. Here each listed row draws its index uniformly from
$1,\ldots,M$, then draws from that law and uses the independent mesh
threshold. A list $I$ has at most $M$ such rows with assigned scales
$1\le h_r\le i$. For $B=n^{O(k)}\exp(O(M))$ the new induction is

$$
P_i(I)\le B^i\prod_{r\in I}(p_{h_r}w_{i-h_r})
\prod_{a=1}^i(p_{a-1}/p_a)^{\min(M,d_a)}. \tag{3}
$$

At stage zero use $P_0=1$, with all list factors one. For $d_i\ge M$
transfer the list directly, decreasing scale $i$ to $i-1$. The weight
can only increase on transfer and the old list factors increase by at
most $(p_{i-1}/p_i)^M$ in total. For $i=1$ use $P_0=1$ directly.

Otherwise introduce the $N_{ih}$ independent lower tests. As in the
original induction, the expected supremum is at most the probability
that all listed and auxiliary tests can be met. The candidate argument
needs at most $d_i$ tight rows. Fix a selection of row occurrences
before exposing their observations and sum over the selections below.
Do not condition on which tests were tight. For each candidate, if
$j_h$ listed rows at scale $h$ are unselected, the
remaining pass probability at this scale is at most

$$
(b_{ih}+p_h)^{j_h}(1-b_{ih})^{N_{ih}-g_h}
\le (w_t p_h)^{j_h}(1-b_{ih})^{N_{i-1,h}}.
$$

Use `AuxiliaryRows.weighted_step` at each scale or `weighted_product`
for their product.
Tight lower tests pass the corresponding upper tests. Transfer all
selected rows to stage $i-1$ with scales capped at $i-1$. The remaining
weight is bounded by the preceding supremum. Average over the selected
observations and apply (3) at $i-1$.

To see why summing the selections now costs only $\exp(O(M))$, put
$z=p_{i-1}/p_i$. Reserve one factor $z$ from (3) for **each** selected
row, at most $d_i$ of them. A selected listed row costs at most its
current list factor times $z$: at $h=i$ this is equality and at $h<i$
its weight decreases. For a selected auxiliary row the factor left
after division by $z$ is

$$
\begin{cases}
p_i,&h=i,\\
p_h w_{i-1-h}/z\le p_h/(L+1)^2,&h<i.
\end{cases}
$$

Use `AuxiliaryRows.selection_sum_le` and `selectionBound_le` for
the $\exp(18M)$ bound on the sum over auxiliary subsets.

There are at most $2^M$ choices of listed rows. This proves (3).
Initially take $M$ rows all at scale $L$. Use `AuxiliaryRows.bounds`
for the distinct-index cost, initial weight and the estimates above.
This theorem does not supply the induction on fitted rows in (3).
The powers of $p_i$ telescope as in (120), proving (1).

## A schedule with a logarithmic number of stages

Put

$$
a=m/\log m,\qquad R=2^{3\lceil CN/a\rceil},\qquad
\sigma=\eta\frac{\log\log m}{\log m},\qquad p=1+\sigma,\qquad
\alpha=1/p,\qquad K=\xi m.
$$

Fix $0<\xi\le10^{-3}$ sufficiently small as in the final count.
Take $m_0$ large so $0<\sigma\le1$, $K\ge2$. With large absolute
constants $C,C_2$, use

$$
T=\lceil C_2K^p\rceil,\qquad \epsilon=R^{-8T/3}.
$$

Since $m^\sigma=(\log m)^\eta$, the bit cost is
$-\log_2\epsilon=O(N(\log m)^{1+\eta})$. Moreover
$\log_2R\ge3Cd\ell$ and $T\log_2R/N\to\infty$ uniformly. The
[normalization, dual eigenvalue and translation estimates](sdp-paired-count.md#what-changes-in-the-precision-proof)
therefore still apply. Retain the same weights $w_h$ of the fixed
matrices, with $\sum_h w_h=O(a)$ and $k(g)=\#\{h:w_h>g\}$. Keep
$tA_0$ exact in the dual fits.

Use the [witness costs](sdp-precision.md#a-cost-budget) with the new
$R,T$. If $F(T)\ge K$, apply the high-cost translation bound. Otherwise
minimize **just** $F(s)^p/s$ over integers $1\le s\le T$.
The exponential factor in the [old score](sdp-precision.md#choosing-the-precision-from-the-cost)
controlled the total number of intermediate label lists. The paired
count no longer uses those lists. At a minimizing scale $A$ put
$\beta=F(A)$ and take a cheapest subspace of dimension $e$ and height
$D$. Then

$$
0.03e\le\beta=\log_W D+0.03e<K,\quad A\ge C_2\beta^p,\qquad
F(s)\ge\beta(s/A)^\alpha\quad(1\le s\le A).
$$

Use [`PrecisionScore.exists_power_selected`](../Optimlib/Analysis/PrecisionScore.lean)
with $C_2K^p\le T$ for the bounds on $A$ and $F(s)$.

Use the [symmetric grid](sdp-precision.md#a-grid-that-depends-on-the-selected-cost)
from $1/2$ by successive $p$th powers down to the first value at most
$r_0=0.001/(1+\beta)$, with its reflection and endpoints. The number
of powers is at most $1+\log(\log(1/r_0)/\log 2)/\log p$. Thus
$L=O_\eta(\log m)$, since $\log p\ge\sigma/2$. As $r_0^p<u_1$,
$Au_1>C_2(0.001\beta/(1+\beta))^p$. Choose $C_2$ uniformly for
$1<p\le2$ so $Au_1\ge500$ and $\beta(150/A)^\alpha\le0.001$.

Use $s_i=Au_i$ without rounding for $i<L$ and $s_L=A-100$. Keep
$\kappa=\min(1/4,1-2^{1-p},2^{1-\alpha}-1)$ and
$g_i=(\kappa/2)A\min(u_i,1-u_i)$. The quantities $s_i,s_i+g_i,s_i+2g_i$
are increasing, including the last step. No minimum interior gap is
needed in (1). All interval estimates in the two preceding proofs use
the floor of the scale in the exponent of $R$ **when invoking an
integer cost index**. The shifts $s_i-41$ and $A-s_i-2g_i-41$ before
taking that floor leave the cost index within $150$ of its target,
including the endpoints. The label argument uses $\lfloor s_i-41\rfloor-1$.
The same power estimate therefore loses at most $0.001$.

Use the [paired exponents](sdp-coefficient-budgets.md#reserving-room-for-large-coefficients)
$\phi_i,\psi_i$ and the [alphabet exponents](sdp-paired-count.md#counting-the-labels-as-independent-observations)
$q_i^*$ before rounding. In the respective test orders round down to
multiples of $0.001$, except for the final alphabet exponent
$q_L^*=b=\log_W|\mathcal Q|$, which stays exact. Use hats for the
result. The preceding alphabet exponent is at most $b-0.001$ if it is
positive. Omit any initial zeros, and in each run of equal positive
exponents use the **first** stage only. Each positive increment still
uses its original model and tolerance. If the finest stage is dropped,
the target passes at the retained, larger tolerance.
After deletion the probability ratios are at least
$W^{0.001}\ge(L+1)^4$ for large $m_0$, except possibly for a single-stage
alphabet test, where $1/|\mathcal Q|\le1/3$. All finest probabilities
are at least $W^{-m}$, so (1) applies.

The rounded increments vanish at all indices removed by this rule.
Use [`PairedSavings.rounded_gaps`](../Optimlib/Analysis/PairedSavings.lean)
with (2) of the coefficient proof and (6) of the paired count.
For the rounded sums use `rounded_netCharge_le` and `rounded_exponent_le`,
with $\widehat\phi_0=\widehat q_0^*=\widehat\psi_{L+1}=0$,

$$
\widehat\phi_{i-1}+\widehat\psi_i\ge\beta+0.028,
\quad \widehat\phi_L\ge\beta+0.039,\quad
b-\widehat q^*_{i-1}\le\widehat\psi_i-0.026.
\tag{4}
$$

### Charging large fixed entries uniformly

The constants for individual entries in the old proofs are not uniform
in $\sigma$. Here $\kappa\ge c_*\sigma$ for an absolute $c_*>0$, by
concavity of $1-2^{-\sigma}$ on $[0,1]$ and
$2^{1-\alpha}-1\ge (\log 2)\sigma/2$. For each positive weight $w>1$,

$$
\sum_{i:w>A-s_i}\Delta\widehat\phi_i+
\sum_{i:w>g_i}(\Delta\widehat\psi_i+\Delta\widehat q_i^*)
=O(w/\kappa), \tag{5}
$$

where the $\psi$ increments run in reverse. Indeed for
$w\ge\kappa A/4$ use the totals $O(\beta+1)$ and $\beta\le(A/C_2)^\alpha$.
Otherwise put $v=2w/(\kappa A)<1/2$. The selected indices lie in a
prefix and a suffix with $\min(u_i,1-u_i)<v$. The forward $\phi$ sum
uses only a suffix. Each tail costs $O(1+\beta v^\alpha)$: on the
left use $u_{j+1}=u_j^\alpha$ at the last selected index and on the
right use $1-u_{j-1}=(1-u_j)^\alpha$ at the first, or $\beta u_1\le0.001$
for the final singleton. These are the telescoping estimates used for
(3) of the coefficient proof and just before (7) of the paired count.
Rounding changes only the endpoints of each contiguous tail. Since
$\beta v^\alpha\le(2w/(C_2\kappa))^\alpha$ and $w/\kappa>1$, this gives
(5). Summing over the fixed matrices gives a total exponent loss of

$$
O(a/\kappa)=O_\eta(m/\log\log m)=o(m).
$$

## Sharing the fitted variables

It remains to justify the common tuple in (1). In all applications we
retain the old stage counts. We need $O(M)$ variables altogether, with
only $O(e+1+a)$ distinguished variables. The factors in the row models
use rational functions of polynomial degree in the distinguished
variables and bounded degree in the others.

### Vector fits and the matrix row fit

For the [vector block test](sdp-coefficient-budgets.md#vector-subspace-block-test-on-v)
keep the $e$ coordinates of $x_0$, $t$ in the dual case, all $c_h$
with $w_h>0$ and the triangular factor $C_*$. A stage uses only its
retained $c_h$ and the first $k_*-j_i$ columns of $C_*$.

For the [vector row test](sdp-coefficient-budgets.md#vector-subspace-row-test-on-p)
keep the coordinates of $x_0$, the $c_h$, and $u$ in the primal case
or $t$ in the dual case. Also keep the largest required trailing
symmetric block of $Y$ and one scalar for each $\langle\bar A_h,Y\rangle$
with $w_h>0$. Each $M_i$ is a trailing subblock. Each stage uses only
its specified corrections. Skip the terminal segment with $j_i=k_*$
even if it has positive increments: $h_i=H_*\ge m$ leaves zero excess
equations there.

For the [matrix row test](sdp-coefficient-budgets.md#matrix-subspace-row-test-on-v)
share $\theta$, $u$ in the primal case, and the exceptional fixed parts. These
fits agree with the old ones at the sample. None requires a new copy
of a block for each tolerance. Here $M$ is comparable to $m$.

### Shared coordinates for affine spaces

The two remaining tests have stage-dependent subspaces. We use a
linear map whose **first** $h$ rows serve as coordinates for an
$h$-dimensional affine space $z_0+U$ in $\mathbb R^s$, $s\le n$.
For $z$ near this space let $z'$ be the unique point in it satisfying
$G_{1:h}z'=G_{1:h}z$. If $G_{1:h}|_U$ is invertible, then

$$
\|z'-z\|\le(1+\|(G_{1:h}|_U)^{-1}\|\,\|G_{1:h}\|)
\operatorname{dist}(z,z_0+U). \tag{6}
$$

Subtract a nearest point and apply the inverse on $U$. For $h=0$ use
the unique point with no measurements. For $h=s$ the reconstruction
is exact. For a basis matrix $C$ of $U$ whose entries are rational
functions of the model parameters, use
$z'=z_0+C(G_{1:h}C)^{-1}(G_{1:h}z-G_{1:h}z_0)$. Here the measurement
values, not $z$, are model variables. No orthonormal basis needs to
be computed in the model.

In the [Gaussian averaging step](sdp-paired-count.md#a-rational-factorization-with-no-permutation-cost)
first fix the good half and its matrix. For each of the next two
applications choose a separate standard Gaussian coordinate matrix per
column and size, using the same matrix at every stage of that column.
For a fixed surviving witness and an orthonormal basis of $U$, the
restriction in (6) is a square matrix of independent standard Gaussians.
As in (3) of the paired proof, with failure probability $O(n^{-7})$
its determinant has magnitude at least $n^{-8h}$. The full coordinate
matrix has norm at most $n^3$ except with probability $O(n^{-4})$ by
its second moment. Thus the multiplier in (6) is $n^{O(n)}$ at most,
by the determinant and the upper singular value bounds. A union bound
over $O(nL)$ applications for that witness costs less than $1/2$.
Average over the finite set of witnesses again to fix all coordinate
matrices good for at least half the remaining draws. Only the chosen
witnesses need these inequalities. This is one more factor two, not a
conditioning of the independent rows. The subspaces depend on the
original draw and its first factorization, not on these new matrices.

### Labels of the matrix witness

Use [the corrected columns in (4)–(5)](sdp-paired-count.md#why-each-direction-removes-a-parameter).
At column $l\le r_i$, the last $n-l$ coordinates of $v_l$ are within
$R^{-s_i-3}/\delta_l$ of the affine solution space of dimension
$h=n-l-b_{il}$. Keep the first $n-l-b_{Ll}$ measurements of the true
tail in one tuple and one pivot $\delta_l$. Use only the first $h$
measurements and the pivot at stage $i$. Solve the restricted equations
and the measurement equations together, a square nonsingular system
at the fit. This is rational in the retained coordinates of $x$ and
$t$, and affine in the measurement values. By (6), the correction is
at most $R^{-s_i-2}/\delta_l$, since $n^{O(n)}\le R$. For the column
change $\Delta v_l$ this gives $\|\Delta v_l\|\le R^{-2}$ and

$$
\delta_l\|\Delta(v_lv_l^\top)\|_F
\le \delta_l\|\Delta v_l\|(2R+R^{-2})
\le R^{-s_i-2}(2R+R^{-2}).
$$

Sum over at most $n$ columns and add the truncation error $nR^{-s_i}$.
The error in (5) of the paired proof is still at most $R^{-s_i+4}$.
Thus the affine target error fits $R^{-10}\rho_i$. The ordinary degree
is at most three.

There are $J=D_L$ ordinary parameters over all columns, of which only
$D_i$ enter a stage. Include $\theta,t$ and all $k(0)$ large coordinates;
only $k(g_i)$ of the latter occur there. The [compression to a fixed
subset](sdp-paired-count.md#reducing-the-number-of-positions-tested)
uses the same final dimension, separation inequalities and choice of
$M=\min(d,J+e+1+k(0))$. Thus there are $O(M)$ variables even if $n\gg m$.
The original witness supplies the common measurements after restricting
to any such subset. The full label table is not treated as a random
part of the SDP input.

### Projected column test

For the [test on P](sdp-paired-count.md#testing-the-remaining-directions-on-p)
assume $J>m$ as before. At column $l$ take the true projected column of
$\mathcal C'(S_{\rm obs})$ as $z$ in (6). Keep its $n-l+1-b_{Ll}$
measurements. For $l>r_i$ use all of them. Otherwise the prescribed
space is the span of the projected columns numbered $b_{Ll}+1$ through
$b_{il}$ of $L_H^\top M_B$, restricted to rows $l$ through $n$ before
projection. It has dimension exactly $b_{il}-b_{Ll}$. Indeed (4) of
the paired proof applies to $B$ itself at the same threshold because
$\|B-S\|\le R^6$ and $\pi_{Lj}\ge\lambda_j(B)/R$. The first $b_{il}$
columns thus remain independent on those rows, and the projection has
kernel exactly the span of the first $b_{Ll}$. Use just this prefix
of $b_{il}-b_{Ll}$ measurements.

Before projection the discarded column error in the paired proof is
at most $R^{-A+s_i+g_i+27}$. Projection, combining at most $n$ columns,
the minor inverse and the factor in (6) together cost at most
$n^{O(n)}\le R$: use $\|L_H^{-1}\|\le n2^n$ and the bound
$\sqrt{2Jd}\|L_H^{-1}\|^2$ for the minor inverse. Hence the error is
at most $R^{-A+s_i+2g_i+30}$. The observed slopes stay fixed. There
are $J$ ordinary measurements in total and $J-D_i$ used at a stage.
Only $\theta,t$ and the $k(0)$ large coordinates of $x$ occur in
denominators. The latter already count towards the $m$ coordinates of
$x$. The extra square solves in the two models preserve polynomial
degree in the distinguished variables and bounded degree in the rest.

## Total probability

Apply (1) to the shared models. In each application $M=O(m+J)$, with
$J=0$ for the vector case, and $k=O(e+1+a)$. The entire prefactor is

$$
n^{O(kL)}\exp(O(ML))\le n^{O_\eta(em+J)},
$$

since $aL=O_\eta(m)$ and $L=O_\eta(\log m)=O_\eta(\log n)$. The
[record count](sdp-paired-count.md#pairing-the-two-counts) still fits:
$rL=O_\eta(J+m)$ by $r^2\le2J$ and $L^2=O_\eta(m)$. The real scales
and rounded exponents are fixed by the same integer records.

In the [vector sum](sdp-precision.md#summing-over-the-selected-subspaces),
(4) gives at least $m(\beta+0.028)-O(e\beta)$ before the losses (5).
Against $D^m$ this leaves $0.03em+0.028m-O(e\beta)-o(m)$. For the
matrix case the label count charges $b-\widehat q^*_{i-1}$ per place
first available at $i$. The first $m$ places cost at most $mb$ with
$b\le\beta-0.029e$. Each further place earns $\widehat\psi_i$ in the
projected test, leaving at least $0.026$ by (4). The matrix row test
saves $m(\beta+0.039)-O(e\beta)-o(m)$. Thus the total exponent of $W$,
including both cases and the remaining choices of $D^2$, is bounded
for each record size by

$$
-0.026em-0.026(J-m)_++O(e\xi m)+o(m)
$$

apart from $n^{O_\eta(em+J)}$. Choose $\xi$ small, then $C_0,m_0$
large depending on $\eta$. The prefactors, grid comparison and both
Gaussian averaging factors are absorbed as in the paired proof. Adding
the high-cost translation bound proves the theorem. $\square$

## Related results

- [Tang and Lim, (118)–(121)](https://arxiv.org/pdf/2612.27844#page=24)
  use an auxiliary budget proportional to the stage index. Their
  [Lean estimates for one scale and for selections](https://github.com/TTYmath/SDPFeasibility_Lean/blob/0c41fec78ee01ededc0bfe4387f330e11d06c3a5/SmoothedSDP/Multi.lean#L95)
  implement the corresponding scalar bounds. Here the probability
  ratios in (3) pay for auxiliary selections from earlier scales.
- [Shmerkin, Lemma 4.6](https://arxiv.org/pdf/2003.01636#page=19)
  decomposes a Lipschitz function into almost superlinear intervals with
  ordered slopes outside a small exceptional set. Our costs can jump;
  the score comparison must hold at every selected scale without
  discarding a set of scales.
- [Shi, Zhang, Li and Wang, Lemma 1](https://arxiv.org/pdf/1312.3263#page=14)
  estimate the volume distortion of a fixed matrix under Gaussian
  measurements. We need only a crude inverse bound, but must use
  prefixes of one measurement vector across several fitted subspaces.
  The measurements are auxiliary to the proof, not extra input noise.
