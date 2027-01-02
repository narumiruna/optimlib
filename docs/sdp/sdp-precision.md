# A smaller precision bound for full-grid SDP margins

Use the [full grid and the original margins](sdp-diagonal-shifts.md) of
[Tang and Lim, (1)–(2)](https://arxiv.org/pdf/2612.27844#page=2).
Write $d=n(n+1)/2$, $W=2^\ell$ and $N=F_{\rm data}+md\ell$, where
$F_{\rm data}$ is the dense binary length of the fixed input. Assume
$b\ne0$ for $f=f_P$ and $A_0\not\succeq0$ for $f=f_D$.

**Theorem.** For each fixed $0<\delta\le1$ there are positive constants
$c,C_0,C_1,m_0$ such that, for $m_0\le m<d$ and $W\ge n^{C_0}$,

$$
\Pr\{|f|\le 2^{-q}\}\le W^{-cm},\qquad
q=\lceil C_1 N m^{1+\delta}\rceil .
$$

There is no restriction on the witnesses. More precisely, one can replace
$N$ in $q$ by $H+d\ell$, where $H\ge1$ is an integer such that
$\sum_{i=1}^m\|\bar A_i\|_F\le 2^H$ and

- in the primal case, $2^{-H}\le\|b\|_\infty\le2^H$;
- in the dual case, $\|A_0\|_F\le2^H$ and $\lambda_{\min}(A_0)\le-2^{-H}$.

One can take $H=O(F_{\rm data})$ by the [characteristic polynomial
argument](sdp-diagonal-shifts.md#a-bound-from-one-diagonal). When
$H=O(d\ell)$ the sufficient precision is $O_\delta(Nm^\delta)$.
For arbitrary fixed data the first bound also gives
$O_\delta(N^{(3+\delta)/2})$ since $m^2<md\ell\le N$.
Neither estimate gives $O(N)$ uniformly in $m$. A [coefficient-by-coefficient
analysis](sdp-coefficient-budgets.md) improves the primal bound to
$O_\delta(Nm^\delta\max(1,m/n))$ and gives a dual variant with a
term depending on the spectrum of $A_0$. The [paired count](sdp-paired-count.md)
gives $O_\delta(Nm^\delta)$ for both margins without the size restriction
on $H$.

This is a refinement of the **sufficient precision** in
[Tang and Lim, Proposition 2, (6)–(7)](https://arxiv.org/pdf/2612.27844#page=3)
and [(137)](https://arxiv.org/pdf/2612.27844#page=28), not a different
algorithm or a lower bound. They use $100n^{160}(N+2)^{100}$ bits. We
retain their translations, split grids, pivot tests and counting proofs.
The key is to space the tests according to the cost of the subspace
actually selected. This leaves enough precision for rounding even when
the total number of precision levels is much smaller. We also reduce
the precision base by checking the transfer error in their Lemma 14.
The constants in the probability and grid bounds may change with $\delta$.

## A cost budget

Put $R=2^{3C(H+d\ell)}$ for a sufficiently large absolute integer $C$.
For integer $T\ge 400$ use

$$
\epsilon=R^{-8T/3},\qquad \tau=R^{-T}.
$$

At a draw with $|f|\le\epsilon$ take any pair of
[normalized witnesses](../../Optimlib/Cone/PositiveSemidefinite/MarginPair.lean),
with $\|x\|_\infty=1$ and $\operatorname{tr}Y=1$. For $v=x$ or
$v=\operatorname{coef}(Y)$ define, for $1\le s\le T$,

$$
F_v(s)=\min_{\operatorname{dist}(v,E)\le R^{-s}}
  (\log_W h(E)+0.03\dim E),\qquad F(s)=\min_v F_v(s).
$$

Here $E$ ranges over rational subspaces in the corresponding coordinates
and $h$ is the [Euclidean height](../rational-subspace-count.md). Write
$F_Y=F_{\operatorname{coef}(Y)}$. These are the costs in
[Tang and Lim, (14)](https://arxiv.org/pdf/2612.27844#page=4)
with trace normalization. They are nondecreasing. Since $\|x\|_2\ge1$
and $\|\operatorname{coef}(Y)\|_2\ge1/\sqrt n$, the zero subspace is
excluded and $F(s)\ge0.03$.

**Budget bound.** There are $0<\xi\le 10^{-3}$ and $C_2\ge400$ depending
only on $\delta$ such that, uniformly for $2\le K\le\xi m$, setting
$T=\lceil C_2 K^{1+\delta}\rceil$, the probability of $|f|\le\epsilon$
and **some** witness pair satisfying any of the following conditions is
at most $W^{-\xi m/4}$:

1. $F(T)\ge\xi m$;
2. $F(T)\le K$;
3. $F(a)-F(\lfloor a/2\rfloor-41)\le0.01$ for some integer $400\le a\le T$.

Taking $K=\xi m$ covers every draw with a small margin by conditions 1
and 2. Since $-\log_2\epsilon=8C(H+d\ell)T$, this proves the theorem
by increasing $C_1$. For fixed $K$ this gives a different
conclusion at **linear precision**: outside an event of probability at
most $W^{-\xi m/4}$, every pair at a small margin must have
$K<F(T)<\xi m$ and must increase in cost by more than $0.01$ on every
indicated pair of scales. In particular a large but stable cost does
not leave a gap. The parameters match the [earlier height bounds](../../Optimlib/Cone/PositiveSemidefinite/AdaptiveSubspace.lean)
with $B=R^{T/60}$.

## Proof of the budget bound

### Size and transfer estimates

We check the precision dependencies of the original proof. All norms of
the input maps on the original and auxiliary grids are at most
$2^{O(H+d\ell)}$: the random entries are $O(W)$ and the dimensions
are polynomial in $n$. Thus $R^{1/100}$ dominates the fixed products
of these bounds needed below, as well as $(nW)^{O(n^2)}$ for the
specific exponents in the proof. Increase $C$ once for these estimates.

Before normalization, the vector norm $\mu$ and the matrix trace $\nu$
are at least $2^{-O(H+d\ell)}$ by the
[two minimax estimates](sdp-subspace-margins.md#two-witnesses-at-the-same-draw)
using the bounds defining $H$. Divide the maximizing tuple by $\mu$ and
the minimizing tuple by $\nu$, including the scalars $t,u$. As usual
omit the $tA_0$ term in the primal case and $ub$ in the dual case.
For $Z=tA_0+A^*x+(\epsilon/\mu)I$ we have $Y,Z\succeq0$, $t,u\le R^{1/100}$,

$$
\|Z-tA_0-A^*x\|_F+\|A(Y)-ub\|_2+\|ZY\|_F
\le R^2\sqrt\epsilon\le R^{-T}.
$$

Indeed the unscaled trace product is at most $2\epsilon$ and
$\|ZY\|_F^2\le\|Z\|_{\rm op}\|Y\|_{\rm op}\langle Z,Y\rangle$;
see [(83)–(85)](https://arxiv.org/pdf/2612.27844#page=16) and
[(139)–(140)](https://arxiv.org/pdf/2612.27844#page=28). The bound
$R^{-T}$ replaces $R^{-20T}$ in [§5, (49)–(51)](https://arxiv.org/pdf/2612.27844#page=9),
[(65), (69)](https://arxiv.org/pdf/2612.27844#page=12) and [(75)](https://arxiv.org/pdf/2612.27844#page=13):
all use it only at a chosen precision $A\le T$, with error allowance
at least $R^{-A+1}$. The trace normalization only reduces the upper
bounds on $Y$; the first pivot of $Y_0+2R^{-A}I$ is at least $1/n$
for the projected matrix $Y_0$ in (66).

Condition 1 now follows with bound $W^{-\xi m/2}$ from the
[translation estimate](../../Optimlib/Cone/PositiveSemidefinite/TranslationProbability.lean).
There the proof works for every fixed $0<\xi\le10^{-3}$, as in
[Tang and Lim, Lemma 5, Case 1](https://arxiv.org/pdf/2612.27844#page=5).
Select one qualifying pair for each such draw. The product bounds
(84) and (140) hold for every ordered pair of choices, with error
$2\epsilon/(\mu'\nu)\le R\epsilon$ after normalization. Dividing by
the two projection factors, both greater than $R^{-T}$, leaves an error
at most $R^{1-2T/3}$. Its product with the squared integer denominator
in (25) is at most $R^{2-2T/3}$ since $W^{0.52m}\le R$.

For the other conditions, these are the remaining uses of the size of $R$:

1. For [Lemma 12, (95)](https://arxiv.org/pdf/2612.27844#page=18)
   use [`short_interval_of_scale`](../../Optimlib/Analysis/ShortInterval.lean)
   with $j=s-1\ge1$. For $p$ coordinates the hypotheses are $W\ge16$,
   $2p\le W^{0.01}$, $W^{3p}\le R$, $R^{-1}<\|v\|$ and a common
   interval size between $W^{1/4}$ and $2W$. This gives the fresh-row
   exponent $F_v(s-1)+0.06$ at radius $R^{-s}$.
   The analogous loss in [Appendix E, (128)](https://arxiv.org/pdf/2612.27844#page=26)
   is at most $4\sqrt d\,W^{\xi m}(2d)^d\le R^{1/2}$.
2. The inverse and graph factors in [Appendix B.4, (97)–(98)](https://arxiv.org/pdf/2612.27844#page=19)
   are bounded by $n^{O(1)}4^n$ after factoring out the inverse pivot.
   This also controls the right inverse used in (78)–(79).
3. In [Lemma 14, (111)–(114)](https://arxiv.org/pdf/2612.27844#page=23)
   use $\eta=W^{-4m}$ in (112), **only for applications with**
   $p_L\ge W^{-m}$. In the proof, the mesh has denominator
   $M=\lceil1/p_L\rceil\le 2W^m$. The only smallness conditions on
   $\eta$ are $2L\eta<1/M$ for at most one overlapping mesh point and
   $L\eta<1$ for the thresholds to lie between one and four. Both hold
   for $L=O_\delta(1+\log\log m)$. The coarsening inequality (117)
   uses the same $\eta$ in the transfer and the mesh offsets. The
   induction and candidate count use no further comparison with $\eta$.
   The three relative transfer errors in [§§5.2–5.3](https://arxiv.org/pdf/2612.27844#page=11)
   and [§6.3](https://arxiv.org/pdf/2612.27844#page=14) are at most
   $nR^{-20},R^{-13},R^{-14}$ respectively, each at most $W^{-4m}$.

### Choosing the precision from the cost

It remains to consider pairs with $F(T)<\xi m$. For condition 2 set
$p=1+\delta/2$, $\alpha=1/p$ and $\gamma=\delta/2$. In place of
[the score (16a)](https://arxiv.org/pdf/2612.27844#page=4)
choose an integer $A$ minimizing

$$
\frac{F(s)^p K^{\gamma F(s)/K}}{s}\qquad(1\le s\le T),\qquad \beta=F(A).
$$

Take a minimizing subspace $E$ at $A$ on the cheaper side, and put
$e=\dim E$, $D=h(E)$. Thus $\log_W D=\beta-0.03e$ and
$0.03e\le\beta\le K\le\xi m$. Use
[`PrecisionScore.exists_selected`](../../Optimlib/Analysis/PrecisionScore.lean)
with $C_2K^{p+\gamma}\le T$. For the minimum of two costs see
[`two_profiles`](../../OptimlibTest/PrecisionSchedule.lean).
`time_lower`, `profile` and `log_profile` give
$A\ge C_2\beta^p$ and, for $1\le s\le A$,

$$
F(s)\ge\beta(s/A)^\alpha,\qquad
\beta-F(s)\le(K/\gamma)\log_K(A/s).
$$

The first inequality pays for paired tests. The second limits the number
of different label lists in the matrix case. Using only the first would
leave a possible factor of $L$ in the exponent of that count.

### A grid that depends on the selected cost

Use [`PowerGrid.exists_grid`](../../Optimlib/Analysis/PowerGrid.lean)
with $p>1$, $\beta\ge0.03$ to obtain $0=u_0<\cdots<u_L=1$.
The left half uses successive $p$th powers starting at $1/2$ in
reverse order. The right half is its reflection. For $r=0.001/(1+\beta)$,
`IsGrid.first_lower` and `first_upper` give $r^p<u_1\le r$.
Use `mono`, `reflect` and `adjacent` for the ordering, reflection
and power relation. The field `stages` gives an explicit upper bound
on $L$. The following argument also needs the sum estimate

$$
L=O_\delta(1+\log\log K),\qquad
\sum_{i=1}^{L-1}\log_K(2/u_i)=O_\delta(1).
$$

Indeed on the left the logarithms of $1/u_i$ are successive powers of
$p$ times $\log 2$, with maximum at most $p\log(1/r)$. Their geometric
sum is at most $p^2\log(1/r)/(p-1)$. Divide by $\log K$ and use
$\beta\le K$. On the right $\log(2/u_i)\le\log4$. Every gap is at least
$\min(1,2^{1-\alpha}-1)u_1$ since adjacent interior values on the left
satisfy $u_{i+1}=u_i^\alpha$. Take $s_i=\lfloor Au_i\rfloor$ for $i<L$
and $s_L=A-100$. Since $A\ge C_2\beta^p$,

$$
Au_1>C_2\left(\frac{0.001\beta}{1+\beta}\right)^p,\qquad
\beta(141/A)^\alpha\le(141/C_2)^\alpha.
$$

As $\beta\ge0.03$, choose $C_2$ depending only on $\delta$ so that
$Au_1\min(1,2^{1-\alpha}-1)\ge400$ and $\beta(141/A)^\alpha\le0.001$.
Thus every gap in the $s_i$ exceeds 100.
The tests need only ordered pivot bands, successive tolerances decreasing
by at least a factor of four, and the shifts of precision checked below;
none requires the $n^{10}$ gap in [the original (101)](https://arxiv.org/pdf/2612.27844#page=20).

Use the fresh-row exponents

$$
\phi_i=\beta u_i^\alpha+0.04,\qquad
\psi_i=\beta(1-u_i)^\alpha+0.04\qquad(1\le i\le L).
$$

In (55) use $W^{-\phi_i}$ in increasing order of $i$ and $W^{-\psi_i}$
in reverse order. These probabilities
are nonincreasing and lie in $[W^{-m},1/2]$ since the exponents are
between $0.04$ and $\beta+0.04\le m$ and $W$ is sufficiently large.
At the two radii in (102) the cost indices are $s_i-41$ and
$A-s_i-41$. Each differs from its target $Au_i$ or $A(1-u_i)$ by at
most 141. The inequality $|v^\alpha-w^\alpha|\le|v-w|^\alpha$ for
$v,w\ge0$ bounds the loss by $0.001$, less than the slack $0.06-0.04$.
The same estimate gives $F(A-22)\ge\beta-0.001$ for (75) and
$F(A-101)\ge\beta-0.001$ for (129).

For every interior adjacent pair,
$u_i^\alpha+(1-u_{i+1})^\alpha\ge1$: on the left use $u_i^\alpha=u_{i+1}$,
and on the right use reflection. At the endpoints the deficit after
multiplication by $\beta$ is at most $\beta u_1\le0.001$. Consequently
with $\phi_0=\psi_{L+1}=0$ we have the replacements for (103)–(104):

$$
\phi_i+\psi_{i+1}\ge\beta+0.03\quad(0\le i\le L),\qquad
\psi_{i+1}\ge\beta(1-u_i^\alpha)+0.03\quad(0\le i<L).
$$

### A single stage for stable costs

For condition 3 take $A=a$, $\beta=F(A)$, and the same minimizing
subspace convention. Instead of minimizing a score, take $L=1$,
$s_1=\lfloor A/2\rfloor$ and
$\phi_1=\psi_1=\beta+0.04$. Both cost indices, as well as $A-22$ and
$s_1-1$, are at least $\lfloor A/2\rfloor-41$. Thus the loss is at most
$0.01$ and the fresh-row bounds still hold. Both endpoint payments hold,
and the only band starts at $u_0=0$. In [Appendix E, (129)](https://arxiv.org/pdf/2612.27844#page=26)
use $\beta-F_Y(s_1-1)\le0.01<0.025$ to get uniqueness of the final
labels. There are no intermediate lists to count.

### Summing over the selected subspaces

Here is how the revised estimates enter the two counts. As in
[(47)–(48)](https://arxiv.org/pdf/2612.27844#page=9) and
[(67)](https://arxiv.org/pdf/2612.27844#page=12), for fixed subspace and
pivot data use the independent grids $V,P$. Multiply the first test
bound by the uniform conditional bound for the second given $V$, with
the comparison factor two of Lemma 11. Sum over the records; do not
condition on their selection. The stages are fixed once $A,e,\beta$
and the case are fixed. In each test the parameters can depend on all
the rows. Lemma 14 converts the bounds for one resampled row, with
parameters held fixed, into a bound on the existence of such parameters.

**Vector case.** In [§5, (53)–(59)](https://arxiv.org/pdf/2612.27844#page=10)
the two excess equation counts at cutoff $i$ are at least $h_i-e-1$
and $m-h_i-2e-1$, where $h_i$ counts trailing block entries. For each
of the $m$ positions, use the last cutoff $i$ at which the position is
in that block, or zero if none. Equations (54)–(57) assign the position
$\phi_i+\psi_{i+1}$ before parameter losses. Those losses telescope to
at most $(3e+2)(\beta+1)$, including the extra dual parameter.
Thus the saving is at least $m(\beta+0.03)-O(e\beta)$. Against $D^m$
from (45) this leaves $0.03em+0.03m-O(e\beta)$ in the exponent of $W$.

**Matrix case.** Let $J$ be the number of pivot positions in (70), and
$j_i^+$ the number in band $i$ after the first $m$. For the list sizes
$M_i$ in [Appendix E, (132)–(134)](https://arxiv.org/pdf/2612.27844#page=27),
(129) gives $\log_W M_i\le\beta-F_Y(s_i-1)$ for $1\le i<L$ at a
realization attaining that size. In the cost-dependent grid,
$s_i-1\ge Au_i/2$ gives the sum bound below. For the individual bound
use $s_i-1\ge Au_i-2$ and the same power estimate as in the rounding
step, with $\beta(2/A)^\alpha\le0.001$:

$$
\sum_{i=0}^{L-1}\log_W M_i
\le\beta+(K/\gamma)\sum_{i=1}^{L-1}\log_K(2/u_i)=O_\delta(K),
\qquad
\log_W M_i\le\beta(1-u_i^\alpha)+0.001.
$$

Here $\log_W M_0\le\beta$. For the stable case use just $M_0$, with
sum at most $\xi m$. Thus refinements cost $n^{O(eL)}W^{O_\delta(e\xi m)}$.
The final labels are unique by (129) in both schedules. This proves
[Lemma 9, (71)](https://arxiv.org/pdf/2612.27844#page=13) with $\alpha$
in place of $1/8$. In (72)–(74) the first test saves
$m(\beta+0.04)-O(e\beta)$ against $D^{\min(m,J)}$. The second saves
$\sum_i j_i^+\psi_{i+1}-O(e\beta)$, leaving at least $0.029$ per extra
position after its label cost. The [dual counts](https://arxiv.org/pdf/2612.27844#page=29)
lose at most one more $\beta+1$ by (54).

For fixed $A,e,\beta$ and band sizes both bounds are therefore at most

$$
n^{O_\delta(em+J)}\exp(O_\delta((m+J)L^2))\,
W^{-0.03em-0.029(J-m)_++O_\delta(e\xi m)},
$$

with $J=0$ in the vector case. The at most $(d+1)^L$ choices of band
sizes fit in the prefactor. There are polynomially many choices of
$A,e$ and at most $W^{2\xi m}$ choices of $D^2$ since it is a positive
integer. It determines $\beta$ for fixed $e$. Choose $\xi$ small enough
to absorb the $O_\delta(e\xi m)$ term and this last count into half of
$0.03em$. Then take $C_0$ sufficiently large: $L^2=O_\delta(\log n)$
and $J\le m+(J-m)_+$, so the remaining prefactors leave at least $0.005m$
in the exponent. Adding the translation bound and increasing $m_0$
gives $W^{-\xi m/4}$. $\square$

For the $Nm^{1+\delta}$ bound only, [`weaker_rates`](../../OptimlibTest/RecordProbability.lean)
takes `DenseSDP.SufficientPrecision Real.log` as a hypothesis. This does
not verify that hypothesis, the bound in terms of $H$, or the cost-budget
argument. The authors' Lean files
[Choice](https://github.com/TTYmath/SDPFeasibility_Lean/blob/0c41fec78ee01ededc0bfe4387f330e11d06c3a5/SmoothedSDP/Choice.lean#L17),
[Scales](https://github.com/TTYmath/SDPFeasibility_Lean/blob/0c41fec78ee01ededc0bfe4387f330e11d06c3a5/SmoothedSDP/Scales.lean#L24)
and [RefinementCost](https://github.com/TTYmath/SDPFeasibility_Lean/blob/0c41fec78ee01ededc0bfe4387f330e11d06c3a5/SmoothedSDP/RefinementCost.lean#L61)
concern their original schedule, not this bound.
