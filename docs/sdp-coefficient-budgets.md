# Charging large SDP coefficients only at the scales that use them

Use the rational input, full grid, margins and hypotheses of the
[precision bound](sdp-precision.md). In particular $d=n(n+1)/2$,
$W=2^\ell$, $N=F_{\rm data}+md\ell$, and the fixed coefficients are
stored individually in binary. The previous proof uses a precision
base that dominates the largest coefficient at every scale. We instead
count how many entries must be retained at each scale. This improves
the worst-case bound in terms of $N$. For inputs with small fixed
coefficients the previous bound in terms of $H+d\ell$ can be better.

**Theorem.** Fix $0<\delta\le1$. For $m_0\le m<d$, $W\ge n^{C_0}$
and $b\ne0$, the primal margin satisfies

$$
\Pr\{|f_P|\le 2^{-q}\}\le W^{-cm},\qquad
q=\left\lceil C_1 N m^\delta\max(1,m/n)\right\rceil .
$$

The constants $c,C_0,C_1,m_0$ depend only on $\delta$. Thus the
sufficient precision is $O_\delta(Nm^\delta)$ for $m\le n$ and at most
$O_\delta(Nm^{1/2+\delta})$ in general, since $m<n^2$. In terms of the
input length alone, $m^2<N$ gives $O_\delta(N^{5/4+\delta/2})$ bits.
The result does not give a uniform linear bound: the constants can
depend on $\delta$. It bounds the probability of a small margin, not
the running time of a solver.

For the dual margin replace $b\ne0$ by $A_0\not\succeq0$. Define

$$
U=\frac{1+mnW+\sum_h\|\bar A_h\|_{\rm op}}{-\lambda_{\min}(A_0)},
\qquad D_0=\sum_{j=1}^n\log_2\max(1,U|\lambda_j(A_0)|).
$$

The same probability bound holds for $f_D$ with

$$
q=\left\lceil C_1 m^\delta\left(N\max(1,m/n)+mD_0/n\right)\right\rceil .
$$

In particular $D_0=O(N)$ suffices for the primal precision order. This
includes bounded rank of $A_0$ by the [eigenvalue bound](sdp-diagonal-shifts.md#a-bound-from-one-diagonal).
The extra term need not be small: $A_0=\operatorname{diag}(-2^{-h},1,\ldots,1)$
has $D_0\ge(n-1)h$. The [paired count](sdp-paired-count.md) removes
both the spectral term and the $\max(1,m/n)$ factor, giving
$O_\delta(Nm^\delta)$ for both margins.
Put $D_0=0$ in the primal case and omit terms involving $tA_0$ there;
omit $ub$ in the dual case.

## Counting only the parameters of a row test

We use the following version of [Tang and Lim, Lemma 14](https://arxiv.org/pdf/2612.27844#page=23).
It lets us fit each precision separately. The fitted row functions must
be close, but their parameterizations need not be nested.

Take $M\le n^2$ independent, finitely supported random rows and $L$
stages in order of increasing precision. Use tolerances $\rho_i$ and
probabilities $p_i$ as in (111), with $p_0=1$, $p_L\ge W^{-m}$,
$L=O_\delta(1+\log\log m)$. In each stage the residuals are affine
functions of the individual rows. Their coefficients are rational in a
block of $d_i=O(M)$ variables, at most $k$ of them distinguished. Use
one denominator per row depending only on distinguished variables,
degrees $n^{O(1)}$ in those variables and $O(1)$ in the others. The
models are fixed before sampling, with coefficients allowed to depend
on data independent of the rows. Include the constant term in each
coefficient vector. Suppose all augmented rows $(1,z)$ have norm at
most $R$, where $R\ge W^m$.

Consider outcomes for which there exist target affine functions, one
per row, and a fit at each stage such that:

- the target residuals at the sampled rows are at most $\rho_L/4$ in
  absolute value;
- for each independent copy of a row, with the target fixed, its
  probability of absolute target residual at most $5\rho_i$ is at most
  $p_i$;
- at stage $i$ each fitted coefficient vector differs from its target
  by at most $R^{-10}\rho_i$ in Euclidean norm.

Targets and fits can depend on the whole sample. The probability of
this event is at most

$$
n^{O(kL^2)}\exp(O(ML^2))
\prod_{i=1}^L(p_i/p_{i-1})^{(M-d_i)_+}. \tag{1}
$$

*Proof.* Form a common compact domain in the product of all stage
blocks. Bound the squared differences of consecutive coefficient
vectors by $4R^{-20}\rho_i^2$ between stages $i$ and $i+1$. Use a box
and positive lower bounds on the squared denominators, large and small
enough respectively to preserve one fit tuple for every successful
outcome. This is possible by finite support. Clear the squared
denominators. These $O(ML)$ domain inequalities have the stated degree
bounds in the two groups of variables. The target functions are not
variables in this domain.

Keeping the whole tuple fixed transfers a residual to the preceding
stage with error at most $2R^{-9}\rho_i\le W^{-4m}\rho_i$. The finest
fit satisfies (113) by the sampled and independent-copy hypotheses.
Use the [mesh estimate](sdp-precision.md#size-and-transfer-estimates)
with $\eta=W^{-4m}$.

In the [candidate count on page 25](https://arxiv.org/pdf/2612.27844#page=25),
relax all inequalities separately and minimize a generic linear
functional as there. At a regular perturbed solution the active
gradients are independent. Even a test at coarser tolerance $\rho_h$
in step $i$ uses the residual of block $i$, as in (115). Thus **all
active sampled and auxiliary row gradients at step $i$ are supported
in its block**, even after clearing the row denominators. Hence at
most $d_i$ rows are selected, regardless of the dimension of the
common domain. Domain constraints are deterministic.
The multiplier system (122) has $O(ML)$ variables, of which at most
$kL$ are distinguished. Its two degree bounds are unchanged, so the
same multihomogeneous Bézout bound gives $n^{O(kL)}\exp(O(ML))$
candidates per selection, including the $2^{O(ML)}$ choices of active
domain constraints. Choose the shifts and a common convergent subsequence
simultaneously for all possible row values and selected sets before
sampling. As in the original proof the resulting candidate lists for
the unrelaxed tests depend only on the selected observations.

In [(118)–(121)](https://arxiv.org/pdf/2612.27844#page=24) only the
number of selected rows determines the loss at a step: at most
$\min(M,d_i)$ factors change from $p_i$ to $p_{i-1}$. If $d_i\ge M$
transfer all rows directly. Neither step compares $d_i$ with $d_{i-1}$.
Multiplying the candidate costs over the stages proves (1), including
for nonmonotone $d_i$. We use the product in (1), not a telescoping
maximum for these nonmonotone counts. $\square$

## Precision and coefficient sizes

Set $\sigma=\delta/3$, $a=\min(m,n)m^{-\sigma}$ and $a_0=nm^{-\sigma}$.
For a sufficiently large absolute $C$ take

$$
R=2^{3\lceil C(N/a+D_0/a_0)\rceil},\qquad
T=\lceil C_2(\xi m)^{1+2\sigma}\rceil,\qquad
\epsilon=R^{-8T/3}.
$$

Use the [precision proof](sdp-precision.md) with exponent $2\sigma$ and
budget $K=\xi m$, choosing $\xi$ small and $C_2$ large depending only on
$\delta$. Substitution gives

$$
-\log_2\epsilon=O_\delta\!\left(m^{1+3\sigma}
  \left(\frac{N}{\min(m,n)}+\frac{D_0}{n}\right)\right),
$$

which is bounded by the claimed precision for a suitable $C_1$.
We detail the changes because $R$ no longer has to dominate the
largest fixed entry.

First, $\log_2 R\ge 3Cd\ell$ and $T\log_2R/N$ is bounded below
by a positive constant times $m^{3\sigma}$, uniformly in the input.
All bounds on the random parts, inverse pivot factors, interval distances,
labels and the mesh in the previous proof therefore still hold. The normalizations and products before inserting $\epsilon$
lose at most $2^{O(N)}$, by the dense encoding and the negative
eigenvalue bound. Thus the same normalized witnesses satisfy

$$
\|Z-S\|_F+\|ZY\|_F+\|A(Y)-ub\|_2\le R^{-T},\qquad
S=tA_0+A^*x,\quad Z\succeq0,
$$

since $2^{O(N)}\sqrt\epsilon\le R^{-T}$. The ordered cross error after
dividing by the two projections is at most $2^{O(N)}R^{-2T/3}$.
This is negligible even after multiplying by $W^{0.52m}$, so the
[high-cost translation case](sdp-precision.md#size-and-transfer-estimates)
is unchanged. We need no bound $t,u\le R^{1/100}$ in the low-cost
cases: the scalars occur as exact parameters. In the dual case $t\le U$
by testing $S\succeq-R^{-T}I$ on a minimum eigenvector of $A_0$.

For a nonnegative magnitude $z$ give it weight zero if $z\le R$ and
$\log_R z$ otherwise. Give each fixed upper-triangle entry of $\bar A_h$
the weight of its absolute value. Let $w_h$ be the maximum weight in
matrix $h$. Also give each dual eigenmode the weight of
$U|\lambda_j(A_0)|$. Then

$$
\sum_h w_h\le\sum_{\rm entries}w=O(a),\qquad
\sum_{\rm modes}w\le D_0/\log_2R=O(a_0).
$$

For the matrix entries use [`DenseSDP.sum_matrixWeight_le_sum_upper`,
`sum_upper_entryWeight_le` and `sum_matrixWeight_le_of_ceil`](../Optimlib/Cone/PositiveSemidefinite/CoefficientBudget.lean).
Use `largeMatrixCount_le` for a positive cutoff $g$, or
`largeMatrixCount_zero_le` at zero. Use `abs_le_of_matrixWeight_le`
for the magnitude bound $R^{g+1}$ on omitted entries. These estimates
do not include the dual eigenmode sum.
All polynomial dimension factors used below, as well as
$n^2 4^n$, fit in $R$ for large $C$.

## Reserving room for large coefficients

For the low-cost cases retain the [minimizing scale and grid](sdp-precision.md#choosing-the-precision-from-the-cost)
with $p=1+\sigma$, $\alpha=1/p$, $\gamma=\sigma$, $A$ the chosen scale,
$\beta=F(A)<\xi m$, $e=\dim E$ and $D=h(E)$. In particular
$A\ge C_2\beta^p$, $\beta(150/A)^\alpha\le0.001$ for large enough $C_2$,
$\beta u_1\le0.001$ and $u_{i+1}=u_i^\alpha$ on the left interior of
the symmetric grid. As before $s_i=\lfloor Au_i\rfloor$ except
$s_L=A-100$. Increase $C_2$ so each unrounded gap exceeds 500.

Fix $\kappa=\min(1/4,1-2^{1-p},2^{1-\alpha}-1)>0$ as a function of
$\delta$ alone and set

$$
\begin{aligned}
g_i&=(\kappa/2) A\min(u_i,1-u_i),\\
\phi_i&=\beta u_i^\alpha+0.04, & \rho_i^V&=R^{-s_i+40},\\
\psi_i&=\beta(1-u_i-2g_i/A)^\alpha+0.04,
& \rho_i^P&=R^{-A+s_i+2g_i+40}.
\end{aligned}
$$

Use increasing $i$ for $V$, decreasing $i$ for $P$. The tolerances
in each order decrease by a factor of at least four: the slopes of
$u+\kappa\min(u,1-u)$ are at least $1-\kappa$. Also
$A-s_i-2g_i\ge100$. At radii $5\rho_i^V,5\rho_i^P$,
[Tang and Lim, Lemma 12](https://arxiv.org/pdf/2612.27844#page=18)
gives fresh-row probabilities at most $W^{-\phi_i},W^{-\psi_i}$ for
either normalized witness. Indeed use the integer part of $s_i-41$
or $A-s_i-2g_i-41$ in that lemma. Its cost index is one less; it is
positive and at most 43 below the corresponding unrounded target
$Au_i$ or $A(1-u_i)-2g_i$ at interior indices. At $i=L$ the first
loss is 142, but $F(A-142)\ge\beta-0.001$ by the choice of $C_2$;
the second target is zero. As before, $F(s)\ge\beta(s/A)^\alpha$
and a loss of at most $150$ in the scale costs at most
$\beta(150/A)^\alpha\le0.001$ in the exponent. This leaves room in
the $0.06$ from Lemma 12 for the $0.04$ above.

The paired savings still hold with $\phi_0=\psi_{L+1}=0$:

$$
\phi_{i-1}+\psi_i\ge\beta+0.03,\qquad
\psi_i\ge\beta(1-u_{i-1}^\alpha)+0.03\qquad(1\le i\le L),
\qquad \phi_L\ge\beta+0.03. \tag{2}
$$

Use [`PowerGrid.chord_left`, `chord_right` and `pair`](../Optimlib/Analysis/PowerReserve.lean)
for the interior and endpoint comparisons. For a grid from
[`PowerGrid.exists_grid`](../Optimlib/Analysis/PowerGrid.lean), use
[`IsGrid.payments`](../Optimlib/Analysis/PowerSchedule.lean) for the
paired exponents. This step does not need the lower bound on gaps
between rounded scales.

Write $\Delta\phi_i=\phi_i-\phi_{i-1}$ and
$\Delta\psi_i=\psi_i-\psi_{i+1}$. For every weight $w>1$,

$$
\sum_{i:w>A-s_i}\Delta\phi_i+
\sum_{i:w>g_i}\Delta\psi_i=O_\delta(w). \tag{3}
$$

To see this, if $w\ge\kappa A/4$ use the total $2(\beta+0.04)$ and
$\beta\le(A/C_2)^\alpha$. Otherwise the first sum is a suffix. If it
starts at an interior index $j$, then $1-u_j<w/A$ and by reflection
$1-u_{j-1}=(1-u_j)^\alpha$. Its sum is at most $\beta(w/A)^\alpha$.
If it starts at $L$, the loss is at most $\beta u_1$. An empty suffix
costs zero.
For the second sum set $v=2w/(\kappa A)<1/2$. On the left the selected
indices form a prefix ending, if nonempty, at $j$ with $u_j<v$.
The sum there is at most $(1+\kappa)\beta u_{j+1}\le(1+\kappa)\beta v^\alpha$.
On the right the suffix costs at most $\beta v^\alpha+0.04$. Now use
$\beta/A^\alpha\le C_2^{-\alpha}$ and $w^\alpha\le w$.

## Four row models

Fix the subspace and pivot record and use the independent grids $V,P$
of [Tang and Lim, Lemma 11](https://arxiv.org/pdf/2612.27844#page=18).
Only original-grid outcomes of the split draw $\widehat U$ need to be
fitted. As in (48), test $V$ first and $P$ with $V$ fixed. Each model
below is used in (1). At a successful draw we specify the target and a
fit within $R^{-10}$ times the indicated tolerance in **coefficient
norm**, not just at the sampled row. Measure affine coefficient vectors
in Euclidean norm. For symmetric $M$ the trace coefficient vector
satisfies $\|\operatorname{coef}(M)\|_2\le\sqrt2\|M\|_F$.
Write $k(g)=\#\{h:w_h>g\}$.

### Vector subspace: block test on V

Here $x_0$ is the projection onto $E$, $\|x-x_0\|\le R^{-A}$.
Write $A_V$ for the map with matrices $\bar A_h+V_h$. In (47),
$A_{\widehat U}^*x_0=A_V^*x_0$. Replace (51) by

$$
Z_*=tA_0+A_V^*x_0+\sum_{w_h>0} c_h\bar A_h+R^{-A+5}I,
\qquad c_h=x_h-(x_0)_h.
$$

Apart from the shift, the difference from $Z$ is at most $R^{-A+3}$
in Frobenius norm: the omitted fixed entries are at most $R$, the
random part is small and $A\le T$. Hence $Z_*\succ0$ and
$\|Z_*Y\|_F\le R^{-A+6}$. Use the original pivot counts
[$k_*,H_*,j_i,h_i$ of (52)–(53)](https://arxiv.org/pdf/2612.27844#page=10),
where $k_*$ is least with $H_*=k_*(k_*+1)/2\ge m$ and $h_i=j_i(j_i+1)/2$.

Condition on $V$ outside the last $k_*\times k_*$ block and write
$Z_*=\left(\begin{smallmatrix}B&Q\\Q^\top&D'\end{smallmatrix}\right)$,
$D'-Q^\top B^{-1}Q=C_*C_*^\top$. Empty blocks contribute zero.
The targets are the $H_*$ entries of $D'-Q^\top B^{-1}Q-C_*C_*^\top$
with $C_*$ fixed at its realized Cholesky factor. They vanish at the
draw. Their row slopes are $x_0$; replacing this by $x$ costs at most
$R^{-A+1}$ on a fresh row. This error fits in the slack between
$5\rho_i^V$ and $R^{-s_i+41}$ used for Lemma 12.

At stage $i$ retain only $c_h$ with $w_h>A-s_i$, add $R^{-s_i+4}I$
to the leading block and delete the last $j_i$ columns of $C_*$. Fit
the remaining lower triangular entries as free parameters.
This uses at most $H_*-h_i+e+1+k(A-s_i)$ parameters. The deleted
columns change each entry by at most $R^{-s_i}$ by pivoting. Before
regularization the three blocks change by at most $R^{-s_i+2}$.
For the total changes $E_B,E_Q$ let $T_B=B^{-1}Q$. The change of the
Schur correction is exactly

$$
T_B^\top E_Q+E_Q^\top T_B-T_B^\top E_B T_B+
(E_Q-E_B T_B)^\top(B+E_B)^{-1}(E_Q-E_B T_B).
$$

By [(97)](https://arxiv.org/pdf/2612.27844#page=19), $\|T_B\|_F\le R$,
even for tiny leading pivots. Regularization gives
$\|(B+E_B)^{-1}\|_{\rm op}\le R^{s_i-3}$. The displayed error is at
most $R^{-s_i+13}$. Only the constant term changes.

### Vector subspace: row test on P

Skip stages with $j_i=k_*$. These are a terminal segment in the reversed
$P$ order, where the original excess equation count is zero. If all
are skipped this test saves zero. In the block partition now leaving
the last $j_i$ indices $J_i$, every leading pivot exceeds $R^{-s_i}$. For the
exact graph $T_i^0=(-B^{-1}Q;I)$, (97) gives
$\|B^{-1}\|_{\rm op}\le R^{s_i+1}$ and $\|T_i^0\|_{\rm op}\le 2R$.
The first block row of $Z_*Y$ gives
$\|Y-T_i^0Y[J_i,:]\|_F\le R^{-A+s_i+7}$. Apply the same estimate
by symmetry on the right to replace $Y$ by
$T_i^0Y[J_i,J_i]\,(T_i^0)^\top$ with error at most $R^{-A+s_i+10}$.

Construct $T_i$ by retaining only $c_h$ with $w_h>g_i$ in $Z_*$.
This changes the matrix by at most $R^{-A+g_i+2}$. The product with
$\|B^{-1}\|_{\rm op}$ is below $1/2$. Solving the perturbed block
system therefore changes the graph by at most $R^{-A+s_i+g_i+6}$.
For the $h_i$ parameters of a symmetric $M_i$, take the true block
$Y[J_i,J_i]$ at the fit. Then

$$
Y_i=T_iM_iT_i^\top,\qquad \|Y_i-Y\|_F\le R^{-A+s_i+g_i+12}.
$$

Use the targets of [(65)](https://arxiv.org/pdf/2612.27844#page=12)
with the true $Y$: $\langle P_l,Y\rangle-[B_{\rm split}^\dagger(ub-A_V(Y))]_l$,
where $B_{\rm split}$ is the integer matrix of (47). The residuals are
at most $R^{-T}$ since the left inverse has norm at most one. Substitute
$Y_i$ throughout, except that for every $w_h>g_i$ use one free scalar
for $\langle\bar A_h,Y\rangle$, fitted at its true value. The remaining
fixed entries are bounded by $R^{g_i+1}$. Thus the coefficient error is
at most $R^{-A+s_i+2g_i+18}$. There are $m-e$ independent rows with
at most $h_i+e+1+2k(g_i)$ parameters. Their target slopes are
$\operatorname{coef}(Y)$.

### Matrix subspace: row test on V

Let $Y_0$ be the projection in [(66)](https://arxiv.org/pdf/2612.27844#page=12).
Then $\|Y_0-Y\|_F\le R^{-A}$ and $A_{\widehat U}(Y_0)=A_V(Y_0)$.
For row $h$ use the target

$$
\langle V_h,Y_0\rangle+\langle\bar A_h,Y\rangle-ub_h.
$$

Its value at the draw is at most $R^{-A+2}$ in modulus: only the
random part acts on $Y_0-Y$. The same replacement on a fresh row
costs at most $R^{-A+2}$, within the slack for Lemma 12. Instead of
the single test (75), use all $V$ scales. At stage $i$ replace $Y$ by
$Y_0$ in the fixed part unless $w_h>A-s_i$. For each exception keep
one free scalar for the fixed part. The coefficient error is at most
$R^{-s_i+3}$ and the parameter count is at most $e+1+k(A-s_i)$.

### Matrix subspace: column test on P

Use [the pivot columns of (68)–(71)](https://arxiv.org/pdf/2612.27844#page=12)
for $H=Y_0+2R^{-A}I=L_H\Delta L_H^\top$. Let $r$ be the number of
retained pivots, $J=nr-r(r-1)/2$, and $N_{i-1}$ the number of positions
in bands through $i-1$. If $J\le m$ omit this test. Otherwise take the
map $\mathcal C(S)$, the minor $D_*$ and the independent columns
$\mathcal K$ in [(76)–(79)](https://arxiv.org/pdf/2612.27844#page=14).
Fix the pivot record and the minor **indices**, then condition on the
columns outside $\mathcal K$. The matrices $D_*$ and $L_H$ remain
rational functions of the fitted subspace coordinates. At the true fit
$\|D_*^{-1}\|_{\rm op}\le R$. There are at least $J-e$ independent
columns left. The target is

$$
\left[D_*^{-1}\big(\mathcal C(S)-\mathcal C(S_{\rm obs})\big)\right]_{\mathcal K},
$$

where $S$ varies with the tested columns but $S_{\rm obs}$ is frozen
at the observed draw, including during resampling. By (79) each target
row uses only its own random column and has slope $x$. It vanishes at
the draw.

To fit the subtracted vector at stage $i$, leave the $J-N_{i-1}$ later
positions free. For the earlier positions use the identity

$$
L_H^\top S_{\rm obs}L_H
=L_H^\top\big[S_{\rm obs}Y+S_{\rm obs}(H-Y)\big]L_H^{-\top}\Delta^{-1}.
$$

In $S_{\rm obs}$ separate the fixed entries and dual modes of weight
$>g_i$, including their multipliers $x_h,t$. The range of this large
part lies in a deterministic span: include both coordinate axes for
each large entry and an eigenvector for each large mode. Let $Q_i$
be a basis matrix of this span, of dimension $b_i$. The remaining
part has norm at most $R^{g_i+3}$, including the random terms. We do
not need (69), which bounds the entire product $S_{\rm obs}H$.
The large part acting on $H-Y$ contributes, after the displayed
transform and restriction to the first $r$ columns, a matrix of the
form $L_H^\top Q_i G_i$, with $b_i r$ free parameters in $G_i$.
Use its entries on the earlier positions. The omitted terms there have
norm at most $R^{-A+s_i+g_i+9}$ since $\|S_{\rm obs}Y\|_F\le 2R^{-T}$,
$\|H-Y\|_F\le R^{-A+1}$ and the corresponding pivots are at least
$R^{-s_i}$. After applying $D_*^{-1}$ the error still fits (1). This
uses at most $m+e+1+J-N_{i-1}+b_i r$ parameters.

## Total probability

In all four fits the denominators depend only on the $e$ subspace
coordinates and, for the vector graphs, possibly $t$ and the retained
$c_h$. These are $O(e+1+a)$ distinguished parameters per stage.
The adjugate formula and [(76)–(80)](https://arxiv.org/pdf/2612.27844#page=14)
give polynomial degrees in them; the other variables occur at most
quadratically. Each block has $O(M)$ variables for its own row count
$M$: in particular $b_i r\le nr\le2J$. Thus (1) applies. Its extra
prefactors fit in $n^{O_\delta(em+J)}$ since $L^2=O_\delta(\log n)$
and $aL^2=O_\delta(m)$. Take $J=0$ for the vector case.

In the exponent of $W$ in (1), adding $q_i$ parameters at a stage loses
at most $q_i\Delta\phi_i$ or $q_i\Delta\psi_i$. Use the original
monotone counts **before** these additions. For the vector case (2)
gives the same saving $m(\beta+0.03)-O(e\beta)$ as in the
[previous count](sdp-precision.md#summing-over-the-selected-subspaces).
For the matrix case the $V$ saving before additions is at least
$(m-e-1)\phi_L$. The unchanged label lists and (2) leave the same
$0.029$ per position beyond $m$ in the $P$ test. The label argument
uses only $H$, $F_Y$ and the original $s_i$, not an upper bound on
$S_{\rm obs}$.

Use [`PairedSavings.coefficient_charge_le`](../Optimlib/Analysis/PairedSavings.lean)
with (3) for the $O_\delta(a)$ total loss from the $k(\cdot)$ terms.
The matrix
column test loses at most

$$
r\sum_i b_i\Delta\psi_i=O_\delta(r(a+a_0))=O_\delta(Jm^{-\sigma}),
$$

since each large fixed entry contributes at most two axes and each
large eigenmode at most one. This last estimate explains the $n$ in
the precision bound. Together the new losses are $o(m+J)$, uniformly
over the records. They fit in the previous savings $0.03em$ and
$0.029(J-m)_+$ for sufficiently large $m_0$. Sum the two independent
test bounds over the same records as before, multiplying the first by
the uniform conditional bound for the second. No choice of a large
entry or eigenmode requires a union bound: all cutoffs are fixed by
the data and schedule. Choosing $\xi$ small, then $C_0,m_0$ large,
gives $W^{-cm}$ after including the translation case. $\square$

## Relation to other bounds

This is a written extension of Tang and Lim's tests, not a Lean
formalization. Their [candidate lists](https://github.com/TTYmath/SDPFeasibility_Lean/blob/0c41fec78ee01ededc0bfe4387f330e11d06c3a5/SmoothedSDP/CompactCandidates.lean#L74)
encode dependence on selected observations. Here (1) separates the
parameters seen by those observations from the larger domain used to
link scales. [Schildbach, Fagiano and Morari, Lemma 3.8](https://arxiv.org/pdf/1205.2190#page=11)
bound support dimension by support rank for convex scenario programs.
Their proof uses Radon's theorem, not independent active gradients for
nonconvex rational tests. [Livshyts, Theorem 4](https://arxiv.org/pdf/1811.07038#page=19)
controls deterministic matrix approximation by a regularized column
norm and a net. It does not count two complementary systems fitted to
the same discrete sample. Here the bit lengths bound the sum of the
extra parameter costs in (3).
