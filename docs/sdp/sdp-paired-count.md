# Near-linear sufficient precision for both full-grid SDP margins

Use the [dense rational input and full grid](sdp-precision.md) of
[Tang and Lim, (1)–(2)](https://arxiv.org/pdf/2612.27844#page=2).
Write $d=n(n+1)/2$, $W=2^\ell$ and $N=F_{\rm data}+md\ell$. Each
upper-triangle entry of each of the $m$ matrices is perturbed by an
independent uniform integer from $0$ to $W-1$. Use $f=f_P$ with
$b\ne0$, or $f=f_D$ with $A_0\not\succeq0$.

**Theorem.** For each fixed $0<\delta\le1$ there are positive constants
$c,C_0,C_1,m_0$ such that for $m_0\le m<d$ and $W\ge n^{C_0}$,

$$
\Pr\{|f|\le 2^{-q}\}\le W^{-cm},\qquad
q=\lceil C_1 N m^\delta\rceil .
$$

There is no restriction on the witnesses, the ratio $m/n$, or the
spectrum beyond the dual hypothesis above. Since $m^2<N$, this gives
$O_\delta(N^{1+\delta/2})$ bits. It does not give $O(N)$ uniformly:
the constants depend on $\delta$. Use
[`SufficientPrecision.power`](../../Optimlib/Cone/PositiveSemidefinite/DensePrecision.lean)
if the $O(N\log m)$ margin bound is available. That input remains
unverified. This is not a runtime bound.
A [logarithmic refinement](sdp-log-precision.md) shares variables across
stages and changes the auxiliary sample counts. It gives
$O_\eta(N(\log m)^{1+\eta})$ bits for each fixed $0<\eta\le1$
under the same hypotheses.

The [coefficient budget](sdp-coefficient-budgets.md) charged a large
matrix direction once per retained pivot column. Here we match two
counts. For each equation lost in a random test, we remove a parameter
from a description of the matrix witness. The two descriptions can
use different bases. To count the possible descriptions, we apply
the independent-row bound to **uniformly sampled labels**. To test
the equations, we apply it to the input perturbations in the reverse
order of precision.

## What changes in the precision proof

Use the [cost functions](sdp-precision.md#a-cost-budget) $F_x,F_Y$ and
$F=\min(F_x,F_Y)$ with

$$
\sigma=\delta/3,\quad a=m^{1-\sigma},\quad
R=2^{3\lceil CN/a\rceil},\quad K=\xi m,\quad
T=\lceil C_2 K^{1+2\sigma}\rceil,\quad \epsilon=R^{-8T/3}.
$$

Here $C$ is a sufficiently large absolute constant. Use the
[coefficient schedule](sdp-coefficient-budgets.md#reserving-room-for-large-coefficients)
with its fixed $\kappa$, choosing $\xi$ small and $C_2$ large as there.
Then $-\log_2\epsilon=O_\delta(Nm^\delta)$. It suffices to bound the
event with threshold $\epsilon$.

The new base still satisfies $\log_2 R\ge 3Cd\ell$ and
$T\log_2R/N\to\infty$ uniformly. The [normalization and high-cost
translation proof](sdp-coefficient-budgets.md#precision-and-coefficient-sizes)
requires only these size comparisons. In particular the [dense
characteristic-polynomial bound](sdp-diagonal-shifts.md#a-bound-from-one-diagonal)
gives $-\lambda_{\min}(A_0)\ge2^{-O(N)}$ in the dual case. Thus the
normalization loss $2^{O(N)}$ is absorbed by $R^{T/3}$, without a
separate spectral term in the precision. On a small-margin draw we
have $\|x\|_\infty=1$, $Y\succeq0$, $\operatorname{tr}Y=1$ and

$$
S=tA_0+A^*x,\quad S\succeq-R^{-T}I,\quad
\|SY\|_F\le2R^{-T},\quad \|A(Y)-ub\|_2\le R^{-T}.
$$

Use [`DenseSDP.primal_slack` or `dual_slack`](../../Optimlib/Cone/PositiveSemidefinite/RecordSlack.lean)
with a normalized pair, $R=2^r$ and an integer precision $q$.
[`RecordPrecision.Budget`](../../Optimlib/Analysis/RecordBudget.lean)
requires $600N\le rT$ and $8rT\le3q$. For $|f|\le2^{-q}$,
`SlackBounds.lower` and `.product` give the two bounds on $S$ above.
Use $t=0$ for primal feasibility. For dual feasibility use the single
$t$ returned for the pair, not a separate value for each stage.
The cost matrix stays exact. Omit $ub$ in the dual case.

Give matrix $h$ weight $w_h=\log_R z_h$ if its largest absolute fixed
entry $z_h$ exceeds $R$, and zero otherwise. Put
$k(g)=\#\{h:w_h>g\}$. The sum of the numerator bit lengths gives
$\sum_h w_h=O(a)$. This suffices for both [vector-subspace tests](sdp-coefficient-budgets.md#vector-subspace-block-test-on-v)
and the [matrix row test on V](sdp-coefficient-budgets.md#matrix-subspace-row-test-on-v).
Indeed their extra exponent loss is $O_\delta(a)=o(m)$ by (3) there,
and $aL^2=O_\delta(m)$ for $L=O_\delta(1+\log\log m)$. Thus only the
**matrix-subspace count and its test on P** need replacing.

In this case take the selected scale $A\le T$, cost $\beta=F_Y(A)=F(A)$,
subspace $E$ of dimension $e$ and height $D$, and projected matrix $Y_0$.
In particular $0.03e\le\beta=\log_W D+0.03e<\xi m$ and
$\|Y-Y_0\|_F\le R^{-A}$. Recall the grid $u_i$, $s_i$ and exponents:

$$
\begin{aligned}
&\alpha=1/(1+\sigma),\quad 0=u_0<u_1<\cdots<u_L=1,\quad
s_i=\lfloor Au_i\rfloor\ (1\le i<L),\quad s_L=A-100,\\
&g_i=(\kappa/2)A\min(u_i,1-u_i),\qquad
\psi_i=\beta(1-u_i-2g_i/A)^\alpha+0.04,\\
&\psi_i\ge\beta(1-u_{i-1}^\alpha)+0.03,\qquad
\psi_{L+1}=0,\qquad \Delta\psi_i=\psi_i-\psi_{i+1}.
\end{aligned} \tag{1}
$$

The two orders are increasing $i$ for labels and decreasing $i$ for
$P$. Both $s_i$ and $s_i+g_i$ increase strictly. We use the
[fitted-row bound](sdp-coefficient-budgets.md#counting-only-the-parameters-of-a-row-test)
with stage tolerances $R^{-s_i+40}$ and $R^{-A+s_i+2g_i+40}$ respectively.
Its hypotheses include approximation in affine **coefficient norm** to
within $R^{-10}$ times the tolerance. All matrix norms below are
operator norms unless specified. We allow a factor $R$ for polynomial
dimension factors and use $R$ large enough to dominate $n^{O(n^2)}$
for the fixed powers in the proof.

## Two factorizations and a common count

For $H=Y_0+2R^{-A}I$, use [`PairedPivot.regularization`](../../Optimlib/Analysis/WitnessRegularization.lean)
with error $R^{-A}$ to obtain positive definiteness and trace at least one.
Use [`exists_factors`](../../Optimlib/Analysis/PivotFactors.lean) with $n\ge2$
and $R\ge n^{40n^2}$ for the largest-diagonal elimination of
[Tang and Lim, (97)–(98)](https://arxiv.org/pdf/2612.27844#page=19).
The Lean version gives a full factorization in the original row
coordinates, with the pivot order $\sigma$ stored separately:

$$
H=L_H\operatorname{diag}(\delta)L_H^\top,\qquad
\|L_H\|,\|L_H^{-1}\|\le R.
$$

Write $v_l=L_H[:,l]$. Use `Factors.antitone` for the pivot order,
`Factors.first` for $\delta_1\ge1/n$ and `Factors.tail` for the positive
semidefinite remainder of Frobenius norm at most $nR^{-s_i}$.
At stage $i$, `kept` includes every pivot at least $R^{-s_i}$, including
equality. Write $r_i$ for its cardinality and $r=r_L$. Only the first
$r$ pivot indices enter the count. Do not count all completions of
the permutation.

For the other factorization put

$$
B_i=tA_0+\sum_{w_h>g_i}x_h\bar A_h+R^{g_i+5}I,\qquad B=B_L.
$$

Use [`DenseSDP.stage_bounds`](../../Optimlib/Cone/PositiveSemidefinite/StageMatrix.lean)
with $r>0$, $R=2^r\ge\max(W,2mn,2n)$, $g_i\ge0$,
$\|x\|_\infty\le1$ and $\lambda_{\min}(S)\ge-1$.
It gives $B_i\succ0$, $\|B_i-S\|_F\le R^{g_i+6}$ and
$\|B_i-B\|_F\le R^{g_i+7}$ on the original grid. Use $g_L=0$.
Let $\lambda_j(B)$ denote the eigenvalues in decreasing order.
For $l\le r_i$ define

$$
b_{il}=\#\{j:\lambda_j(B)>\delta_l R^{s_i+g_i+20}\},\qquad
D_i=\sum_{l=1}^{r_i}(n-l+1-b_{il}),\qquad J=D_L. \tag{2}
$$

Use [`PairedPivot.positions`](../../Optimlib/Analysis/PivotPositions.lean)
for $D_i$ with $F=R^{g_i}$ and $z=R^{-s_i}$. The test in `large` is
strict. Indices in Lean start at zero. Use `large_initial` for the
eigenvalue prefix and `large_subset` for nesting in the pivot index.
Use [`Schedule.positions_monoOn`](../../Optimlib/Analysis/PivotSchedule.lean)
for monotonicity across stages. `Stage.position_bounds` gives
$b_{il}\le n-l$ in one-based notation and
$r_i(r_i+1)/2\le D_i\le n^2$. Thus $J$ counts retained equations
after projection, not all positions in the first $r$ columns.

### A rational factorization with no permutation cost

We need bases that depend rationally on the few coefficients in $B_i$.
For counting purposes we may lose a factor two in probability to fix
one invertible real matrix $G$ such that simultaneously at all stages

$$
B_i=M_i\operatorname{diag}(\pi_{ij})M_i^\top,\quad
\|M_i\|,\|M_i^{-1}\|\le R,\qquad
R^{-1}\lambda_j(B_i)\le\pi_{ij}\le R\lambda_j(B_i). \tag{3}
$$

Use [`SharedMeasurements.exists_factorization`](../../Optimlib/Analysis/SharedFactorization.lean)
for (3). Supply a finite sample, one positive definite matrix per stage
and draw, $n\ge2$, $L(n+1)+1\le n^3$ and $R\ge n^{40n^2}$.
The result gives one invertible $G$ and a subset of at least half the
sample. On this subset, use `IsFactorization.eq`, `.norm`, `.inv` and
`.bounds` for all stages. The eigenvalues are in decreasing order;
the pivots need not be ordered. Count the subset without conditioning
the random tests on membership.

Use [`exists_minor_bounds`](../../Optimlib/Analysis/SpectralMinor.lean)
for positive semidefinite inputs, including singular matrices. The
lower bound on each leading minor of order $j$ is
$n^{-16j}\prod_{h\le j}\lambda_h(B_i)$. The upper bound on the
absolute value of any minor of that order is
$n^{6j}\prod_{h\le j}\lambda_h(B_i)$. This version uses a finite
integer grid for the choice of coordinates, not Gaussian sampling.

For polynomial inputs of degree at most one, use
[`LeadingFactor.column_polynomials`](../../Optimlib/Analysis/FactorPolynomial.lean).
Each column of $M_i$ has a common denominator, positive when $G$ is
invertible and $B_i$ is positive definite. The numerator and denominator
degrees are at most $n$. They use only variables allowed in $B_i$.
See [`shared_record` and `rational_column`](../../OptimlibTest/SharedMeasurements.lean).
For the record schedules, [`exists_stage_factorization`](../../Optimlib/Cone/PositiveSemidefinite/StageFactorization.lean)
uses the normalized slack bounds instead of requiring positive
definiteness separately. Use [`stage_column`](../../Optimlib/Cone/PositiveSemidefinite/StagePolynomial.lean)
for the specific $B_i$ above. The entire column, including its
denominator, uses at most $1+k(g_i)$ variables. See
[`primal_family`, `dual_stage` and `column_support`](../../OptimlibTest/StageMatrix.lean).

### Why each direction removes a parameter

For $U_{il}=M_i[:,1:b_{il}]$ use
[`PairedPivot.Stage`](../../Optimlib/Analysis/PairedPivot.lean) with
$F=R^{g_i}$, $z=R^{-s_i}$ and $q=R^{-A}$. Supply $qR^{100}\le z$,
$\|SY\|\le 2q$, $\|H-Y\|\le Rq$ and the two stage errors above.
For each retained $l$, `Stage.pivot` gives
$\pi_{ij}\ge\delta_l R^{s_i+g_i+18}$ for $j\le b_{il}$. Use
`Stage.overlap` for $k\le l$:

$$
|(M_i^\top v_k)_j|\le R^{-s_i-8}/\delta_l. \tag{4}
$$

Use `Stage.right_inverse` for a right inverse on the selected rows
of norm at most $R^4$, with zero entries on the first $l$ pivot
coordinates. The result also covers an empty row set.
`Stage.column` returns $\tilde v_l$ with
$U_{il}^\top\tilde v_l=0$, unchanged first $l$ pivot entries and
$\|\tilde v_l-v_l\|\le R^{-s_i-3}/\delta_l$.
Use `Stage.fitted` for all retained columns together:

$$
\widehat H_i=\sum_{l\le r_i}\delta_l\tilde v_l\tilde v_l^\top,
\qquad \|\widehat H_i-H\|_F\le R^{-s_i+4}. \tag{5}
$$

For both record schedules, see
[`all_stages`](../../OptimlibTest/PairedPivot.lean). These results give
the corrected columns, not a rational parametrization with exactly
$D_i$ free coordinates. The latter step remains unverified.

For the fit, let each pivot be one free scalar. The last $n-l$ entries
of $\tilde v_l$ have $n-l-b_{il}$ free coordinates. More explicitly,
for the restricted system $Cz=f$ use the particular solution
$C^\top(CC^\top)^{-1}f$ and the kernel projection
$I-C^\top(CC^\top)^{-1}C$. Apply this projection to a fixed matrix
with $n-l-b_{il}$ columns and use the resulting columns as a basis.
One generic matrix works for every chosen realization of this size:
for each of the finitely many systems the rank failure is a proper
algebraic condition. Fix these matrices before counting. This avoids
recording separate choices of free indices at every pivot and scale.
The model has $D_i$ ordinary parameters of total degree at most three;
its other parameters are $t$ and the $k(g_i)$ retained coordinates of
$x$. Only these latter parameters enter the denominators.

For each count, fix the integer records and any minor indices. The
rank and pivot inequalities apply to the original witnesses only. On
the compact domains used for counting, keep denominators bounded away
from zero; do not require the limiting candidates to satisfy eigenvalue
threshold tests.

## Counting the labels as independent observations

For [Tang and Lim, (123)–(129)](https://arxiv.org/pdf/2612.27844#page=25),
use [`exists_minor_catalogue`](../../Optimlib/Analysis/MinorCatalogue.lean)
with rank $e\ge1$ and height bound $D\ge1$. It gives one set of at most
$C D^{e+1}$ possible keys $K_0$ for all such rational subspaces.
This counts a choice of basis for each projected integer lattice,
not all bases of bounded length. No short-basis hypothesis is required.

Let $V_E$ have the chosen basis vectors of the saturated lattice
$\operatorname{coef}(E)\cap\mathbb Z^d$ as columns. Write
$\operatorname{coef}(Y_0)=V_E\theta$. For the alphabet
$\mathcal Q=K_0[-1,1]^e\cap\mathbb Z^e$ use `minorLabels`.
`LabelMinor.alphabet` gives membership of each column $q_p$ of $V_E^\top$
and the size bound below. Use [`IsLabel.apply_sum`](../../Optimlib/Analysis/LabelForm.lean)
to evaluate $q_p^\top\theta$. Use [`eq_of_label_table`](../../Optimlib/Analysis/LabelChange.lean)
to recover the subspace from the full table.

For $Q=|\mathcal Q|$, $b=\log_W Q$ and $W^{0.001}\ge3$, use
[`logb_labels_le`](../../Optimlib/Analysis/LabelProbability.lean) for
the second bound:

$$
3\le Q\le 3^eD,\qquad b\le\beta-0.029e.
$$

`minorLabels_norm` bounds every label norm by $e^2D$.
For $1\le e<m$, $4m\le W^{0.001}$, $W^m\le R$ and cost at most
$2K$ with $0\le K\le0.001m$, [`exists_minor_cover`](../../Optimlib/Analysis/MinorCover.lean)
gives the norm bound $R/2$ and at most $CW^{4eK}$ keys.
Fix $K_0$ and all the integer counts in (2), the $r_i$ and the
ordered $r$ pivot indices, in addition to $A,e,D$.

Write $\rho_i=R^{-s_i+40}$. At any true fit, each interval of length
$10\rho_i$ contains at most
$W^{\beta(1-u_i^\alpha)+0.001}$ values $q^\top\theta$, counting labels
with multiplicity. At $i=L$ it contains at most one.
Use [`labelBound_of_cost`](../../Optimlib/Analysis/LabelInterval.lean)
with the distance and scale inequalities for the relevant cost index
and $u=u_i^\alpha$. It counts distinct labels, including those with equal
values. For the probability under an independent uniform draw from the
alphabet, use [`LabelBound.expect_le`](../../Optimlib/Analysis/LabelProbability.lean).
This is not a distributional assumption on the SDP witnesses.

Use [`PairedSavings.alphabet`](../../Optimlib/Analysis/AlphabetSavings.lean)
with $f_i=u_i^\alpha$. For $1\le i<L$ it keeps
$q_i^*=b-\beta(1-u_i^\alpha)-0.001$ if that expression is at least
$0.001$, and sets it to zero otherwise. It uses $q_0^*=0$ and
$q_L^*=b$. Write $\Delta q_i^*=q_i^*-q_{i-1}^*$. Use
`hasPayments` with the reverse exponent bound from (2) of the
[coefficient schedule](sdp-coefficient-budgets.md#reserving-room-for-large-coefficients).
Its `gap_bounds` field gives

$$
b-q_{i-1}^*\le\beta(1-u_{i-1}^\alpha)+0.002\le\psi_i-0.028. \tag{6}
$$

Use `HasPayments.mono` for monotonicity. Discard initial zeros in the
row bound; the remaining probabilities $W^{-q_i^*}$ lie between
$W^{-m}$ and $1/2$, including $1/Q$ at the final stage.

### Reducing the number of positions tested

Set $M=\min(d,J+e+1+k(0))$. Use
[`PolynomialCount.table_count_of_polynomials`](../../Optimlib/Analysis/PolynomialTable.lean)
for a finite set $T$ of tables. Supply the label polynomials
$v_q=q^\top\theta$ in $e$ coordinates and the rational predictions
$g_p$ for $\operatorname{coef}(\widehat H_L-2R^{-A}I)_p$. Each table
$y$ must admit parameters with nonzero denominators and

$$
|v_{y_p}-g_p|\le\rho_L,\qquad |v_q-v_{q'}|\ge4\rho_L\quad(q\ne q').
$$

For $M<d$, use at most $M$ variables in total. With polynomial degrees
at most $n^a$, $d\le n^2$, $n,Q\ge2$ and $M\ge1$, the theorem gives a
set $s$ of exactly $M$ positions with
$|T|\le n^{(26+a)M}Q^{3e}|\{y|_s:y\in T\}|$.
The [two-table example](../../OptimlibTest/RowCompression.lean) includes
equality at the separation threshold. For an existing compact polynomial
domain use [`Chart.table_count`](../../Optimlib/Analysis/TableCompression.lean).
These results require the rational predictions, not only the error bound (5).

### Counting a fixed subset

For any fixed $M$ positions, draw independent uniform elements $z_p$
from $\mathcal Q$. Count only restrictions of tables from genuine
witnesses. The limiting candidate above reconstructs the table; the
original witness supplies the fits at all scales. Take as targets
$z_p^\top\theta-\operatorname{coef}(Y_0)_p$. They vanish at the sample.
Their fresh probabilities at $5\rho_i$ are at most $W^{-q_i^*}$ by the
interval estimate. Fit the constants by (5) with the shift subtracted.
The error is at most $R^{-s_i+5}$ and the slopes are unchanged. The
stage has at most $D_i+e+1+k(g_i)$ parameters. The indices of the
subset need not be independent of a table: we already paid for all
choices and apply the probability estimate to each fixed subset.

Use [`restriction_card_le_of_savings`](../../Optimlib/Analysis/TableProbability.lean)
with the fitted-row probability and an enumeration of the chosen positions.
For a separated schedule and uniform label sampling, use
`RationalFamily.label_count`. Write
$d_i=D_i+e+1+k(g_i)$. Since $\sum_i\Delta q_i^*=b$, the exponent
of $W$ apart from prefactors is bounded by

$$
Mb-\sum_i\Delta q_i^*(M-d_i)_+
=\sum_i\Delta q_i^*\min(M,d_i)\le\sum_i\Delta q_i^*d_i.
$$

For $\sum_{i:g_i<w}\Delta q_i^*\le14w/\kappa$, use
[`PowerGrid.IsGrid.charges`](../../Optimlib/Analysis/PowerCharges.lean)
with $0\le b\le\beta$, then
[`Charges.alphabet_le`](../../Optimlib/Analysis/PowerChargeBound.lean) with $\beta^p\le A$.
Use `Charges.total_le` for the combined label and row losses.

Including the compression factor, the number of full tables for these
fixed records is at most

$$
n^{O_\delta(em+J)}\,
W^{\sum_i D_i\Delta q_i^*+O(e\beta)+O_\delta(a)}. \tag{7}
$$

Indeed $M=O(J+m)$, the distinguished count per stage is $O(e+1+a)$,
$L^2=O_\delta(\log n)$ and $aL^2=O_\delta(m)$. This absorbs the
$n^{O((e+1+a)L^2)}\exp(O(ML^2))$ prefactor. If $M=d$ the stage sizes
are still $O(M)$ since $m<d$.

## Testing the remaining directions on P

Fix a table, hence $E$. Split the grid as in [Tang and Lim, (67)](https://arxiv.org/pdf/2612.27844#page=12).
The $V$ test discussed above saves $m(\beta+0.04)-O(e\beta)-O_\delta(a)$.
If $J\le m$ omit the $P$ test. Otherwise fix $V$. Write $M_B=M_L$
for the factor of $B$ in (3). On the $l$th column of
$\mathcal C(S)=(L_H^\top S L_H)_{jl}$, $l\le r,\ j\ge l$, eliminate
the span of the columns of

$$
F_l=(L_H^\top M_B)[l:n,1:b_{Ll}].
$$

The full column rank condition concerns the trailing rows in the
pivot order. See [the right inverse for the retained directions](#why-each-direction-removes-a-parameter). Choose a maximum absolute determinant set of
$b_{Ll}$ rows. Subtract their linear prediction from every other row,
retaining just the differences. Denote this operation by $P_l$.
Its prediction coefficients have magnitude at most one by Cramer's
rule. It has a right inverse of norm one by filling the deleted entries
with zero. The complement indices cost at most $n^J$ choices in total.
If $b_{Ll}=0$, use the identity. Write $\mathcal C'$ for
the resulting map to $\mathbb R^J$.

Use [the minor construction (78)–(79)](https://arxiv.org/pdf/2612.27844#page=14)
with $\mathcal C'$ instead of $\mathcal C$. The right inverse first
inserts zeros as above, then completes the symmetric matrix, conjugates
by $L_H^{-\top},L_H^{-1}$ and expands in the split basis. Its norm
is at most $\sqrt2\|L_H^{-1}\|^2$. Thus the maximum-volume minor $D_*$
has $\|D_*^{-1}\|\le\sqrt{2Jd}\|L_H^{-1}\|^2\le R^3$. There are at
most $n^{2J}$ choices of its indices. At least $J-e$ selected indices
$\mathcal K$ correspond to independent columns of $P$. Fix the other
columns. All indices are summed over, not conditioned on being selected.
The projection coefficients and the minor itself remain rational
functions of the fitted parameters.

Take the target residuals

$$
\big[D_*^{-1}(\mathcal C'(S)-\mathcal C'(S_{\rm obs}))\big]_{\mathcal K}.
$$

For resampling, freeze $S_{\rm obs},x,\theta,t,L_H,M_B,P_l,D_*$
at their observed values. Only the tested columns in $S$ vary. The
targets vanish at the sample and each slope is exactly $x$ on its own
column by the minor identity. The [fresh-row estimate](sdp-coefficient-budgets.md#reserving-room-for-large-coefficients)
therefore gives probabilities at most $W^{-\psi_i}$.

For $l\le r_i$ approximate the subtracted column using

$$
L_H^\top S_{\rm obs}v_l=\delta_l^{-1}L_H^\top
\big[S_{\rm obs}Y+(S_{\rm obs}-B)(H-Y)+B(H-Y)\big]L_H^{-\top}e_l.
$$

In the last term keep only the first $b_{il}$ directions of (3) for
$B$. For every remaining index $j$, (2)–(3) give
$\pi_{Lj}\le\delta_l R^{s_i+g_i+21}$. The norm of the discarded part
of $B$ is therefore at most $\delta_l R^{s_i+g_i+23}$. Including the
first two terms, the column error before projection is at most
$R^{-A+s_i+g_i+27}$, since $\delta_l\ge R^{-s_i}$,
$\|S_{\rm obs}-B\|\le R^6$ and $\|H-Y\|_F\le R^{-A+1}$.
The projections have norm at most $n+1$. Combining columns and applying
$D_*^{-1}$ gives error at most $R^{-A+s_i+g_i+30}$ using the bound
$\sqrt n(n+1)\sqrt{2Jd}\|L_H^{-1}\|^2\le R^3$ for the combined
factor. In particular the error is at most $R^{-A+s_i+2g_i+30}$.

The first $b_{Ll}$ directions vanish under $P_l$. Fit the others by
$b_{il}-b_{Ll}$ scalar coefficients in the projected columns of
$L_H^\top M_B$. For $l>r_i$ fit all $n-l+1-b_{Ll}$ projected entries
freely. The total is

$$
\sum_{l\le r_i}(b_{il}-b_{Ll})+
\sum_{r_i<l\le r}(n-l+1-b_{Ll})=J-D_i.
$$

The fit has at most $m+e+1+J-D_i$ parameters including $x,\theta,t$.
Only $\theta,t$ and the $k(0)$ coordinates of $x$ in $B$ need be
distinguished; these coordinates are already counted in $m$. All elimination
factors, projections and inverses are rational in these variables by
minors and the adjugate formula. A fixed number of successive matrix
operations with polynomial sizes and common denominators gives degrees
$n^{O(1)}$. The remaining variables enter linearly. Only the constant
term of each target row changes.

Applying the fitted-row bound in reverse order therefore saves at least

$$
\sum_i (D_i-m)_+\Delta\psi_i-O(e\beta) \tag{8}
$$

in the exponent of $W$, up to $n^{O_\delta(em+J)}$. Indeed the excess
at stage $i$ is at least $D_i-m-2e-1$ and $\psi_1\le\beta+0.04$.
For $J>m$, $J-e$ is comparable to $J$, so the model sizes are within
the required constant factor of the number of rows. For $J\le m$
the sum in (8) is zero.

## Pairing the two counts

Use [`PairedSavings.exact_netCharge_le`](../../Optimlib/Analysis/PairedSavings.lean)
with $D_L=J$, $q_0^*=\psi_{L+1}=0$, $q_L^*=b$ and the gaps in (6).
The inputs $D_i$ and $q_i^*$ must be nondecreasing. The conclusion is

$$
\sum_i D_i\Delta q_i^* - \sum_i(D_i-m)_+\Delta\psi_i
\le mb-0.028(J-m)_+.
$$

Use `exponent_le` with $b\le\beta-0.029e$ and the $V$ saving.
Include the error $O(e\beta)+O_\delta(a)$ in the supplied saving.
The resulting upper bound is

$$
-0.029em-0.04m-0.028(J-m)_++O(e\beta)+O_\delta(a).
$$

For clarity, the label count bounds the number of possible subspaces
before splitting the grid. Use [`IsComplement.compare_matrix`](../../Optimlib/Cone/PositiveSemidefinite/AuxiliaryProbability.lean)
for the factor two of [Tang and Lim, Lemma 11](https://arxiv.org/pdf/2612.27844#page=18).
Use [`two_tests`](../../Optimlib/Cone/PositiveSemidefinite/AuxiliaryTests.lean)
with a $V$ fit and a $P$ fit for each split outcome mapping into the
original-grid subset. The second probability bound must hold for every
fixed $V$ that passes the first test. No independence of the test
outcomes or distributional assumption on the labels is required.

There are $n^{O(rL)}$ choices of pivot indices, counts $r_i,b_{il}$
and $r$, absorbed by $n^{O_\delta(m+J)}$ because $r^2\le2J$ and
$L^2=O_\delta(m)$. The alphabet and minor counts, polynomially many
choices of $A,e$, and at most $W^{2\xi m}$ choices of $D^2$ give in
total the same prefactor $n^{O_\delta(em+J)}$ and an additional
$W^{O(e\xi m)}$. Choose $\xi$ small, then $C_0,m_0$ large. Since
$J\le m+(J-m)_+$ and $a=o(m)$, the remaining exponent is at most
$-c'm$ for some $c'>0$. Restore the factor two for $G$ and add the
vector and translation cases. Decreasing the constant gives the
claimed $W^{-cm}$. $\square$

## Related methods and limits

- [Nie, Ranestad and Sturmfels, Lemma 6](https://arxiv.org/pdf/math/0611562#page=10)
  and [Theorem 7](https://arxiv.org/pdf/math/0611562#page=11)
  count dimensions for exact complementary pairs via their common
  kernel and image. Generic transversality does not bound probabilities
  for near contact on a finite grid. Here (4) supplies a quantitative
  replacement at each precision.
- [Ballard, Demmel, Dumitriu and Rusciano, Theorem 4.3](https://arxiv.org/pdf/1909.06524#page=6)
  analyze randomized rank-revealing URV at a prescribed split. We need
  only the much weaker factors in (3), but need all splits and rational
  dependence on the matrix coefficients. The grid used to select the basis
  does not perturb the SDP.
- [Zhang and Kileel, Theorem 2.6](https://arxiv.org/pdf/2311.05116#page=6)
  and [Lemma 2.17](https://arxiv.org/pdf/2311.05116#page=11)
  control metric covers of regular sets and the regularity of rational
  images. A one-scale cover does not give the weighted count (7) for
  the finite alphabet at several precisions. We use Tang and Lim's
  [independent-row induction](https://arxiv.org/pdf/2612.27844#page=23)
  and [label separation](https://arxiv.org/pdf/2612.27844#page=26)
  in place of a metric cover. Their [Lean refinement estimate](https://github.com/TTYmath/SDPFeasibility_Lean/blob/0c41fec78ee01ededc0bfe4387f330e11d06c3a5/SmoothedSDP/RefinementCost.lean#L93)
  concerns the original lists, not the paired count above.
