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

Here $\log$ is natural. The Lean statement is
[`DenseSDP.SufficientPrecision Real.log`](../../Optimlib/Cone/PositiveSemidefinite/DensePrecision.lean).
The [counting assumptions](#summing-the-probabilities) needed for this
unrestricted probability bound are not yet verified. For the verified **low-height** event,
use [`DenseSDP.exists_record_low_le`](../../Optimlib/Cone/PositiveSemidefinite/RecordLowHeight.lean).
For either margin it gives $W^{-m/4}$ under the joint rank and height
budget with $\eta=1/2$. Do not apply this estimate to all small margins.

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

Use [`RecordPrecision.exists_parameters`](../../Optimlib/Analysis/RecordBudget.lean)
with $B\ge10^{15}$, $C\ge1$ and $0<\xi\le10^{-3}$. It supplies a
threshold for $m$. For larger $m$, [`DenseSDP.record_bounds`](../../Optimlib/Cone/PositiveSemidefinite/DenseRecord.lean)
gives the bounds on $\sigma,p$ and $T\log_2 R$.
Use [`RecordPrecision.scale_bounds`](../../Optimlib/Analysis/RecordScale.lean)
for $\log_2 R\ge3Cd\ell$ (via `scale_bits_le`), $W^{2K}\le R$,
and the zero-subspace exclusion.

Use `DenseSDP.primal_record` or `DenseSDP.dual_record` at
$q=\lceil128BC\xi N\log m\rceil$. Supply $n\ge2$, $m<d$, $W\ge n^{100000}$,
the parameters above and the relevant input condition on $b$ or
$A_0$. The Lean theorems use $|f|\le2^{-q}$, not the entire event
$|f|\le\epsilon$.
They return normalized witnesses, the residual bound, and
`DenseSDP.RecordCases`. Use `primal_record_cross` or `dual_record_cross`
for two draws and the projected cross error. The
[public API tests](../../OptimlibTest/DenseRecord.lean) check both orders.
Pass the same witnesses and the budget from `(P.record_bounds ℓ hp).budget hp`
to [`primal_slack` or `dual_slack`](../../Optimlib/Cone/PositiveSemidefinite/RecordSlack.lean).
They bound $\|SY\|_F$ by $2R^{-T}$ and give $S\succeq-R^{-T}I$
without a separate product assumption. Use
[`record_stage_bounds` and `exists_stage_factorization`](../../Optimlib/Cone/PositiveSemidefinite/StageFactorization.lean)
with multiplier $1$ or $\lambda$ for the two schedules. The latter
requires $n\ge400$ and $L\le150\log m$. See the
[full-grid applications](../../OptimlibTest/StageMatrix.lean).

For the translation count, use
[`DenseSDP.record_high_le`](../../Optimlib/Cone/PositiveSemidefinite/RecordHighCost.lean)
with the same dimension and width bounds. The [geometric construction](../../Optimlib/Cone/PositiveSemidefinite/TranslationConstruction.lean)
requires no additional assumptions.
The tests [`high_primal` and `high_dual`](../../OptimlibTest/TranslationCount.lean)
use the witness and residual conditions in `DenseSDP.RecordEstimates`.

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

Use [`ApproximationProfile.F_attained` and `G_attained`](../../Optimlib/Analysis/ApproximationProfile.lean)
for the two minima, and `F_monotone` and `G_monotone` for monotonicity.
[`RationalSubspace.finite_height_le`](../../Optimlib/Analysis/FiniteHeight.lean)
gives finiteness. For a count at fixed positive rank, use
[`RationalSubspace.exists_height_count_bound`](../../Optimlib/Analysis/HeightCount.lean).
Use [`ProfileRecord.bounds`](../../Optimlib/Analysis/ProfileRecord.lean)
with $F(T)<K$ and $\nu=\log_W\sqrt2$ for

$$
0.03\le G(s)\le F(s)+\nu\le K+\nu\le2K. \tag{1}
$$

Use `IsRecord.approx` for the selected winner's distance bound
$\operatorname{dist}(v,E)\le R^{-(A-1)}$. The two minima need not agree.

## Nested minimizers

Apply [`PenalizedMinimizer.isSubmodular`](../../Optimlib/Analysis/PenalizedGram.lean)
at the earlier scale with $1<W$. For $1\le R$ and $s\le t$, supply the
result to [`mixed_le`](../../Optimlib/Analysis/PenalizedMinimizer.lean) for

$$
G_{v,s}(U\cap V)+G_{v,t}(U+V)\le G_{v,s}(U)+G_{v,t}(V). \tag{2}
$$

Use `IsChoice.le` and `IsChoice.unique` for the least-dimensional
minimizers. See [`chain`](../../OptimlibTest/ProfileRecord.lean) for
existence, uniqueness and inclusion at all scales. This applies the
[Topkis comparison](https://eml.berkeley.edu/~fechenique/lecture_notes/echenique_MCS.pdf#page=30)
to a changing penalty.

## Selecting a record

Use [`ProfileRecord.exists_record`](../../Optimlib/Analysis/ProfileRecord.lean)
with $F(T)<K$. It selects a strict record $A$ on the vector or matrix
side and a winning rational subspace $E$. The fields `lower`, `upper`
and `record` give $B\le M_A=A/G(A)^p\le3B$ for the running maximum
$M_t=\max_{1\le s\le t}s/G(s)^p$.
Write $e=\dim E$, $D=h(E)$ and $\beta=C(E)$. Read `cost_lower`,
`cost_upper`, `time_lower` and `profile` for

$$
0.03e\le\beta=\log_W D+0.03e\le2K,\qquad A\ge B\beta^p,\qquad
F(s)\ge\beta(s/A)^\alpha-\nu\quad(1\le s\le A). \tag{3}
$$

For $e<z/H$, use `IsRecord.clipped` with $\delta_0=1/(30eH)$ for

$$
F(s)\ge\beta\min\{1,s/((1-\delta_0)A)\}-\nu. \tag{4}
$$

Use [`ProfileRecord.alternatives`](../../Optimlib/Analysis/RecordSchedule.lean)
for the case split. In the high-cost case use `highCost_iff`. Otherwise
use `Scheduled.small` or `Scheduled.large` for the appropriate grid. The two grids
depend only on $A,e,D$, the side and the input sizes.
The alphabet exponents also use the [already counted minor](sdp-paired-count.md#counting-the-labels-as-independent-observations)
$K_0$, which determines the alphabet.

## What the two counts require

Use [`Scheduled.exists_complement`](../../Optimlib/Cone/PositiveSemidefinite/ComplementDirections.lean)
for [Tang and Lim, Lemma 10, (91a)–(91b)](https://arxiv.org/pdf/2612.27844#page=17).
It needs only the superspace cost comparison in `Scheduled.extension`,
not equality $F_v(A)=\beta$. For a fixed $E$, choose the same basis
before both tests with `AuxiliaryGrid.exists_complement`. The integer
columns span the orthogonal complement. Each has norm at most
$W^{0.08}$ and their linear map does not decrease lengths.
For matrices use [`matrix_span` and `matrix_lower`](../../Optimlib/Cone/PositiveSemidefinite/AuxiliaryShift.lean)
with the undoubled upper triangle of each direction.

For [Lemma 11](https://arxiv.org/pdf/2612.27844#page=18), use
[`IsComplement.compare_vector` or `compare_matrix`](../../Optimlib/Cone/PositiveSemidefinite/AuxiliaryProbability.lean)
with any event on the realized matrices. They give the factor two
for the independent grids $V,P$. Use `adjoint_eq` or `apply_eq` for
the identity on $E$. See the [examples](../../OptimlibTest/AuxiliaryGrid.lean),
including the case of zero complementary directions.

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
$R_*$. For [Tang and Lim, Lemma 12](https://arxiv.org/pdf/2612.27844#page=18)
use [`short_interval_of_scale`](../../Optimlib/Analysis/ShortInterval.lean).
For the actual record precision, pass the normalized vector and trace
to [`DenseSDP.record_fresh`](../../Optimlib/Cone/PositiveSemidefinite/RecordFresh.lean).
The resulting profiles apply to either witness, regardless of which
one selected the subspace.

Use [`FreshProfile.power` or `FreshProfile.small`](../../Optimlib/Analysis/FreshProfile.lean)
at a positive stage for both probabilities above. They allow arbitrary
coordinate offsets, a common interval size between $W^{1/4}$ and $2W$,
and radius ten times the tolerance. Use `Fresh.transfer` for a test at
five times the tolerance with at most that much additional pointwise
error. See the [paired example](../../OptimlibTest/ShortInterval.lean).

For the label count, use
[`DenseSDP.exists_record_minor_cover`](../../Optimlib/Cone/PositiveSemidefinite/RecordLabels.lean)
to choose a common list of at most $cW^{4e\xi m}$ minor keys for
rank $1\le e<m$. Apply `MinorCover.covers` to the selected subspace,
then `record_labelSchedule` to the resulting integer basis. Use
`min_le_right` for the matrix side of the joint profile.
`Scheduled.exists_coordinates` supplies coordinates at distance at most
$R^{-(A-1)}$. The result covers **all** labels of the selected alphabet,
each of norm at most $R/2$. See [`record_table`](../../OptimlibTest/MinorCatalogue.lean).
Use [`LabelSchedule.small` and `LabelSchedule.power`](../../Optimlib/Analysis/LabelSchedule.lean)
for the stage bounds. See [`final_small` and `final_power`](../../OptimlibTest/RecordLabels.lean)
for uniqueness at the two final indices.

For alphabet size $Q$ use $b_*=\log_W Q\le\beta-0.029e$.
Use [`PairedSavings.alphabet` and `HasPayments`](../../Optimlib/Analysis/AlphabetSavings.lean)
for the intermediate cutoff $0.001$ and the exact final exponent.
For each schedule, `Bounds.payments` supplies the paired inequalities
and `HasPayments.rounded_gaps` gives (4) of the
[logarithmic proof](sdp-log-precision.md#a-schedule-with-a-logarithmic-number-of-stages).
See [`rounded_small` and `rounded_large`](../../OptimlibTest/ProfileRecord.lean)
for the bound on the net charge. For rational row models use
[`RationalFamily.target_le`](../../Optimlib/Analysis/RowProbability.lean)
without a candidate-cover assumption. The subspace count still
requires the SDP-specific models.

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

Use [`PowerGrid.IsGrid.bounds`](../../Optimlib/Analysis/PowerSchedule.lean)
for the first and last scales, the three ordering conditions and the
two cost bounds with loss below $0.001$. Use
[`RecordPrecision.length_bounds`](../../Optimlib/Analysis/RecordLength.lean)
for $L\le100z$ and $\kappa\ge H/(8z)$.

Let $k_1$ count fixed matrices with weight above one. Use
[`DenseSDP.record_large_charge`](../../Optimlib/Cone/PositiveSemidefinite/RecordCharge.lean)
for $(e+1+k_1)L\le300em$ and $\sum_j w_j/\kappa\le8em/(3CH)$.
The fitted models require $k=O(e+1+k_1)$ distinguished variables.
For the loss in [(5)](sdp-log-precision.md#charging-large-fixed-entries-uniformly)
use [`DenseSDP.record_large_loss`](../../Optimlib/Cone/PositiveSemidefinite/RecordCoefficientCharge.lean).
It gives a bound of $112em/(3CH)$ on the same grid as the length
and parameter bounds. See [`rounded_record`](../../OptimlibTest/PowerCharges.lean)
for the statement with all three exponents and the actual input weights.

## Small dimension: use the interval before the record

If $e<z/H$, put

$$
\delta=\delta_0+10^{-4}/\beta,\quad L=\lceil4/\delta\rceil,\quad
\lambda=\lfloor\delta A/1000\rfloor,\quad R_*=R^\lambda,\quad
P=\lfloor(A-1)/\lambda\rfloor.
$$

Use [`RecordGrid.of_selected`](../../Optimlib/Analysis/RecordGrid.lean)
or `Scheduled.small` for the bounds on $\delta,\lambda$ and $L$,
including $L\le150eH$. Use `Bounds.clipped` for the widened interval.

Use a uniform grid in the new base, without a coefficient reserve:

$$
s_i=\left\lfloor\frac{(1-\delta)A\,i/L+\delta A/4}{\lambda}\right\rfloor,
\qquad g_i=0,\qquad u_i'=i/L,\qquad
\psi_i=\beta(1-(i-1)/L)+0.04\qquad(1\le i\le L).
$$

Use `Bounds.strictMono`, `first` and `last` for the ordering,
$s_1\ge249$ and $P-s_L\ge748$. For each $1\le i\le L$, use
`Bounds.stage` for both cost indices:

$$
\begin{aligned}
\lambda(s_i-42)&\ge (1-\delta)A\,i/L+\delta A/4-43\lambda
                 \ge (1-\delta)A\,i/L,\\
\lambda(P-s_i-42)&\ge (1-\delta)A(1-i/L)+3\delta A/4-43\lambda-1
                 \ge (1-\delta)A(1-(i-1)/L).
\end{aligned} \tag{5}
$$

The fields `forward_cost` and `reverse_cost` give losses below $0.001$.
Use `Bounds.last_cost` at the final forward index.
For [pivot truncation and column correction](sdp-paired-count.md#why-each-direction-removes-a-parameter),
use [`PairedPivot.small_schedule`](../../Optimlib/Analysis/PivotSchedule.lean).
The last threshold need only satisfy $s_L\le P-100$. Use
`power_schedule` for the large-dimension case. Pass either schedule
to [`DenseSDP.exists_record_pivots`](../../Optimlib/Cone/PositiveSemidefinite/RecordPivots.lean)
with the original slack bounds and an approximation to $Y$.
The result uses one pivot order for all stages, with at least one
pivot at every stage. See [`schedule_for_record` and `all_stages`](../../OptimlibTest/PairedPivot.lean)
for the approximation and the bounds on $D_i$.

For clarity, the scale change applies only to the low-cost counts, not
to translation or witness normalization. We have $P\lambda\le A-1\le T$;
use `RecordGrid.Bounds.error_le` for $R_*^{-P}$ and the regularizations with
$P$ in place of the selected precision. Every occurrence of $T$ in the
[column error estimate (4)](sdp-paired-count.md#why-each-direction-removes-a-parameter)
can also use $P$, since $P-s_i\ge100$. All dimension, random grid and
label bounds remain valid with the larger base. The residual transfer
in the row bound still uses mesh error $W^{-4m}$. Keep $tA_0$ exact.

Use [`DenseSDP.record_small_charge`](../../Optimlib/Cone/PositiveSemidefinite/RecordCharge.lean)
with the winning subspace. For $k_{\rm exc}$, the number of matrices
with positive weight in base $R_*$, this supplies

$$
k_{\rm exc}\le\frac{m}{3CH\lambda},\quad
k_{\rm exc}(\beta+1)\le\frac{30000000em}{CB},\quad
(e+1+k_{\rm exc})L\le400em.
$$

Use `RecordGrid.Bounds.step_cost` for $\beta/\lambda\le2000000eH/B$.
The [vector and matrix row models](sdp-coefficient-budgets.md#four-row-models)
and the [shared label and column fits](sdp-log-precision.md#sharing-the-fitted-variables)
require $k=O(e+1+k_{\rm exc})$ distinguished variables.
Use [`DenseSDP.record_small_loss`](../../Optimlib/Cone/PositiveSemidefinite/RecordCoefficientCharge.lean)
with $g_i=0$ and the threshold $w_j^*>P-s_i$ for the forward terms.
It bounds the total loss by $90000000em/(CB)$ without a factor of $L$.
Pass the identity for exact exponents or use
[`rounded_small`](../../OptimlibTest/PowerCharges.lean) for the rounded ones.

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
costs just estimated. The estimates for these counts remain unverified.

Use [`DenseSDP.RecordEstimates`](../../Optimlib/Cone/PositiveSemidefinite/RecordProbability.lean)
to state the remaining probability estimates on the original grid.
Supply the following two bounds for each applicable margin:

- `first`: for each vector record, use [`RecordPrecision.term`](../../Optimlib/Analysis/RecordLoss.lean)
  at $J=0$.
- `second`: for each matrix record, use the sum of the terms for $0\le J\le n^2$.

Each record is indexed by $(A,e,D^2)$. [`Scheduled.key_mem` and `keys_card`](../../Optimlib/Analysis/RecordKeys.lean)
require no enumeration of previous scales. The term uses an explicit
constant $a$ and an allowance of $0.004em$ for the remainder in the
exponent. Apply [`Estimates.expect_le`](../../Optimlib/Analysis/RecordUnion.lean)
with the high-cost bound for the finite union. For both margins, use
`DenseSDP.marginBound_of_estimates`, which applies `record_high_le` internally. See [`from_uniform_counts`](../../OptimlibTest/RecordProbability.lean)
for the order of the constants and `weaker_rates` for the implications
at larger precisions. These results require the stated estimates;
they do not prove them.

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
