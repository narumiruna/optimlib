# Diagonal shifts and adaptive precision for SDP feasibility

Let $A_i=\bar A_i+U_i$ be real symmetric matrices of order $n\ge1$, with
$1\le i\le m$ and $m\ge1$. Write $A(X)_i=\operatorname{tr}(A_iX)$ and
$A^*x=\sum_i x_i A_i$. Fix $b\in\mathbb R^m$ and a symmetric matrix $A_0$.
Use the margins of [Tang and Lim, §2.1 and Appendix F.1](https://arxiv.org/abs/2612.27844):

$$
\begin{aligned}
f_P(A)&=\max_{\|x\|_\infty=1}\min\{\lambda_{\min}(A^*x),-b^\top x\},\\
f_D(A)&=\max_{t\ge0,\ \|(t,x)\|_\infty=1}\lambda_{\min}(tA_0+A^*x).
\end{aligned}
$$

For the primal problem $A(X)=b$, $X\succeq0$, take $f=-f_P$.
For the dual problem $A_0+A^*x\succeq0$, take $f=f_D$.
In both cases $f>0$ certifies feasibility and $f<0$ certifies infeasibility.
At zero either answer is possible. If $b=0$ in the primal problem or
$A_0\succeq0$ in the dual problem, return the zero solution before testing the margin.

## A bound from one diagonal

Fix an integer $W\ge1$. Consider two uniform laws:

- **Full grid:** all upper triangular entries of all $U_i$ are independent
  uniform integers in $\{0,\ldots,W-1\}$. Put $h=n$.
- **Identity shifts:** $U_i=u_i I$, where the $m$ scalars $u_i$ are
  independent uniform integers in the same range. Put $h=1$.

**Theorem 1.** Under either law,

$$
\Pr\{|f|\le\epsilon\}\le \frac{2mh}{W}
$$

for every $\epsilon\ge0$ satisfying the corresponding condition below at every draw:

- Primal: $\epsilon<1/6$ and $3\epsilon L(A)<\|b\|_2^2$, where
  $L(A)=1+\|b\|_\infty+2|\lambda_{\min}(A^*(-b))|$.
- Dual: $\epsilon<1/2$ and there exists $Y\succeq0$ such that
  $\langle A_0,Y\rangle+\epsilon\operatorname{tr}Y+2\epsilon\|A(Y)\|_1<0$.

In particular the bound at $\epsilon=0$ requires only $b\ne0$ or
$A_0\not\succeq0$, respectively. There is no lower bound on $m$ other than $m\ge1$.

Use [`SymmetricGrid.primal_margin_small` or `dual_margin_small`](../../Optimlib/Cone/PositiveSemidefinite/Grid.lean)
with `respectsShifts_perturb` for the full grid or
`respectsShifts_perturbIdentity` for identity shifts. For zero tolerance,
use `primal_margin_zero` or `dual_margin_zero`. See the
[examples for both laws](../../OptimlibTest/SDPGrid.lean).

**Corollary 2 (linear precision).** Assume $b\ne0$ for the primal problem
or $A_0\not\succeq0$ for the dual problem, respectively. Let the fixed data
be rational with total dense binary length $F$ and let $W=2^\ell$.
Write $N=F+R$, where $R=mn(n+1)\ell/2$ on the full grid and $R=m\ell$
for identity shifts. In either model there is an absolute $C_1$ such that
Theorem 1 applies to $\epsilon=2^{-q}$ for $q=\lceil C_1 N\rceil$.

Use [`DenseSDP`](../../Optimlib/Cone/PositiveSemidefinite/DenseInput.lean) with
the rational entries of $A_0,b,\bar A$ and symmetry proofs for the matrices.
Choose `GridNoise.full` or `GridNoise.identity`. Set $F$ to `P.denseBits`
and $N$ to `P.inputBits g ℓ`. [`encode_length` and `encode_prefix_heq`](../../Optimlib/Cone/PositiveSemidefinite/DenseEncoding.lean)
check the size and unique decoding, including both dimensions.

[`DenseSDP.primal_margin_small` and `DenseSDP.dual_margin_small`](../../Optimlib/Cone/PositiveSemidefinite/DenseMargin.lean)
use $q=16N$. Supply `P.b ≠ 0` or `¬ P.cost.toMatrix.PosSemidef`,
respectively. The [negative eigenvalue bound](../../Optimlib/Cone/PositiveSemidefinite/RationalGap.lean)
also applies to singular matrices. See [the public API tests](../../OptimlibTest/DenseSDP.lean).

## A decision procedure that does not know the noise level

Let $B=(2n)^m$. For $p=1,2,4,\ldots$ with $p<B$, obtain a rational estimate
$z_p$ of $f$ with $|z_p-f|\le 2^{-p}/2$. If $|z_p|>2^{-p}/2$, return the
sign of $z_p$. Otherwise double $p$. If the next precision reaches or exceeds
$B$, use the exact decision procedure. Only the realized input is needed.

**Lemma 3.** Suppose a probe at $p$ costs at most $a p^k$ and the exact
procedure costs at most $aB^k$, where $k\ge1$ is an integer. Charge the
loop operations to the probes and the final call. For every integer $q\ge1$ set

$$
S(q)=2a(2q)^k,\qquad D=B^k.
$$

The answer is correct on every draw. The total cost $\tau$ satisfies

$$
\tau\le S(q)D,\qquad \tau>S(q)\ \Longrightarrow\ |f|\le2^{-q}.
$$

Use [`AdaptiveSign.run_correct` and `run_cost_bounds`](../../Optimlib/Algorithm/AdaptiveSign.lean).
Supply the accuracy and cost bounds for the probes and a correct fallback.
[`adaptive_primal` and `adaptive_dual`](../../Examples/TangLim2026.lean) specify the
fallback for each problem. A zero margin does not determine feasibility.

The bit bounds used here come from [Tang and Lim, Lemma 3 and Appendices A.1 and F.1](https://arxiv.org/pdf/2612.27844).
Their bounded face optimization takes time polynomial in the realized
length and $p$ for accuracy $2^{-p}/2$. Exact decision costs
$(2n)^{O(m)}$ times a polynomial in the realized length. Use [`realized_denseBits_full_le` and `realized_denseBits_identity_le`](../../Optimlib/Cone/PositiveSemidefinite/DenseEncoding.lean)
for the realized length. The bounds are $4N$ and $3F+2mn\ell$,
respectively. `realized_denseBits_le_sq` gives $5N^2$ for either law.
The Lean cost model takes probe and fallback costs as inputs.
We may therefore take $a$ polynomial in
$N$ and $k$ absolute. The procedure does not use $a,k,N,\ell$ or $q$.
In particular, a short realized encoding does not require a separate
probability estimate.

**Theorem 4 (uniform cost).** Under the assumptions of Corollary 2 and
Lemma 3, set $S=S(q)$ and $\rho=2mh/W$. For every integer $r\ge1$,

$$
\Pr\{\tau>S\}\le\rho,\qquad
\mathbb E[\tau^r]\le(1+\rho D^r)S^r.
$$

In particular $W\ge2mh(2n)^{kmr}$ implies $\mathbb E[\tau^r]\le2S^r$.

Use [`adaptive_primal_tail` and `adaptive_dual_tail`](../../Examples/TangLim2026.lean)
with the numerical conditions in Theorem 1. Use `UniformCost.moment_le_two`
for the last bound.

For rational inputs use `dense_primal_cost` or `dense_dual_cost` at $q=16N$.
With identity shifts, $n\ge2$, $1\le m<n(n+1)/2$ and $r=1$, use
[`GridWidth.identityBits`](../../Optimlib/Analysis/GridWidth.lean) for
$\ell=\lceil(2k+4)m\log_2 n\rceil$. `UniformCost.identity` gives
a tail of at most $n^{-m}$ and an expected cost of at most $2S(q)$.
Use `identity_bits_le` and `full_bits_le` to compare random bit counts
under the two different sampling laws.

## Higher moments on the original grid

**Theorem 5.** Keep the full grid, rational data, $n\ge2$ and
$1\le m<n(n+1)/2$. Write $\mathbb E_0$ for uniform expectation.
Keep $N=F+mn(n+1)\ell/2$ even when the law changes. The cost $\tau$
counts the decision on the realized input, not the cost of sampling it.
There exist absolute $C,\gamma>0$ and a single polynomial $P$ such that for
any integer $r\ge1$ and $\ell\ge C r\log_2 n$, the following holds.
Set $H=2^{\gamma\ell m}$. Allow any joint law with density $w$ relative
to uniform satisfying

$$
w\ge0,\qquad \mathbb E_0 w=1,\qquad \mathbb E_0 w^2\le H^4.
$$

Then the same procedure gives correct decisions on every draw and

$$
\Pr_w\{\tau>P(N)\}\le H^{-2},\qquad
\mathbb E_w[\tau^r]\le(1+H^{-1})P(N)^r.
$$

Use [`HigherMoments.uniform`](../../Examples/TangLim2026.lean) for the
implication from the following two inputs. The theorem chooses $C,\gamma$
and one polynomial before the dimensions, moment order, margin and law.

1. `PaperEstimate` states the full-grid bounds of
   [Tang and Lim, Proposition 2](https://arxiv.org/pdf/2612.27844#page=3)
   and [Appendix F.2, (137)](https://arxiv.org/pdf/2612.27844#page=28)
   at $q=100n^{160}(N+2)^{100}$. Supply this bound for both margins.
   `paperEstimate_of_log` accepts the stronger `SufficientPrecision Real.log`
   instead, if available.
2. `Costs` takes the accuracy, correctness of the fallback and bit-cost
   bounds in terms of the **realized** input. Include the cost of checking
   $b=0$ or $A_0\succeq0$. Use `run_checked` to account for this cost once
   and `Costs.correct` for correctness on each draw. Set `dual` to `false`
   for primal feasibility and `true` for dual feasibility.

The unrestricted small-value estimate and the machine implementations
with those bit costs are **not** verified in Optimlib. The Lean result
is conditional on these inputs.

For a supplied small-value estimate, use
[`dense_grid_moment`](../../Examples/TangLim2026.lean). It handles $m<m_0$
without the estimate. `polynomialBudget_eq` gives a single polynomial
for fixed cost exponents and $m_0$, independent of $r$ and $w$.
`GridWidth.pow_le_of_logb_le` supplies the width inequality for
$\ell\ge (2k/\gamma)r\log_2 n$.

Use `adaptive_grid_conditioned` for an event of probability at least
$H^{-4}$ or `adaptive_grid_fixed_bits` for at most
$\lfloor4\gamma\ell m\rfloor$ prescribed bits. Both take the uniform
small-value estimate as an input. Index bits by matrix, unordered entry
and bit position with [`SymmetricGrid.bitEquiv`](../../Optimlib/Analysis/DiagonalShift.lean).
For other finite sample spaces use [`conditional_tail_moment_le` and
`fixedBits_tail_moment_le`](../../Optimlib/Analysis/ConditionalTail.lean).

## When one matrix has only diagonal noise

**Counterexample 6.** Take $k\ge1$, $n=2k$, $m=k^2+1<n(n+1)/2$ and
$A_0=-I$. Give one constraint matrix independent uniform diagonal entries
and zero off-diagonal entries. Keep the full grid for all other matrices,
independently of the first. For every integer $W\ge1$ there are integer
base matrices such that

$$
\Pr\{f_D=0\}\ge W^{-2k}.
$$

The same lower bound holds for every fixed draw of the other matrices.

Run [the partial-grid test](../../OptimlibTest/SDPPartialGrid.lean).
`rows` defines the matrices. Use `conditional_zero_probability` for fixed
draws, `zero_probability` for the average and `exceeds_exponential_bound`
for the strict comparison with $W^{-cm}$ when $k>2/c$ and $W>1$.
For the original full grid in [Tang and Lim, (137)](https://arxiv.org/pdf/2612.27844#page=28),
use `full_zero_probability` for the probability of the all-zero first matrix.

```sh
lake env lean -DwarningAsError=true OptimlibTest/SDPPartialGrid.lean
lake env lean -DwarningAsError=true Examples/TangLim2026.lean
```

## Prior work and scope

**Diagonal counting (Theorem 1).** Use
[`expect_le_of_diagonalShift`](../../Optimlib/Analysis/DiagonalShift.lean)
for the discrete shift test. For related assumptions see
[Engel, Mitsis, Pelekis and Reiher, p. 2](https://arxiv.org/pdf/1812.06496#page=2)
and [Stollmann's lemma](https://doi.org/10.1007/s000130050508)
as stated in [Chulaevsky, Theorem 2](https://arxiv.org/pdf/0705.2873#page=5).

**Precision and probability (Corollary 2).** On the full grid, the bound
here is $2mn/W$ at $q=O(N)$ bits. [Tang and Lim, Proposition 2](https://arxiv.org/pdf/2612.27844#page=3)
and [Appendix F.2](https://arxiv.org/pdf/2612.27844#page=28) give $W^{-cm}$
at $q=100n^{160}(N+2)^{100}$ under their dimension and grid hypotheses.
Their [§4](https://arxiv.org/pdf/2612.27844#page=5) already counts integer
translations, and [Lemma 14](https://arxiv.org/pdf/2612.27844#page=23)
allows shared parameters chosen after seeing the independent rows.
By contrast, [Rudelson and Vershynin, Corollary 1.4](https://arxiv.org/pdf/1402.4492#page=3)
bounds concentration for a fixed orthogonal projection. It does not justify
choosing the projection from the same random coordinates. Neither the
one-diagonal count nor Theorem 5 establishes $W^{-cm}$ at linear precision.
A [fixed-subspace argument](sdp-subspace-margins.md) gives such an
estimate for draws with an additional restriction on the margin witness.
A [paired count of labels and equations](sdp-paired-count.md) with
[shared parameters](sdp-log-precision.md) and a [record-based choice
of scale](sdp-record-precision.md) gives $W^{-cm}$ for all witnesses
at $O(N\log m)$ bits.

**Adaptive tests and moments (Lemma 3 and Theorem 5).**
[Beier and Vöcking, §4](https://cs.princeton.edu/courses/archive/spring04/cos598B/bib/BeierV.pdf#page=9)
raise precision until they can certify a discrete optimum.
[Bouzidi et al., proof of Proposition 19](https://arxiv.org/pdf/1303.5042#page=19)
double interval precision in root isolation. Here the probes test the SDP
margin, with Tang and Lim's exact test as a fallback.
[Bläser and Manthey, §2.3](https://arxiv.org/pdf/1202.1936#page=5) study
polynomial bounds on all fixed moments of running time. Theorem 5 instead
requires a grid width that depends on the moment order $r$. Its change of
measure is the order-two case of [Atar and Merhav, (9)](https://arxiv.org/pdf/1412.6769#page=4).
