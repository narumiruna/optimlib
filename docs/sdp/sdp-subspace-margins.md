# Small SDP margins with a witness in a fixed subspace

Use [`SymmetricGrid.primal_subspace_le` or `SymmetricGrid.dual_subspace_le`](../../Optimlib/Cone/PositiveSemidefinite/VectorSubspace.lean)
to bound the probability that the signed margin is small and a witness
in a prescribed subspace attains a value of at least $-B^{-56}$.
Import `Optimlib`. Use the [full grid](sdp-diagonal-shifts.md) with
`SymmetricGrid.perturb`, not `perturbIdentity`.

## Inputs and bound

- Choose $n\ge2$, $1\le s<m<n(n+1)/2$ and a grid width $W\ge2$.
  The Lean theorems also accept $W=1$.
- Fix `E : Submodule ℝ (EuclideanSpace ℝ (Fin m))` **before sampling**.
  Supply `Module.finrank ℝ E = s`. The subspace need not be rational.
- Use one $B\ge\max(16,2^n,m)$ and supply
  $\sum_i\|A_i\|_{\rm op}\le B$ for **every** draw.
  Open `Matrix.Norms.L2Operator` for the matrix norm.
- For the primal theorem supply $B^{-1}\le\|b\|_\infty$.
  For the dual theorem supply $\lambda_{\min}(A_0)\le-B^{-1}$.

Use [`sdpPrimalMarginOn` or `sdpDualMarginOn`](../../Optimlib/Cone/PositiveSemidefinite/RestrictedMargin.lean)
for $f_E$. These restrict $x$ to $E$ in the original maximum. In the
dual case the scalar $t\ge0$ is still free. Use `sdpPrimalMargin` or
`sdpDualMargin` for $f$. The estimate is

$$
\Pr\{-B^{-56}\le f_E\le f\le B^{-56}\}
\le \frac{n^{288m}}{W^{m-s}}.
$$

The Lean event tests only the two outer inequalities. Use
`sdpPrimalMarginOn_le` or `sdpDualMarginOn_le` for the middle inequality.
For the primal case use `Submodule.one_le_finrank_iff` to show $E\ne\bot$.

For the dense rational encoding of [Tang and Lim, (1)–(2)](https://arxiv.org/pdf/2612.27844#page=2),
use [`dense_primal_subspace` or `dense_dual_subspace`](../../Examples/TangLim2026.lean).
Supply $b\ne0$ or $A_0\not\succeq0$, respectively. These examples use
[`DenseSDP.full_grid_data_bounds`](../../Optimlib/Cone/PositiveSemidefinite/DenseMargin.lean)
with $B=2^{10N}$ and test all three inequalities at tolerance $2^{-560N}$.

## Sparse witnesses

Use [`primal_sparse_le` or `dual_sparse_le`](../../Optimlib/Cone/PositiveSemidefinite/SparseMargin.lean)
if the support of $x$ can depend on the draw. Use `PrimalSparseEvent` or
`DualSparseEvent` to require both $|f|\le B^{-56}$ and a normalized
witness of value at least $-B^{-56}$ with at most $s$ nonzero coordinates
of $x$. Do not count the dual scalar as a coordinate.

Keep the dimension, grid, and data assumptions above. Instead of a fixed
$E$, supply $\eta>0$, $s\le(1-\eta)m$ and $W\ge n^{578/\eta}$.
The probability bound is $W^{-\eta m/2}$. It does not cover draws
that require a dense witness.

To reuse [`expect_le_of_sparse_cover`](../../Optimlib/Analysis/SparseCover.lean),
supply a probability bound for **every** real subspace of dimension $s$.
For each draw in the target event, provide a sparse vector and show
that the subspace event holds for every such subspace containing it.

## Two witnesses at the same draw

Use [`primal_witness` or `dual_witness`](../../OptimlibTest/SDPWitness.lean)
to obtain the normalized vector and matrix witnesses from the two
outer inequalities. For the unnormalized pair use
[`exists_sdpPrimalMarginOn_witnesses` or `exists_sdpDualMarginOn_witnesses`](../../Optimlib/Cone/PositiveSemidefinite/RestrictedMargin.lean).
The maximizer is restricted to $E$; the [minimizer](../../Optimlib/Cone/PositiveSemidefinite/MarginMinimax.lean)
is unrestricted.

## Reuse the pivot and prediction APIs

- For a positive definite pencil $Z$, use [`SchurPivot.exists_selected`](../../Optimlib/Analysis/SchurSelection.lean)
  with cap `PivotRecords.rank m` and threshold $1/8$.
  `Selected.small` bounds all residual entries. Use
  [`Selected.block_bounds`](../../Optimlib/Analysis/SchurBounds.lean) and
  [`Selected.exists_rows`](../../Optimlib/Analysis/SchurRows.lean) only when
  the trailing set has fewer elements than the cap.
- Use [`PivotRecords.exists_fit`](../../Optimlib/Analysis/PivotCover.lean) with
  the normalized witnesses. Supply a zero constant matrix in the primal
  case or a zero right-hand side in the dual case.
- For an [active record](../../Optimlib/Analysis/PivotPredictions.lean),
  use `none` at the cap or `some a` for the selected trailing diagonal
  below the cap. Use [`prediction_error` and `predictionBound_lt`](../../Optimlib/Analysis/PivotError.lean)
  to check the strict half-unit error before rounding.
- Use [`PivotRecords.has_predictions`](../../Optimlib/Analysis/PivotRounding.lean)
  for the joint fit of degree at most $4n$. Use `expect_le_of_fits`
  for any event covered by such records. For other models, supply
  [`PolynomialCount.HasPredictions`](../../Optimlib/Analysis/PredictionCover.lean)
  for each record. Fix the complement of the predicted entries before
  choosing the polynomials, not the fitted parameters.
- For a single set of $p$ predicted entries, $d$ shared parameters and
  degree bound $D$, use [`expect_le_of_rational_predictions`](../../Optimlib/Analysis/RationalPrediction.lean)
  for $(4Dp+3)^d/W^{p-d}$. This is not the constant from
  [Warren, Theorem 3](https://doi.org/10.1090/S0002-9947-1968-0226281-1).

For a rational subspace selected after sampling, see the
[data-dependent bounds](../../Optimlib/Cone/PositiveSemidefinite/AdaptiveSubspace.lean). Do not use the
fixed-subspace estimate for the unrestricted event in
[Tang and Lim, Proposition 2](https://arxiv.org/pdf/2612.27844#page=3).

## Replay

```sh
lake --wfail build
lake env lean -DwarningAsError=true OptimlibTest/SDPWitness.lean
lake env lean -DwarningAsError=true OptimlibTest/SchurPivot.lean
lake env lean -DwarningAsError=true OptimlibTest/RationalPrediction.lean
lake env lean -DwarningAsError=true OptimlibTest/VectorSubspace.lean
lake env lean -DwarningAsError=true Examples/TangLim2026.lean
```
