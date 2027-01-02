# Count rational subspaces of bounded height

Use [`Optimlib.RationalSubspace.exists_height_count_bound`](../Optimlib/Analysis/HeightCount.lean)
after `import Optimlib`. Open `Optimlib.RationalSubspace` for the short names below.
Let $p$ be `Fintype.card ι`.

## Choose the count

- Use [`bounded ι s D`](../Optimlib/Analysis/HeightUnion.lean) for the set
  of rational subspaces of `ι → ℝ` of dimension $s$ and height at most $D$.
  For a rational subspace $E$, the [height](../Optimlib/Analysis/RationalSubspace.lean)
  is the covolume of $E\cap\mathbb Z^p$ in $E$.
  Use `finite_bounded` when you need a proof that the set is finite.
- For $1\le s\le p$ and real $D\ge1$,
  `exists_height_count_bound` gives
  $\#\operatorname{bounded}(ι,s,D)\le C\binom ps D^p$.
  Obtain $C>0$ once and reuse it for all dimensions and height limits.
  The theorem does not require a bound on a chosen basis.
- For $1\le D<\sqrt{2}$, use [`encard_height_eq_choose`](../Optimlib/Analysis/FiniteHeight.lean)
  for the exact count $\binom ps$. At $D=\sqrt{2}$ use the general bound.
  See [`unit_height_count`](../OptimlibTest/MatrixSubspace.lean) for conversion
  from `Set.encard` to `Set.ncard`. For the lower bound alone, apply
  [`choose_le_encard`](../Optimlib/Analysis/RationalSubspace.lean) for $D\ge1$.
  The [lower bound test](../OptimlibTest/RationalSubspace.lean) uses $D=1$.

Use [`uniform_height_count` and `lines_and_hyperplanes`](../OptimlibTest/HeightCount.lean)
for examples with `ι = Fin p`. To combine the count with a probability
estimate for each fixed subspace, use
[`expect_bounded_le_of_count`](../Optimlib/Analysis/HeightUnion.lean) with
$H=CD^p$. It requires $2\le n$, $p\le n^2$, $s\le m$ and a bound of the
form $n^{km}/W^{m-s}$ on each event.
See the [SDP application](../OptimlibTest/AdaptiveSubspace.lean)
for the additional event and grid assumptions.

## Related APIs

| Task | Lean entry point |
|---|---|
| Compute height from a basis of the integer lattice | [`height_eq`, `gramDet_eq`](../Optimlib/Analysis/RationalSubspace.lean) |
| Select coordinates for a graph without changing height | [`exists_graph_charts`](../Optimlib/Analysis/GraphCharts.lean) |
| Compute a graph's height or update a determinant | [`height_graph`, `det_add_vecMulVec`](../Optimlib/Analysis/RationalSubspace.lean) |
| Enumerate row cosets for graphs whose integrality domain contains a specified subgroup of finite index | [`exists_graphDomain_row_cosets`](../Optimlib/Analysis/GraphCosets.lean) |
| Count rational graphs of bounded height in a finite set of matrices | [`exists_graph_count_bound`](../Optimlib/Analysis/GraphCount.lean) |
| Count subgroups of $\mathbb Z^s$ of index $q>0$ | [`finite_index_eq`, `ncard_index_eq`](../Optimlib/Analysis/LatticeCount.lean). The diagonal factors are indexed from zero. |
| Choose a basis with every entry bounded by the positive index | [`exists_index_basis`](../Optimlib/Analysis/IndexBasis.lean) |
| Bound the number of projected minor keys at rank $e$ and height at most $D$ | [`exists_minor_catalogue`](../Optimlib/Analysis/MinorCatalogue.lean) |
| Bound a weighted sum over distinct subgroups of positive index at most $D$ | [`index_sum_le_product`, `exists_index_sum_bound`](../Optimlib/Analysis/LatticeIndexSum.lean) |
| Bound determinant weights for matrices with a fixed shift per row | [`exists_gram_bound`, `exists_gram_tsum_bound`](../Optimlib/Analysis/GramSum.lean) |

For a shifted row, supply a real matrix $S$ with `(S - 1).PosSemidef`,
a real shift vector $v$, and a natural number $\ell$ at least the number of
coordinates. Use [`exists_shifted_row_bound`](../Optimlib/Analysis/ShiftedRow.lean)
for a finite sum. Use `exists_shifted_row_tsum_bound` for summability
and the bound on the full sum over integer vectors.
[`shifted_identity`](../OptimlibTest/HeightCount.lean) covers $S=I$ and $\ell=s$.

## Replay

```sh
lake --wfail build
lake env lean -DwarningAsError=true OptimlibTest/HeightCount.lean
lake env lean -DwarningAsError=true OptimlibTest/MatrixSubspace.lean
lake env lean -DwarningAsError=true OptimlibTest/RationalSubspace.lean
```
