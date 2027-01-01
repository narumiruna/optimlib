# Convex analysis: assumptions and examples

When do subgradients exist? For a proper convex function, a point in the
**relative interior** of its domain suffices. To bound every nearby
subgradient, use the **ordinary interior**. To run the subgradient method,
a global Lipschitz constant supplies a uniform bound. The examples below
show why these three statements have different hypotheses.

For algorithms and applications, start with a question:

- [Can I stop with this primal–dual pair?](#fenchel-stopping-certificates)
- [How accurate must a proximal step be?](#inexact-steps-and-exact-subgradients)
- [How many steps does smoothing require?](#smoothing-a-maximum)
- [When does a Bregman projection or mirror step exist?](#legendre-functions-and-bregman-projections)
- [What does a multiplier say about the value?](#marginal-values-and-sensitivity)
- [What converges when minimizers are not unique?](#error-bounds-and-linear-convergence)
- [Which variables can I safely remove?](#dual-recovery-and-safe-screening)
- [When should I restart acceleration?](#proximal-gradient-and-restart)
- [Which limits survive a change of objective?](#attouch-convergence)
- [When do the support, active face or rank stop changing?](#finite-identification)

## How to use this guide

Use `import Optimlib` and `open Optimlib`. Names are relative to that namespace
unless marked **Mathlib**. **Existing** denotes a previously public Optimlib
result. **New** denotes a new public result or a bridge from an existing one.
Each source link leads to the implementation or the module that exports it.
For background, see Rockafellar, *Convex Analysis* (1970), §§6–16, 19 and 23–25.
The tables describe the Lean statements, not a theorem-by-theorem transcription.

After the [initial build](../README.md#build), run `lake env lean` from the
repository root with any linked test or example path. For example:

```sh
lake env lean OptimlibTest/Subgradient.lean
lake env lean Examples/Rockafellar1970.lean
```

The first file constructs a trajectory from a Lipschitz bound. The second
computes the same subdifferential by conjugacy and by taking a maximum.
Use `lake test` for all public tests. It does not run the separate examples.

## Conventions

- H and K are finite-dimensional real inner product spaces unless stated
  otherwise. Linear maps are continuous. `A*` denotes the adjoint.
  Use `WithLp 2 (H × K)` or `PiLp 2` for the product inner product.
- [`effectiveDomain`](../Optimlib/Convex/Conjugate.lean) excludes ⊤.
  `IsProperFunction` also excludes ⊥ and requires a nonempty domain.
  Convexity of an extended-valued function means convexity of
  `realEpigraph f`. Closed means lower semicontinuous. Only use
  `EReal.toReal` as a function value after establishing finiteness.
- Write dom for the effective domain, ri for `intrinsicInterior ℝ`, int for
  `interior`, ∂f for `convexSubdiff f`, `f*` for `fenchelConjugate f`,
  δ_C for `convexIndicator C`, and σ_C for `supportFunction C`.
  A normal v at x satisfies ⟪v,y − x⟫ ≤ 0 on a convex set.

## Convex hulls, separation and relative interior

| Source | Conditions and guarantee | Replay and limit |
| --- | --- | --- |
| [Hulls and extreme points](../Optimlib/Convex/SupportingHyperplane.lean) · Mathlib | `eq_pos_convex_span_of_mem_convexHull` writes each hull point as a positive convex combination of at most dim H + 1 affinely independent generators. For f convex on the hull, `ConvexOn.map_sum_le` gives Jensen’s inequality. Exposed points are extreme (`exposedPoints_subset_extremePoints`). A compact convex set is the closed convex hull of its extreme points (`closure_convexHull_extremePoints`). | [SupportingHyperplane](../OptimlibTest/SupportingHyperplane.lean): a finite Jensen witness and the exposed endpoint 1 of [0,1]. [PolyhedralSlice](../OptimlibTest/PolyhedralSlice.lean): an unbounded strip has no extreme points. |
| [Radon and Helly](../Optimlib/Convex/SupportingHyperplane.lean) · Mathlib | `Convex.radon_partition` splits an affinely dependent family into two parts whose convex hulls meet. By `Convex.helly_theorem'`, a finite family of convex sets with empty intersection has an infeasible subfamily of size at most dim H + 1. | [SupportingHyperplane](../OptimlibTest/SupportingHyperplane.lean): the two singletons {0} and {1} in ℝ are separately feasible but disjoint. |
| [Supporting hyperplanes](../Optimlib/Convex/SupportingHyperplane.lean) · New; [normals](../Optimlib/Variational/ConvexNormal.lean) · Existing | At a boundary point x of a closed convex C, `exists_unit_regularNormalConeAt_of_mem_frontier` gives a unit v with ⟪v,y − x⟫ ≤ 0 for y ∈ C by `mem_regularNormalConeAt_iff_of_convex`. Outside nonempty closed convex C, `exists_strict_separator_of_notMem` gives strict separation even in a Hilbert space. | [SupportingHyperplane](../OptimlibTest/SupportingHyperplane.lean): equality at a segment endpoint, support on a proper subspace, strict separation at −1 from [0,∞), no unit normal at 1 on that ray. |
| [Relative interior](../Optimlib/Convex/RelativeInterior.lean) · Existing | For convex C and linear L, `intrinsicInterior_image_linear` gives ri(L(C)) = L(ri C). `intrinsicInterior_inter` gives ri(C ∩ D) = ri C ∩ ri D for convex C,D whose relative interiors meet. | [SubdiffRelative](../OptimlibTest/SubdiffRelative.lean): transverse axes satisfy the rule; intervals touching only at 0 have disjoint relative interiors but ri of the intersection is {0}. |

## Domains and convexity rules

| Source | Conditions and guarantee | Replay and limit |
| --- | --- | --- |
| [Epigraphs](../Optimlib/Convex/Epigraph.lean) · New | For proper f, `convex_realEpigraph_iff_on_domain` says the epigraph is convex iff dom f and the finite restriction of f are convex. The convex restriction is locally Lipschitz and continuous on ri(dom f). At x ∈ dom f, `mem_convexSubdiff_iff_on_domain` tests support only on dom f, even without convexity. | [SubdiffInterior](../OptimlibTest/SubdiffInterior.lean): subspace indicators are continuous on their domains. [SubdiffRelative](../OptimlibTest/SubdiffRelative.lean): the extended indicator of an axis is discontinuous at every point of the axis. |
| [Weighted sums and composition](../Optimlib/Convex/ConvexOperations.lean) · New | `convex_realEpigraph_weightedSum` preserves convexity for finite sums with nonnegative weights if positive-weight terms are convex and never ⊥. `effectiveDomain_weightedSum` intersects just those domains. Affine precomposition preserves convexity. For convex f avoiding ⊥, `convex_realEpigraph_comp_monotone` allows a nondecreasing outer map convex on ℝ that fixes ⊤. | [ConvexOperations](../OptimlibTest/ConvexOperations.lean): doubling a ray indicator preserves its domain; zero weight removes the constraint. Allowing ⊥ breaks the intersection rule. Negating the norm breaks convexity. |
| [Suprema](../Optimlib/Convex/PointwiseSup.lean) and [perspectives](../Optimlib/Convex/Perspective.lean) · Existing, New | `convex_realEpigraph_iSup` preserves convexity for arbitrary extended-valued families of convex functions. The new `convexOn_ciSup_of_bddAbove` handles a nonempty real-valued family on H bounded above at each point. For real f convex on C, `convexOn_perspective` gives convexity of t f(x/t) on t > 0, x/t ∈ C. | [ConvexCalculus](../OptimlibTest/ConvexCalculus.lean): the empty family has supremum ⊥ and all real constants have supremum ⊤; the infimum of opposite lines is nonconvex. [Perspective](../OptimlibTest/Perspective.lean): even (0,0) is excluded. |
| [Partial minimization](../Optimlib/Convex/PartialMinimization.lean) and [infimal convolution](../Optimlib/Convex/InfimalConvolution.lean) · Existing | For real F jointly convex on C, `convex_realEpigraph_partialValue` gives a convex value function with domain the projection of C. `convex_realEpigraph_infimalConvolution` gives convexity for two proper convex terms. Neither result requires attainment. | [PartialMinimization](../OptimlibTest/PartialMinimization.lean): minimizing x² + exp y over y gives x² without a minimizer. [InfimalConvolution](../OptimlibTest/InfimalConvolution.lean): exp convolved with zero has no minimizing split. |

## Recession, polyhedra and minima

| Source | Conditions and guarantee | Replay and limit |
| --- | --- | --- |
| [Recession cones](../Optimlib/Convex/Recession.lean), [linear images](../Optimlib/Convex/ClosedLinearImage.lean) and [polyhedral images](../Optimlib/Convex/PolyhedralImage.lean) · Existing | A nonempty closed convex C is bounded iff its recession cone is {0} (`isBounded_iff_recessionCone_eq_singleton`). If recession directions in ker L are reversible, L(C) is closed and its recession cone is L applied to that of C (`recessionCone_linear_image`). `IsPolyhedralSet.image` preserves polyhedrality without this condition. | [Recession](../OptimlibTest/Recession.lean): the empty set has every recession direction. An exponential epigraph projects to (0,∞). [Polyhedron](../OptimlibTest/Polyhedron.lean): a half-strip has a closed projection despite a one-sided kernel direction. |
| [Minkowski–Weyl](../Optimlib/Convex/MinkowskiWeyl.lean) and [lineality](../Optimlib/Convex/PolyhedralSlice.lean) · Existing | By `minkowskiWeyl`, a set is polyhedral iff it is the convex hull of finitely many points plus a finitely generated cone. By `mem_linealitySpace`, d lies in the lineality space iff both ±d are recession directions. A nonempty polyhedron is the sum of its recession cone and the convex hull of the vertices of its slice orthogonal to lineality. | [MinkowskiWeyl](../OptimlibTest/MinkowskiWeyl.lean): two points and one ray generate a half-strip. [PolyhedralSlice](../OptimlibTest/PolyhedralSlice.lean): a strip has no vertices, but its slice has two. |
| [Polyhedral functions](../Optimlib/Convex/PolyhedralFunction.lean) and [graphs](../Optimlib/Convex/PolyhedralGraph.lean) · Existing | For proper f, `isPolyhedralFunction_iff_affine_max` characterizes a polyhedral epigraph by a finite nonempty affine maximum on a polyhedral domain and ⊤ elsewhere. The conjugate is polyhedral; `IsPolyhedralFunction.convexSubdiff_graph` gives a finite union of polyhedra for the graph of ∂f. | [PolyhedralFunction](../OptimlibTest/PolyhedralFunction.lean): the graph for ∣x∣ has three pieces and is not convex. |
| [Minimizers](../Optimlib/Convex/Minimizers.lean) and [recession functions](../Optimlib/Convex/RecessionFunction.lean) · Existing | For real f convex on a convex set, `localMinimizers_eq_minimizers` makes local minima global; `minimizers_subsingleton` gives at most one under strict convexity. For proper closed convex f, `recessionFunction_eq_supportFunction` identifies the recession function with support of `dom f*`. Positivity off zero implies bounded sublevels and attainment. | [ConvexMinimizers](../OptimlibTest/ConvexMinimizers.lean): x² on (0,1) has infimum 0 but no minimizer. [RecessionFunction](../OptimlibTest/RecessionFunction.lean): the zero function has a bounded empty sublevel but no growth. |

## Matrix functions, entropy and Bregman divergence

| Source | Conditions and guarantee | Replay and limit |
| --- | --- | --- |
| [Log determinant](../Optimlib/Convex/LogDet.lean) and [matrix fractional function](../Optimlib/Cone/PositiveSemidefinite/MatrixFractional.lean) · Existing | For symmetric X ≻ 0, `convexOn_negLogDet` gives convexity of −log det X and `convexOn_matrixFractional` gives joint convexity of xᵀX⁻¹x in (x,X). `matrixFractional_le_iff` tests the latter epigraph by block positive semidefiniteness. | [LogDet](../OptimlibTest/LogDet.lean): −I₂ has determinant 1 but barrier value ⊤. [MatrixFractional](../OptimlibTest/MatrixFractional.lean): at X = 0 and x = 1 the formula returns 0 but the block test fails at 0. |
| [Entropy](../Optimlib/Convex/Entropy.lean) · Existing | `simplexNegEntropy` is closed and convex, with 0 log 0 = 0 on the finite probability simplex and value ⊤ outside. For distributions p,q with every qᵢ > 0, `relativeEntropy_nonneg` and `relativeEntropy_eq_zero_iff` give nonnegativity and equality exactly at p = q. | [Entropy](../OptimlibTest/Entropy.lean): a point mass has zero negative entropy and positive relative entropy against the uniform distribution on two points. |
| [Bregman divergence](../Optimlib/Convex/Bregman.lean) · Existing | `bregman_three_point` gives D(u,x) − D(p,x) − D(u,p) = ⟪g(p) − g(x),u − p⟫ for arbitrary h,g. `IsBregmanOn` assumes D(u,x) ≥ σ‖u − x‖²/2 for σ > 0, x ∈ U ⊆ C and u ∈ C. Under this bound, `IsBregmanStep.minimizers_eq` makes a certified step the unique prox minimizer. | [MirrorProx](../OptimlibTest/MirrorProx.lean): a flat potential admits a step with nonunique minimizers. Checking the step inequality only at centers is insufficient. |

## Subgradients: existence and bounds

| Source | Conditions and guarantee | Replay and limit |
| --- | --- | --- |
| [Subdifferential](../Optimlib/Convex/SubdiffBasic.lean) · New | For any f, `isClosed_convexSubdiff` and `convex_convexSubdiff` give closed convex values. At a finite point, `convexSubdiff_eq_iInter` expresses ∂f(x) by support inequalities. At either infinite value it is empty. | [SubdiffInterior](../OptimlibTest/SubdiffInterior.lean): the zero function has only the zero subgradient; δ_∅ has none. |
| [Existence](../Optimlib/Convex/SubdiffBasic.lean) · New | For proper convex f and x ∈ ri(dom f), `convexSubdiff_nonempty_of_mem_intrinsicInterior` supplies a subgradient. Neither closedness nor a full-dimensional domain is necessary. | [SubdiffInterior](../OptimlibTest/SubdiffInterior.lean): open intervals and subspaces. [SubdiffRelative](../OptimlibTest/SubdiffRelative.lean): −√x has no subgradient at zero. |
| [Local bounds](../Optimlib/Convex/SubdiffInterior.lean) · New | For proper convex f and x ∈ int(dom f), `eventually_norm_le_convexSubdiff` bounds all subgradients on one neighborhood. The value at x is compact. `mem_convexSubdiff_of_tendsto` passes to limits of graph points with base points tending to x. | [SubdiffInterior](../OptimlibTest/SubdiffInterior.lean): for the indicator of {0} in ℝ, 0 is in the relative interior but the subdifferential there is ℝ. |
| [Global bounds](../Optimlib/Convex/SubdiffInterior.lean) · New | For convex f : H → ℝ and G ≥ 0, `lipschitzWith_iff_norm_le_convexSubdiff` equates G-Lipschitz continuity with the bound ‖u‖ ≤ G for every u ∈ ∂f(x) at every x. | [SubdiffInterior](../OptimlibTest/SubdiffInterior.lean): constants allow G = 0; ∣x∣ needs G ≥ 1; x² has no global bound. |
| [Subgradient method](../Optimlib/Algorithm/Subgradient.lean) · New; `subgradient_average_rate` · Existing | With these global bounds, ‖a − p‖ ≤ R and N > 0, `exists_subgradient_average_rate_of_lipschitzWith` constructs iterates from a with step R/(G√N). For the average z of the first N points, f(z) − f(p) ≤ RG/√N. The reference p need not minimize f. | [Subgradient](../OptimlibTest/Subgradient.lean): positive and zero bounds, including G = 0 or R = 0 where the step is zero. The bound is not for the last iterate. |

## Directional derivatives and differentiability

| Source | Conditions and guarantee | Replay and limit |
| --- | --- | --- |
| [Right-hand limit](../Optimlib/Convex/DirectionalDerivative.lean) · New | For proper convex f, x ∈ dom f, the positive-step quotients are nondecreasing in the step. `tendsto_convexDirectionalDeriv` gives convergence to their infimum in `EReal` as t ↓ 0. | [DirectionalDerivative](../OptimlibTest/DirectionalDerivative.lean): at zero, −√x gives ⊥ to the right, ⊤ to the left and 0 in the zero direction. For −x² the infimum need not be the limit. |
| [Directional support](../Optimlib/Convex/DirectionalDerivative.lean) · New | For proper f and x ∈ dom f, `mem_convexSubdiff_iff_le_convexDirectionalDeriv` gives u ∈ ∂f(x) iff ⟪u,d⟫ ≤ f′(x;d) for all d. Taking u = 0 tests global minimality. Without convexity use the infimum definition, not a limit. | [DirectionalDerivative](../OptimlibTest/DirectionalDerivative.lean): for a closed half-line indicator, the outward direction at its endpoint costs ⊤. |
| [Max formula](../Optimlib/Convex/DirectionalMax.lean) · New; [right derivative](../Optimlib/Analysis/Semismooth.lean) · Existing | For proper convex f with x ∈ int(dom f), `convexDirectionalDeriv_eq_supportFunction` gives f′(x;d) = σ_{∂f(x)}(d), finite and attained. This is continuous and sublinear in d. `hasRightDerivative_convexDirectionalDeriv` gives the real `HasRightDerivative` of the finite restriction. | [DirectionalDerivative](../OptimlibTest/DirectionalDerivative.lean): ∣x∣ gives ∣d∣ at zero, not a linear map. Opposite directions need opposite maximizers. At the boundary, −√x can have empty ∂f. |
| [Singleton test](../Optimlib/Convex/Differentiability.lean) · New | Under the same interior hypotheses, `hasGradientAt_iff_convexSubdiff_eq_singleton` equates ∂f(x) = {u} with Fréchet differentiability of the finite restriction at x with gradient u. | [Differentiability](../OptimlibTest/Differentiability.lean): x² works in both directions; ∣x∣ fails at 0. |
| [Gradient continuity and Rademacher](../Optimlib/Convex/Differentiability.lean) · New, Mathlib | For real f convex on an open convex set, `ae_differentiableAt_of_convexOn` gives differentiability almost everywhere there for Lebesgue measure or any additive Haar measure. If f is differentiable throughout, `continuousOn_gradient_of_convexOn` gives a continuous gradient. | [Differentiability](../OptimlibTest/Differentiability.lean): −log on (0,1) needs no uniform Lipschitz bound. Absolute value is differentiable almost everywhere but its gradient jumps. |

## Subdifferential calculus and optimality

| Source | Conditions and guarantee | Replay and limit |
| --- | --- | --- |
| [Rescaling and shifts](../Optimlib/Convex/SubdiffAffine.lean) · New | `convexSubdiff_const_mul` scales ∂f by a positive factor. `convexSubdiff_translate` evaluates it at x + b for f(· + b). Adding ⟪a,·⟫ + b adds a to the subgradients. | [SubdiffAffine](../OptimlibTest/SubdiffAffine.lean): a shifted scaled square plus an affine term has slope 8. Zero scaling can change the domain. |
| [Affine composition](../Optimlib/Convex/SubdiffAffine.lean) · New | Always `A*∂g(Ax + b)` ⊆ ∂(g(A· + b))(x). For proper convex g, Ax + b ∈ dom g and some Aa + b ∈ ri(dom g), `convexSubdiff_comp_affine_of_ri` gives equality. | [SubdiffAffine](../OptimlibTest/SubdiffAffine.lean): reflection reverses the slope. A zero map at a domain boundary can give strict inclusion. |
| [Sums](../Optimlib/Convex/SubdiffRelative.lean) · Existing | For proper convex f,g at x ∈ dom f with Ax ∈ dom g, `convexSubdiff_add_comp_of_ri` gives ∂(f + g ∘ A)(x) = ∂f(x) + `A*∂g(Ax)` if some a ∈ ri(dom f) maps into ri(dom g). | [SubdiffRelative](../OptimlibTest/SubdiffRelative.lean), [SubdiffSum](../OptimlibTest/SubdiffSum.lean): relative interior can suffice without ambient continuity; without qualification equality may fail. |
| [Finite maximum](../Optimlib/Convex/SubdiffMax.lean) · New | For a nonempty finite family of convex functions H → ℝ, `convexDirectionalDeriv_finite_iSup` maximizes the directional derivatives over branches attaining the value. `convexSubdiff_finite_iSup` takes the convex hull of just those subdifferentials. [`isCompact_convexHull`](../Optimlib/Convex/CompactHull.lean) preserves compactness in finite dimension. | [SubdiffMax](../OptimlibTest/SubdiffMax.lean): max(x,−x,−1) has slopes [−1,1] at 0 but only 1 at 1. The formula agrees with the ε-rule below. [Rockafellar1970](../Examples/Rockafellar1970.lean): at x = 1, max(0,∣x∣−1) has right derivative max(0,d). |
| [Constrained minimum](../Optimlib/Convex/SubdiffAffine.lean) · New | For proper convex f, convex C and x ∈ C ∩ dom f, the condition 0 ∈ ∂f(x) + N_C(x) suffices for a minimum on C. It is necessary if ri C meets ri(dom f) (`isMinOn_iff_zero_mem_convexSubdiff_add_regularNormalConeAt_of_ri`). | [SubdiffAffine](../OptimlibTest/SubdiffAffine.lean): necessity fails for a singleton at a jump. See also [DomainKKT](../OptimlibTest/DomainKKT.lean), [ConvexKKT](../OptimlibTest/ConvexKKT.lean) and [AffineSlater](../OptimlibTest/AffineSlater.lean) for boundary multipliers and dual attainment. |
| [Minty](../Optimlib/Variational/MaximalMonotone.lean) and [cyclic monotonicity](../Optimlib/Variational/MaximalCyclic.lean) · Existing | For t > 0, `mintyEquiv` pairs maximal monotone graphs with firmly nonexpansive maps. For proper closed convex f, the resolvent of ∂f is the proximal map. Maximal cyclically monotone graphs are precisely such subdifferentials. | [MaximalMonotone](../OptimlibTest/MaximalMonotone.lean), [CyclicMonotone](../OptimlibTest/CyclicMonotone.lean): rotation is monotone but fails a triangular cycle. [IntegratedRelativeSplitting](../OptimlibTest/IntegratedRelativeSplitting.lean): transverse axes satisfy relative qualification only. |

## Support functions, polars and dual norms

| Source | Conditions and guarantee | Replay and limit |
| --- | --- | --- |
| [Support bounds](../Optimlib/Convex/SupportFunction.lean) · [Robust constraints](../Optimlib/Problem/Robust.lean) · Existing | `supportFunction_le_coe_iff` tests `σ_C(u) ≤ b` by checking `⟪x,u⟫ ≤ b` for all `x ∈ C`. For center `a` and nonnegative radii, `supportFunction_closedBall` and `supportFunction_coefficientBox` add `r‖u‖` and `∑ rᵢ∣uᵢ∣` respectively to `⟪a,u⟫`. | [Robust](../OptimlibTest/Robust.lean): zero widths work; a negative radius gives an empty ball. |
| [Support calculus](../Optimlib/Convex/SupportFunction.lean) · New | Support is subadditive, adds under Minkowski sums, gains `⟪u,a⟫` under translation by `a` and is unchanged by closed convex hull. For linear `A`, `supportFunction_image` gives `σ_{AC}(u) = σ_C(A*u)`. `supportFunction_smul` allows all `t ≥ 0` for nonempty `C`. | [SupportFunction](../OptimlibTest/SupportFunction.lean): using `A` instead of its adjoint gives 0 instead of 3. `σ_∅ = ⊥` breaks zero scaling; a ray can give `⊤`. |
| [Support representation](../Optimlib/Convex/SupportFunction.lean) · New | Support half-spaces recover nonempty closed convex `C`; `convexSubdiff_supportFunction` identifies `∂σ_C(u)` with the maximizers in `C`. For proper closed subadditive `p` homogeneous for positive scales, `eq_supportFunction_convexSubdiff_zero` gives `p = σ_{∂p(0)}`. | [SupportFunction](../OptimlibTest/SupportFunction.lean): `(0,1)` and `[0,1]` have equal support but only the latter attains it at `u = 1`. The open-ray indicator fails the representation. |
| [One-sided polar](../Optimlib/Convex/GaugePolar.lean) · New · Mathlib | `oneSidedPolar` tests `⟪u,x⟫ ≤ 1` for all `x ∈ C`. `oneSidedPolar_oneSidedPolar` gives `C°° = cl conv(C ∪ {0})` for any `C`. Symmetry gives Mathlib's absolute `LinearMap.polar`; for a `ProperCone` the test reduces to `⟪u,x⟫ ≤ 0`. | [GaugePolar](../OptimlibTest/GaugePolar.lean): `[0,1]° = (−∞,1]`, not `[−1,1]`. The nonnegative ray has nonpositive polar but nonnegative inner dual. |
| [Gauge](../Optimlib/Convex/GaugePolar.lean) · New · Mathlib | `extendedGauge` takes the infimum over positive `r` with `x ∈ rC`, unlike Mathlib’s `egauge` over ℝ, which allows both signs. `extendedGauge_eq_supportFunction_oneSidedPolar` gives `γ_C = σ_{C°}` for closed convex `C` containing zero. Absorbency alone gives agreement with real `gauge`. | [GaugePolar](../OptimlibTest/GaugePolar.lean): the unit ball gives the norm. For `[0,1]` at `−1` no scale works: `⊤`, not the real gauge's 0. |
| [Dual norm](../Optimlib/Convex/DualNorm.lean) · New | For `p : VectorNorm H`, `supportFunction_unitBall_eq_dualNorm` gives `pᵒ(u)` as the attained support of `p ≤ 1`. Thus `∣⟪u,x⟫∣ ≤ pᵒ(u)p(x)`; `dualNorm_dualNorm` recovers `p` under the same pairing. | [DualNorm](../OptimlibTest/DualNorm.lean): the Euclidean norm is self-dual; `ℓ₁` and `ℓ∞` exchange roles. The unit sphere is empty in dimension zero. |

## Fenchel conjugates

| Source | Conditions and guarantee | Replay and limit |
| --- | --- | --- |
| [Fenchel–Young](../Optimlib/Convex/Conjugate.lean) · Existing | For proper `f`, `fenchelYoung_eq_iff` gives equality in `⟪u,x⟫ ≤ f(x) + f*(u)` exactly when `u ∈ ∂f(x)`, without convexity. `fenchelConjugate_convexIndicator` gives `δ_C* = σ_C` for any `C`. | [Conjugate](../OptimlibTest/Conjugate.lean): the empty-set indicator has conjugate `⊥` and violates the inequality. |
| [Biconjugate](../Optimlib/Convex/Biconjugate.lean) · [Inversion](../Optimlib/Convex/ConjugateClosed.lean) · Existing | `f*` is always closed convex. For proper closed convex `f`, `fenchelMoreau` gives `f** = f` and `mem_convexSubdiff_iff_mem_convexSubdiff_conjugate` gives `u ∈ ∂f(x) ↔ x ∈ ∂f*(u)`. | [Biconjugate](../OptimlibTest/Biconjugate.lean): the indicator of `(0,1)` becomes that of `[0,1]`. [MoreauEnvelope](../OptimlibTest/MoreauEnvelope.lean): inversion fails at an open ray's endpoint. |
| [Infimal convolution](../Optimlib/Convex/InfimalConvolution.lean) · Existing | For proper `f,g`, `fenchelConjugate_infimalConvolution` gives `(f □ g)* = f* + g*` without attainment. For closed convex terms, strictly positive summed recession costs in every pair of opposite nonzero directions ensure a minimizing split at every finite value. | [InfimalConvolution](../OptimlibTest/InfimalConvolution.lean): `exp □ 0` is zero without a minimizing split. [Rockafellar1970](../Examples/Rockafellar1970.lean): for `h(x) = max(0,∣x∣−1)`, conjugacy and the max rule both give `∂h(1) = [0,1]`. |
| [Changes of variables and products](../Optimlib/Convex/ConjugateCalculus.lean) · New | `fenchelConjugate_mul` gives `c f*(u/c)` for `c · f` with `c > 0`; `f(c·)` gives `f*(u/c)` for `c ≠ 0`. Translating to `f(·−a)` adds `⟪u,a⟫`; adding `⟪a,·⟫+b` gives `f*(u−a)−b`. `fenchelConjugate_separable_sum` conjugates finite sums on separate coordinates termwise for proper terms. | [ConjugateCalculus](../OptimlibTest/ConjugateCalculus.lean): input scale `−2` works; zero breaks both scaling rules. The empty sum works; pairing constant `⊤` and `⊥` breaks the sum rule. |
| [Fenchel duality](../Optimlib/Duality/Fenchel.lean) · Existing | For proper convex `f,g` and linear `A`, suppose `f + g ∘ A` is bounded below and some `x ∈ dom f` has `Ax ∈ dom g` with `g` continuous there. `fenchelRockafellar` equates the primal infimum with the attained maximum of `−f*(−A*v) − g*(v)`. | [Fenchel](../OptimlibTest/Fenchel.lean): minimizing `2x` over `x > 1` gives dual maximum 2 but no primal minimizer. |
| [Sums and linear maps](../Optimlib/Convex/ConjugateSum.lean) · New | For proper convex `f,g`, let linear `A` map some `a ∈ ri(dom f)` into `ri(dom g)`. Then `fenchelConjugate_add_comp_of_ri` gives `(f + g ∘ A)*(u) = infᵥ [f*(u−A*v) + g*(v)]`, attained when finite. `A = I` gives infimal convolution; `f = 0` restricts `v` to `A*v = u`. Properness alone suffices for `≤`. | [ConjugateSum](../OptimlibTest/ConjugateSum.lean): complementary axes qualify. An empty adjoint fiber gives `⊤`; the zero map into the endpoint of `−√x` preserves equality at zero but loses attainment. |
| [Perspective](../Optimlib/Convex/ConjugatePerspective.lean) · New | For proper `f`, set `P(x,t) = t f(x/t)` for `t > 0` and `⊤` otherwise. `fenchelConjugate_extendedPerspective` gives the indicator of `f*(u) + s ≤ 0`. If `f` is also closed convex, `P**` changes only the `t = 0` slice to `recessionFunction f`. | [ConjugatePerspective](../OptimlibTest/ConjugatePerspective.lean): for the squared norm, `P(0,0) = ⊤` but `P**(0,0) = 0`; at zero time nonzero inputs still cost `⊤`. |
| [Norms and powers](../Optimlib/Convex/ConjugatePower.lean) · New | For a vector norm `p`, `fenchelConjugate_vectorNorm` gives `p*` as the indicator of `pᵒ ≤ 1`. For `r,s > 1` with `1/r + 1/s = 1`, `fenchelConjugate_vectorNorm_rpow_div` sends `pʳ/r` to `(pᵒ)ˢ/s`. `‖x‖²` gives `‖u‖²/4`; `‖x‖²/2` is self-conjugate. | [ConjugatePower](../OptimlibTest/ConjugatePower.lean): the conjugate of `abs` is 0 at `−1` and `⊤` at 2. The cubic `ℓ₁` example gives exponent `3/2` on `ℓ∞`. |
| [Exponential and logarithm](../Optimlib/Convex/ConjugateExp.lean) · New | `fenchelConjugate_exp_of_pos` gives `y log y − y` for `y > 0`; the value is 0 at zero and `⊤` for `y < 0`. For `negLog` with domain `(0,∞)`, `fenchelConjugate_negLog_of_neg` gives `−1 − log(−y)` for `y < 0`, and the conjugate is `⊤` elsewhere. | [ConjugateExp](../OptimlibTest/ConjugateExp.lean): the exponential's conjugate is not attained at zero. For `negLog` at `y = −2`, `x = 1/2` attains the value. |
| [Log-sum-exp](../Optimlib/Convex/LogSumExp.lean) · Existing | For a nonempty finite index set, `fenchelConjugate_logSumExp` and `fenchelConjugate_simplexNegEntropy` pair log-sum-exp with `∑ pᵢ log pᵢ` on the probability simplex (zero terms contribute 0), `⊤` outside. On the simplex the log-sum-exp conjugate is attained iff all entries are positive. | [LogSumExp](../OptimlibTest/LogSumExp.lean) · [ConjugateExp](../OptimlibTest/ConjugateExp.lean): `(1/2,1/2,0)` gives `−log 2` without attainment; `(1,1,0)` gives `⊤`. |

## Strong convexity, smoothness and duality

| Source | Conditions and guarantee | Replay and limit |
| --- | --- | --- |
| [Gradient criteria](../Optimlib/Convex/GradientCriteria.lean) · New; [Descent](../Optimlib/Analysis/Descent.lean), [Local Hessian](../Optimlib/Analysis/LocalHessian.lean) · Existing | For differentiable f : H → ℝ on an open convex set, convexity is equivalent to first-order support and to gradient monotonicity (`convexOn_iff_gradient_monotone`). For C² functions it is equivalent to ∇²f ≥ 0 (`convexOn_iff_hessian_nonneg`). | [GradientCriteria](../OptimlibTest/GradientCriteria.lean): affine support is exact, a rank-one quadratic is convex despite a singular Hessian, and −x² has negative curvature. |
| [Strong convexity](../Optimlib/Convex/GradientCriteria.lean) · New, Mathlib; [Bregman](../Optimlib/Convex/Bregman.lean) · Existing | For differentiable f : H → ℝ on an open convex set and μ > 0, μ-strong convexity is equivalent to convexity of f − μ‖·‖²/2 (`strongConvexOn_iff_convex`), a Bregman lower bound μ‖y−x‖²/2 or μ-strong monotonicity of ∇f. For C² functions `strongConvexOn_iff_hessian_lower_bound` adds ∇²f ≥ μI as an equivalent test. | [GradientCriteria](../OptimlibTest/GradientCriteria.lean): x²/2 attains equality at μ = 1; x⁴ is strictly convex but has no positive global modulus. |
| [Strong subdifferential monotonicity](../Optimlib/Convex/StrongSubdiff.lean) · New | For proper f, `IsStronglyConvex` agrees with `StrongConvexOn` on dom f. If f is also closed and convex and μ ≥ 0, `isStronglyConvex_iff_convexSubdiff_strongMonotone` equates this with μ-strong monotonicity of ∂f. Quadratic support by every subgradient is equivalent too. | [StrongConjugate](../OptimlibTest/StrongConjugate.lean): μ‖x‖²/2 + δ_C retains modulus μ > 0 for nonempty closed convex C. The zero function admits μ = 0 but not μ = 1. |
| [Baillon–Haddad](../Optimlib/Convex/Smoothness.lean) · New; [Descent](../Optimlib/Analysis/Descent.lean) · Existing | For differentiable convex f : H → ℝ and L > 0, `lipschitzWith_gradient_iff_cocoercive` and `lipschitzWith_gradient_iff_quadratic_upper` equate an L-Lipschitz gradient, 1/L-cocoercivity and an upper error bound L‖y−x‖²/2 above the tangent. | [Smoothness](../OptimlibTest/Smoothness.lean), [Descent](../OptimlibTest/Descent.lean): L‖x‖²/2 gives equality. The gradient of −x² is 2-Lipschitz but not cocoercive. |
| [Conjugate smoothness](../Optimlib/Convex/StrongConjugate.lean) · New | For proper closed convex f and μ > 0, `isStronglyConvex_iff_fenchelConjugate_smooth` equates μ-strong convexity with `f*` finite and differentiable everywhere with 1/μ-Lipschitz gradient. Then `∇f*(u)` uniquely maximizes ⟪u,x⟫ − f(x). | [StrongConjugate](../OptimlibTest/StrongConjugate.lean): μ‖x‖²/2 gives u/μ. Adding the indicator of [0,∞) gives 0 for u ≤ 0. At μ = 0 the zero function has `f*(1) = ⊤`. |
| [Moreau envelope](../Optimlib/Algorithm/MoreauEnvelope.lean) · Existing | For proper closed convex f and t > 0, `lipschitzWith_gradient_moreauEnvelope` gives the 1/t bound on the envelope gradient. Thus the conjugate of the envelope is t-strongly convex. | [StrongConjugate](../OptimlibTest/StrongConjugate.lean), [MoreauEnvelope](../OptimlibTest/MoreauEnvelope.lean): at t = 0 the envelope of ∣x∣ is identically zero and gains minimizers. |

## ε-subgradients and suprema

| Source | Conditions and guarantee | Replay and limit |
| --- | --- | --- |
| [Approximate support](../Optimlib/Convex/EpsilonSubdiff.lean) · New | `epsilonSubdiff` requires a finite base value and allows support error ε. The sets are closed, convex and increasing in ε. Both ε = 0 and intersection over ε > 0 recover ∂f. For proper f, `mem_epsilonSubdiff_iff_fenchelYoung` tests whether the Fenchel–Young gap is ≤ ε. | [EpsilonSubdiff](../OptimlibTest/EpsilonSubdiff.lean): for ‖x‖²/2 and ε ≥ 0 the set is the closed ball centered at x of radius √(2ε). Negative errors give ∅. |
| [Approximate minima](../Optimlib/Convex/EpsilonSubdiff.lean) · New | For proper f, `zero_mem_epsilonSubdiff_iff` characterizes ε-minimality by 0 ∈ ∂εf(x). For proper closed convex f, `epsilonSubdiff_nonempty` gives ε-subgradients throughout dom f for every ε > 0. | [EpsilonSubdiff](../OptimlibTest/EpsilonSubdiff.lean): −√x has no exact subgradient at 0. For ε > 0, log ε is an ε-minimizer of exp, which has no minimizer. |
| [Error splitting](../Optimlib/Convex/EpsilonSubdiff.lean) · New | `add_epsilonSubdiff_subset` adds errors without qualification. For proper convex f and g with intersecting relative interiors of their domains, `epsilonSubdiff_add_of_ri` gives equality for ∂ε(f+g) after taking the union over all nonnegative splits of ε. | [EpsilonSubdiff](../OptimlibTest/EpsilonSubdiff.lean): quadratic terms admit a split. For −√x and the indicator of {0}, the reverse inclusion fails at x = ε = 0. |
| [Pointwise supremum](../Optimlib/Convex/SubdiffSup.lean) · New | For a nonempty family of convex functions H → ℝ bounded above at each point, let F = supᵢ fᵢ. For each ε > 0, take the closed convex hull of the union of ∂εfᵢ(x) over fᵢ(x) ≥ F(x) − ε. `convexSubdiff_iSup` identifies ∂F(x) with the intersection of these hulls. | [SubdiffSup](../OptimlibTest/SubdiffSup.lean): x − 1/(n+1) has no active branch but ∂F(x) = {1}. The real supremum formula fails for x + i indexed by i ∈ ℝ. |
| [Danskin](../Optimlib/Convex/Danskin.lean) · New | On a nonempty compact metric parameter space, take convex differentiable branches H → ℝ with jointly continuous values and gradients. The maximum is attained. `hasRightDerivative_ciSup_of_compact` maximizes ⟪∇fₐ(x),d⟫ over active a for the right derivative; `convexSubdiff_ciSup_of_compact` gives the convex hull of active gradients. | [Danskin](../OptimlibTest/Danskin.lean): maximizing ax over [−1,1] gives ∣x∣. At 0 the derivative ∣d∣ and subdifferential [−1,1] agree with the support and finite maximum formulas. |
| [Value gradient](../Optimlib/Convex/Danskin.lean) · New | Under the same Danskin assumptions, `hasGradientAt_ciSup_of_active_eq` gives the common active gradient when all active gradients agree. A unique maximizer suffices (`hasGradientAt_ciSup_of_unique`). | [Danskin](../OptimlibTest/Danskin.lean): all a ∈ [−1,1] maximize a²x² at x = 0 with gradient 0. For x + a on 0 < a < 1, no branch is active although ∂F(x) = {1}. |

## Closed convex envelopes

| Source | Conditions and guarantee | Replay and limit |
| --- | --- | --- |
| [Affine minorants](../Optimlib/Convex/ClosedConvexEnvelope.lean) · New | For proper f, `biconjugate_eq_iSup_affine_minorants` expresses `f**` as the pointwise supremum of continuous affine minorants. If one exists, `isGreatest_biconjugate` gives the greatest closed convex minorant, which is proper. Biconjugation is monotone and, under these hypotheses, idempotent. | [ClosedConvexEnvelope](../OptimlibTest/ClosedConvexEnvelope.lean): −x² has no affine minorant and `f** = ⊥`. Strict order need not survive biconjugation. |
| [Epigraph](../Optimlib/Convex/ClosedConvexEnvelope.lean) · New; [Biconjugate](../Optimlib/Convex/Biconjugate.lean) · Existing | For proper f with a continuous affine minorant, `realEpigraph_biconjugate` identifies the real epigraph of `f**` with the closed convex hull of the real epigraph of f. For proper closed convex f, `fenchelMoreau` recovers f. | [ClosedConvexEnvelope](../OptimlibTest/ClosedConvexEnvelope.lean), [Biconjugate](../OptimlibTest/Biconjugate.lean): the indicators of {−1,1} and (−1,1) both yield the indicator of [−1,1]. The first needs convexification, the second closure. |

## Fenchel stopping certificates

For proper f and g, let `P(x) = f(x) + g(Ax)` and
`D(y) = −f*(−A*y) − g*(y)`. The [Fenchel gap](../Optimlib/Duality/FenchelGap.lean)
`fenchelGap f g A x y` is Δ = P(x) − D(y), not the Lagrange gap.
A certificate uses only x, y and the problem data. Neither an optimal
value nor strong duality is required to **check** it.

| Question | Guarantee | Replay and limit |
| --- | --- | --- |
| How accurate are the candidates? | `primal_sub_iInf_le_fenchelGap` and `iSup_sub_dual_le_fenchelGap` bound P(x) − inf P and sup D − D(y) by Δ. By `fenchelGap_le_iff`, Δ ≤ ε iff P(x) ≤ D(y) + ε. | [FenchelGap](../OptimlibTest/FenchelGap.lean): infeasibility on either side gives ⊤, not a finite stopping bound. |
| Which condition is inexact? | `fenchelGap_eq_add` splits Δ into two nonnegative `fenchelYoungGap` terms. By `fenchelGap_le_iff_exists_epsilonSubdiff`, Δ ≤ ε iff −A*y ∈ ∂δf(x) and y ∈ ∂ηg(Ax) for some δ, η ≥ 0 **with δ + η = ε**. `fenchelGap_eq_zero_iff` recovers exact KKT. | [FenchelGap](../OptimlibTest/FenchelGap.lean): negative slopes, one zero error and two positive errors. Allowing ε twice would only give 2ε. |
| Does a certificate exist? | Assume convexity, finite inf P and a ∈ ri dom f with Aa ∈ ri dom g. `exists_fenchelDual_eq_of_ri` gives dual attainment. `primal_le_iInf_add_iff_exists_fenchelGap_le` makes the certificate necessary as well as sufficient for ε-optimality. | [Fenchel](../OptimlibTest/Fenchel.lean) and [ConjugateSum](../OptimlibTest/ConjugateSum.lean): primal and dual nonattainment are different failures. |
| How far is x from a minimizer p? | If P is proper and μ-strongly convex, μ > 0, `quadratic_le_fenchelGap` gives μ‖x − p‖²/2 ≤ Δ. `norm_sub_le_of_fenchelGap_le` gives ‖x − p‖ ≤ √(2ε/μ) when Δ ≤ ε. | [FenchelGap](../OptimlibTest/FenchelGap.lean): the bound is sharp. A constant function gives zero gap arbitrarily far from a chosen minimizer. |

For `P(x) = ‖x − b‖²/2 + λ‖Ax‖₁`, λ > 0, first check ‖y‖∞ ≤ λ.
Then Δ is `P(x) + ‖A*y‖²/2 − ⟪A*y,b⟫`. In one dimension with b = 2,
λ = 1 and A the identity, y = 1 gives Δ = 1/2 at x = 0 and Δ = 0 at
x = 1. The [worked example](../Examples/FenchelCertificate.lean) uses
`dual_feasible_iff`, `gap_eq` and `certificate` to prove the bounds and
checks why y = 2 cannot certify a finite error.

```sh
lake env lean Examples/FenchelCertificate.lean
```

## Inexact steps and exact subgradients

An [inexact proximal step](../Optimlib/Algorithm/InexactProximal.lean)
`IsInexactProxStep g t a b ε` means (a − b)/t ∈ ∂εg(b). Use t > 0.
Even for g = 0, a small error in the proximal subproblem's objective
does not imply this condition. Use `IsInexactProxStep.eq_of_zero_function`
to obtain b = a.

- With proper g and finite g(p), `IsInexactProxStep.gap_le` bounds g(b) − g(p)
  by `(‖a − p‖² − ‖b − p‖² − ‖a − b‖²)/(2t) + ε`.
  For closed convex g, `isInexactProxStep_zero_iff` recovers the exact
  prox, and `IsInexactProxStep.norm_sub_prox_sq_le` bounds the squared
  distance to that prox by tε.
- For proper convex g, fixed t and N > 0, `inexactProximal_average_le`
  bounds the value gap to p at the **average of x₁ through x_N** by
  `‖x₀ − p‖²/(2tN) + (∑ᵢ εᵢ)/N`, summing over 0 ≤ i < N.
  [InexactProximal](../OptimlibTest/InexactProximal.lean) checks one step,
  zero and constant errors, and a failure at the last iterate. The exact
  `proximalPoint_gap_le` is a separate last-iterate guarantee.

For proper closed convex f, start with u ∈ ∂εf(x).
[Subgradient approximation](../Optimlib/Convex/SubdiffApproximation.lean)
uses `prox_correction_of_mem_epsilonSubdiff`: at y = prox f t (x + tu),
the slope v = u + (x − y)/t is exact and ‖x − y‖² ≤ tε.
In the Brøndsted–Rockafellar theorem
`exists_mem_convexSubdiff_of_mem_epsilonSubdiff`, any radius r > 0
gives ‖y − x‖ ≤ r and ‖v − u‖ ≤ ε/r. Use t = r²/ε for ε > 0;
at ε = 0 the original pair suffices.

`closure_domain_convexSubdiff` equates the closures of dom ∂f and dom f.
`exists_mem_convexSubdiff_of_epsilon_min` gives a nearby slope of norm
at most ε/r. [SubdiffApproximation](../OptimlibTest/SubdiffApproximation.lean)
checks unequal radii, −√x at zero (the point must move) and exp (there
need not be a minimizer). See Brøndsted and Rockafellar, *On the
Subdifferentiability of Convex Functions*.

## Smoothing a maximum

[Nesterov smoothing](../Optimlib/Convex/NesterovSmoothing.lean) replaces
`F(x) = ψ*(Ax)` by `Fτ(x) = ψτ*(Ax)`, where `regularizedPenalty`
sets ψτ = ψ + τd. Use τ > 0. `IsSmoothingData` requires proper closed
convex ψ with compact domain Q and a continuous, σ-strongly convex d
on Q with σ > 0 and 0 ≤ d ≤ B.

- `IsSmoothingData.sandwich` gives Fτ ≤ F ≤ Fτ + τB.
  Both objectives are finite and convex. The penalty ψτ is τσ-strongly
  convex. Its unique maximizing argument at Ax is `u = ∇ψτ*(Ax)`.
  `IsStronglyConvex.hasGradientAt_conjugateObjective` gives ∇Fτ(x) = `A*u`.
  `IsStronglyConvex.lipschitzWith_gradient_conjugateObjective` gives the
  gradient Lipschitz constant Lτ = ‖A‖²/(τσ). Neither result requires
  joint continuity of a family of branches.
  [NesterovSmoothing](../OptimlibTest/NesterovSmoothing.lean) compares
  with Danskin, checks a nonsymmetric map and gives an unbounded bias
  when ψ(u) = d(u) = u²/2 on the whole line.
- [Entropy](../Optimlib/Convex/EntropySmoothing.lean): for the indicator of
  the probability simplex with n ≥ 1, `isSmoothingData_shiftedNegEntropy`
  uses d(p) = ∑ pᵢ log pᵢ + log n, σ = 1 and B = log n.
  `supportFunction_probabilitySimplex` gives the maximum coordinate.
  `fenchelConjugate_regularized_simplex` gives τ log(∑ exp(xᵢ/τ)) − τ log n.
  `hasGradientAt_entropySmoothing` gives softmax(x/τ).
  [EntropySmoothing](../OptimlibTest/EntropySmoothing.lean) checks a tie,
  zero probability, n = 1 and one entropy mirror step from uniform
  weights with slope **−x** and step 1/τ. The opposite sign can fail.
- [Huber](../Optimlib/Convex/Huber.lean): on [−1,1] use d(u) = u²/2.
  `fenchelConjugate_regularized_interval` gives `huber τ x`, equal to
  x²/(2τ) for ∣x∣ ≤ τ and ∣x∣ − τ/2 otherwise. `hasGradientAt_huber`
  clips x/τ to [−1,1]. [MoreauEnvelope](../OptimlibTest/MoreauEnvelope.lean)
  checks the same value and gradient from the prox of absolute value.
  The bias bound τ/2 is attained at both thresholds.

For [accelerated smoothing](../Optimlib/Algorithm/AcceleratedSmoothing.lean),
assume Lτ > 0 and a **smoothed** minimizer pτ with ‖x₀ − pτ‖ ≤ R.
Use `acceleratedExtrapolate` and step 1/Lτ. For N > 0,
`IsSmoothingData.acceleratedSmoothing_gap_le` gives

`F(x_N) − inf F ≤ 2LτR²/(N+1)² + τB`.

With ε, B > 0, `IsSmoothingData.acceleratedSmoothing_gap_le_epsilon`
takes τ = ε/(2B) and N + 1 ≥ √(4LτR²/ε).
`IsSmoothingData.acceleratedSmoothing_uniform_rate` gives an O(1/ε)
iteration bound when R is uniform in τ. For B = 0 use any positive τ;
for A = 0 the objective is constant and no step is needed.
[AcceleratedSmoothing](../OptimlibTest/AcceleratedSmoothing.lean) shows
that an original minimizer need not minimize Fτ. See Nesterov,
*Smooth Minimization of Non-smooth Functions*.

## Legendre functions and Bregman projections

For proper closed convex h, let U = int dom h. The
[Legendre criteria](../Optimlib/Convex/Legendre.lean) use ordinary
interior. See Rockafellar, *Convex Analysis*, §26.

- `IsEssentiallySmooth` requires nonempty U, differentiability on U and
  gradient norms tending to infinity along interior sequences approaching
  a domain boundary point. By `isEssentiallySmooth_iff_subsingleton`, this
  is equivalent to ∂h being at most single-valued everywhere. Then dom ∂h = U.
- `IsEssentiallyStrictlyConvex` requires strict convexity on every convex
  subset of dom ∂h. By `isEssentiallyStrictlyConvex_iff`, distinct points
  cannot share a subgradient. Conjugacy interchanges the two conditions.
- `IsLegendre` requires both. `IsLegendre.fenchelConjugate` and
  `IsLegendre.gradient_conjugate_gradient` give continuous inverse
  gradients between U and `int dom h*`. In [Legendre](../OptimlibTest/Legendre.lean)
  the gradient of exp has image (0,∞), with inverse log, even though
  its conjugate is finite at zero. The open-ray indicator shows why
  closedness matters for the smoothness criterion.

Use `D(y,x) = h(y) − h(x) − ⟪∇h(x),y − x⟫` with y in dom h and
center x in U. The [projection results](../Optimlib/Convex/BregmanProjection.lean)
use `bregman_nonneg_of_mem_convexSubdiff` for nonnegativity. For Legendre h,
`IsLegendre.bregman_eq_zero_iff` gives equality only if y = x.
For x,y ∈ U, `IsLegendre.bregman_eq_conjugate` gives
`D_h(y,x) = D_{h*}(∇h(x),∇h(y))`. Note the reversed arguments.

For closed convex C meeting U, `IsLegendre.exists_bregmanProjection`
gives a unique minimizer p of D(·,x) on C ∩ dom h. It lies in C ∩ U.
There, `IsLegendre.mem_bregmanMinimizers_iff` tests
⟪∇h(p) − ∇h(x),z − p⟫ ≥ 0 for all z ∈ C. For z ∈ C ∩ dom h,
`IsLegendre.bregman_pythagorean` gives D(z,p) + D(p,x) ≤ D(z,x).
[BregmanProjection](../OptimlibTest/BregmanProjection.lean) compares
Euclidean projection and asymmetric entropy. For h(s) = s log s extended
to zero and C = {0}, C misses U and the only possible projection is on
the boundary.

### Mirror descent

[Mirror descent](../Optimlib/Algorithm/MirrorDescent.lean) evaluates one
slope per step, not two as in Mirror-Prox. Legendre geometry alone does
not guarantee a step for every linear perturbation. On the probability
simplex, `positiveSimplex` supplies relative centers; the simplex has
empty ambient interior.

- **Nonsmooth average.** Assume `IsBregmanOn C U h g σ`,
  `IsBregmanProx C U g P`, convex f on C, x₀ ∈ U and p ∈ C.
  For supporting slopes wᵢ on C with ‖wᵢ‖ ≤ G, take
  `xᵢ₊₁ = P(xᵢ,t wᵢ)` with t > 0. For N > 0,
  `mirrorDescent_average_le` bounds the gap at the average of
  **x₀ through x_{N−1}** by D(p,x₀)/(tN) + tG²/(2σ).
- **Relative smoothness.** On an open convex set with differentiable f
  and h, [relative convexity](../Optimlib/Convex/RelativeSmoothness.lean)
  uses `convexOn_sub_iff_relativeSmooth` for the equivalence between
  convexity of Lh − f and D_f ≤ L D_h. `convexOn_sub_iff_relativeStrongConvex`
  does the same for f − μh and μ D_h ≤ D_f. `HasRelativeBoundsOn` uses convex h, L > 0,
  0 ≤ μ ≤ L and both bounds from centers in U to **all** of C.
  Interior bounds alone need not cover boundary comparators. With
  f = h = −log on (0,∞), relative smoothness holds without a globally
  Lipschitz gradient. See [RelativeSmoothness](../OptimlibTest/RelativeSmoothness.lean)
  and Lu, Freund and Nesterov, *Relatively Smooth Convex Optimization*.
- **Last iterate.** Start in U and assume `IsBregmanStep` with ∇f(x)/L.
  `relativeGradient_step_le` gives f(x⁺) − f(p) ≤ (L − μ)D(p,x) − L D(p,x⁺).
  `relativeGradient_gap_le` bounds f(x_N) − f(p) by L D(p,x₀)/N.
  For μ > 0 and optimal p, `relativeGradient_bregman_le_geometric`
  contracts **D(p,x)** by 1 − μ/L, not necessarily the norm or value
  gap. [MirrorDescent](../OptimlibTest/MirrorDescent.lean) checks μ = L,
  a boundary comparator, entropy and Euclidean steps, and a missing step
  for exp.

## Marginal values and sensitivity

For F on `WithLp 2 (H × K)`, the [marginal](../Optimlib/Convex/Marginal.lean)
is m(b) = infₓ F(b,x). `marginal_add_convexIndicator` recovers
`partialValue`. Convexity passes to m and `fenchelConjugate_marginal`
gives `m*(y) = F*(y,0)`. An empty feasible section gives ⊤ and an
unbounded-below section gives ⊥. By `isProperFunction_marginal_iff`,
properness requires a point below ⊤ and a real lower bound on each
section; properness of F alone does not suffice.

- At a finite attained value, `mem_convexSubdiff_marginal_iff` gives
  y ∈ ∂m(b) iff (y,0) ∈ ∂F(b,x). Without attainment,
  `mem_epsilonSubdiff_of_mem_marginal` lifts y ∈ ∂εm(b) to
  (y,0) ∈ ∂_{ε+δ}F(b,x) if F(b,x) ≤ m(b) + δ.
- For proper convex m at b ∈ int dom m, `hasGradientAt_marginal`
  uses an attaining x whose fixed branch F(·,x) is finite near b and
  differentiable at b. Its gradient is ∇m(b). There is no derivative
  assumption on an optimizer map. [Marginal](../OptimlibTest/Marginal.lean)
  covers tied optimizers, a nonsmooth branch and b² + exp x, whose
  finite infimum is not attained.

For proper f,g, the [perturbation](../Optimlib/Duality/Perturbation.lean)
`perturbationValue` is V(b) = infₓ [f(x) + g(Ax + b)].
`fenchelConjugate_perturbationValue` gives `V*(y) = f*(−A*y) + g*(y)`.
At finite V(b), `mem_convexSubdiff_perturbationValue_iff` tests
D(y) + ⟪y,b⟫ = V(b). At b = 0, the relative-interior conditions for
[Fenchel certificates](#fenchel-stopping-certificates) give a multiplier
without primal attainment. If V is proper convex and 0 ∈ int dom V,
`convexDirectionalDeriv_perturbationValue_zero` evaluates the support
of the optimal multipliers. `differentiableAt_perturbationValue_zero_iff`
requires a **unique** such multiplier.

For a closed convex cone K and b − Ax ∈ K, use g = δ_{−K} and perturb
by **−b**. At finite value, `neg_mem_convexSubdiff_conicRhsValue_iff`
identifies the subgradient **−y** with a dual-cone multiplier y that
attains the value. [Perturbation](../OptimlibTest/Perturbation.lean)
checks the sign for minimizing (x − 1)²/2 under x ≤ b: at b = 0 the
multiplier is 1 but the derivative is −1. For V(b) = ∣b∣, both 1 and −1
are optimal multipliers at zero, but V is not differentiable there.

## Error bounds and linear convergence

Let S be the **nonempty** set of global minimizers, m the minimum,
r = dist(x,S), p a nearest minimizer, and δ = f(x) − m. The
[global conditions](../Optimlib/Convex/ErrorBound.lean) use positive
moduli. The three conditions that use distance require a nonempty
solution set explicitly. The PL inequality itself uses no projection.

| Condition | Inequality | Implication for differentiable convex f |
| --- | --- | --- |
| `HasSolutionQuadraticGrowth` | αr²/2 ≤ δ | `HasSolutionQuadraticGrowth.restrictedSecant` gives β = α/2. |
| `HasRestrictedSecant` | βr² ≤ ⟪∇f(x),x − p⟫ | `HasRestrictedSecant.gradientErrorBound` gives κ = 1/β. |
| `HasGradientErrorBound` | r ≤ κ‖∇f(x)‖ | `HasGradientErrorBound.pl` gives μ = 1/(2κ). |
| `HasPL` (Polyak–Łojasiewicz) | 2μδ ≤ ‖∇f(x)‖² | For L-Lipschitz gradients and μ ≤ L, `HasPL.solutionQuadraticGrowth` gives α = L(1 − √(1 − μ/L))². |

With a globally L-Lipschitz gradient and 0 < μ ≤ L,
[PL gradient descent](../Optimlib/Algorithm/PLGradientDescent.lean)
uses step 1/L. `gradientDescent_gap_le_geometric_of_pl` gives
δ(x_k) ≤ (1 − μ/L)ᵏ δ(x₀) **without convexity**.
With an attained minimum, `gradientDescent_exists_tendsto_of_pl`
gives convergence to some solution, not to an arbitrary chosen one.
For smooth convex f, L > 0 and an attained minimum,
`solution_error_bounds_tfae` equates existence of positive moduli,
not their best values. See Karimi, Nutini and Schmidt on the
Polyak–Łojasiewicz condition.

[ErrorBound](../OptimlibTest/ErrorBound.lean) checks all four conditions
for f(x₁,x₂) = x₁²/2, which is not strongly convex. With A(x) = x₁
and y = 0, its Fenchel gap is exactly r²/2. In the same file,
`rankOne_descent` checks one-step convergence with μ = L = 1. Other
tests cover x⁴ near zero and exp, which has no minimizer.
[PLGradientDescent](../OptimlibTest/PLGradientDescent.lean) checks
the rate for μ = 1 and L = 2, a constant objective, and failure of
PL at a nonoptimal stationary point.

### Piecewise linear-quadratic functions

A [PLQ function](../Optimlib/Convex/PiecewiseLinearQuadratic.lean) here is
proper and convex. Its effective domain is a finite union of closed
polyhedra. On cell i it equals ⟪Aᵢx,x⟫/2 − ⟪bᵢ,x⟫ + cᵢ with symmetric Aᵢ.
Outside the union it is +∞. Lower semicontinuity follows from the finite
closed cover. Aᵢ need not be positive semidefinite off a lower-dimensional
cell. Proper polyhedral functions are a special case.

At a shared boundary, v belongs to ∂f(x) exactly when
v − (Aᵢx − bᵢ) is normal to **every** cell containing x.
[PiecewiseLinearQuadratic](../OptimlibTest/PiecewiseLinearQuadratic.lean)
checks f(x) = x² + max(x,0)² + |x|. The epigraph is not polyhedral.
At zero one cell would admit v = 2, but ∂f(0) = [−1,1].
`IsPiecewiseLinearQuadratic.convexSubdiff_graph` proves that the
subgradient graph is a finite union of polyhedra in finite dimension.

For a [finite union of polyhedral graphs](../Optimlib/Variational/PolyhedralErrorBound.lean)
G, a point (x,y) in G with sufficiently small ‖y‖ satisfies
dist(x,{u : (u,0) ∈ G}) ≤ C‖y‖. A Hoffman bound applies on each piece
that meets y = 0. The residual images of all other pieces are closed
and exclude zero. This does not give a [global bound](../OptimlibTest/LCPResidual.lean).

For an [a-averaged map](../Optimlib/Analysis/AveragedRate.lean), 0 < a < 1,
let D be its nonempty fixed-point set. Where dist(w,D) ≤ κ‖Tw−w‖ holds
with κ > 0, squared distance contracts by at most 1 − (1−a)/(aκ²).
Increase κ if necessary. In finite dimension, residuals tend to zero.
An eventual bound suffices for a geometric estimate, including for the
distance to the orbit's own limit: Fejér monotonicity bounds this distance
by 2 dist(w,D). See [van Treek et al.](https://arxiv.org/abs/2510.27540).

For two PLQ objectives, a common positive prox step and a fixed point,
[`douglasRachford_linearRate`](../Optimlib/Algorithm/DouglasRachfordRate.lean)
bounds both dist(wₖ,D) and dist(prox f t wₖ, argmin(f+g)) by M qᵏ with
M > 0 and 0 < q < 1. The same bound holds relative to the corresponding
limits. In [PLQSplitting](../Examples/PLQSplitting.lean) the fixed points
are w ≤ 1 and the minimizers x ≤ 0. With step size 1 from w₀ = 2, the iterates
are 1 + (1/3)ᵏ and their prox images are (1/3)ᵏ. Compare
[Peña, Vera and Zuluaga](https://arxiv.org/abs/2111.06071).

```sh
lake --wfail build
lake env lean -DwarningAsError=true OptimlibTest/AveragedRate.lean
lake env lean -DwarningAsError=true OptimlibTest/PiecewiseLinearQuadratic.lean
lake env lean -DwarningAsError=true Examples/PLQSplitting.lean
```

### Local growth for extended values

For proper closed convex f at a minimizer p,
[local quadratic growth](../Optimlib/Variational/SubdiffErrorBound.lean)
`HasLocalQuadraticGrowth` uses the distance to the whole solution set.
`exists_hasLocalQuadraticGrowth_iff_metricSubregularAt` equates existence
of a positive growth modulus with metric subregularity of ∂f at (p,0).
Growth α gives κ = 2/α. Conversely, subregularity κ gives α = 1/(2κ).
The subgradient residual uses `Metric.infEDist`, so an empty subdifferential
does not count as zero. A singleton solution set gives the pointwise
`HasQuadraticGrowthOn` conclusion on dom f.

For an ε-minimizer in the growth neighborhood,
`HasLocalQuadraticGrowth.infDist_le_of_approxMin` gives r ≤ √(2ε/α).
With subregularity, `MetricSubregularAt.infDist_le_of_approxMin` gives
r ≤ λ + κε/λ for λ > 0 when dist(x,p) + λ is less than the neighborhood
radius. This keeps the [corrected point](#inexact-steps-and-exact-subgradients)
inside it too. [SubdiffErrorBound](../OptimlibTest/SubdiffErrorBound.lean)
checks a line indicator and absolute value: growth near zero need not
extend to the whole line.

## Dual recovery and safe screening

Let f and g be proper closed convex functions, with f μ-strongly convex (μ > 0).
For `P(x) = f(x)+g(Ax)`, minimize `Q(y) = h(y)+g*(y) = −fenchelDual(y)`
on `dom g*`, where `h(y) = f*(−A*y)`.
[Dual recovery](../Optimlib/Algorithm/DualRecovery.lean)
gives `x(y) = ∇f*(−A*y)`, the unique minimizer of f(x) + ⟪y,Ax⟫.
Then ∇h(y) = −Ax(y) is L-Lipschitz, L = ‖A‖²/μ.

Start at any y₀. With t > 0, tL ≤ 1, apply
[dualGradientStep](../Optimlib/Algorithm/DualGradient.lean),
`y ↦ prox g* t (y + t Ax(y))`, at yᵢ or at `acceleratedExtrapolate y i`.
For k ≥ 1, yₖ ∈ `dom g*`. Let y⋆ minimize Q and set R = ‖y₀−y⋆‖.

| Dual error δₖ = Q(yₖ)−Q(y⋆) ≤ B/s² | B | s |
| --- | --- | --- |
| `IsDualGradientData.dualGradient_gap_le` | R²/(2t) | √k |
| `IsDualGradientData.acceleratedDualGradient_gap_le` | 2R²/t | k+1 |

For recovery, assume zero gap at (p,y⋆). A primal minimizer p and a point
a ∈ ri dom f with Aa ∈ ri dom g suffice to obtain such a pair (`exists_fenchelGap_eq_zero_of_ri`).
`IsDualGradientData.dualRecovery_sq_le` gives μ‖x(yₖ)−p‖²/2 ≤ δₖ.
[DualGradient](../OptimlibTest/DualGradient.lean) checks
`f(x)=x²/2, g=δ_{0}, A=I, t=1/2, y₀=1`. Although δₖ → 0, x(yₖ) = −2⁻ᵏ
stays infeasible: the **full gap** Δₖ = P(x(yₖ))+Q(yₖ) = ⊤.

For everywhere finite M-Lipschitz g, set C(u) = u+2M‖A‖√(2u/μ).
`IsDualGradientData.fenchelGap_dualRecovery_le` gives Δₖ ≤ C(δₖ),
hence Δₖ ≤ C(B)/s. For ε > 0, s ≥ C(B)/ε suffices.
Even without Lipschitz g, a **measured** gap ≤ ε bounds
both objective errors by ε and primal distance by √(2ε/μ)
(`IsDualGradientData.certificate`).

### Which ℓ₁ term?

- [FenchelCertificate](../Examples/FenchelCertificate.lean): for
  ‖x−b‖²/2 + λ‖Ax‖₁, λ > 0, project onto ‖y‖∞ ≤ λ.
  For feasible y and `x = b − A*y`, Δ = λ‖Ax‖₁ − ⟪y,Ax⟫.
  With A=I, b=2, λ=t=1, y₀=0, Δ₁=0.
- [Lasso](../Examples/Lasso.lean): for P(w) = ‖Bw−b‖²/2 + λ‖w‖₁,
  λ > 0, minimizers exist. Strong convexity of the conjugate loss makes
  y⋆ = Bw⋆−b unique, not necessarily w⋆. For r = Bw−b,
  `lassoScaledResidual_feasible` certifies `y = r/max(1,‖B*r‖∞/λ)` even at r=0.
  Whenever `‖B*y‖∞ ≤ λ`, Δ = P(w) + ‖y‖²/2 + ⟪y,b⟫ and
  ‖y−y⋆‖ ≤ √(2Δ). For aⱼ = B eⱼ,
  [lasso_gap_safe](../Optimlib/Duality/GapSafe.lean) proves w⋆ⱼ=0 for
  **every** minimizer if ∣⟪aⱼ,y⟫∣ + ‖aⱼ‖√(2Δ) < λ.
  This specializes Ndiaye et al., [Gap Safe Screening Rules for Sparsity
  Enforcing Penalties](https://www.jmlr.org/papers/v18/16-577.html) (2017),
  with y = −λθ. [GapSafe](../OptimlibTest/GapSafe.lean) checks repeated
  columns. Equality is unsafe: B=I, b=2, λ=w⋆=1, y=−1 gives Δ=0.

## Sparse proximal steps

Take the loss ‖Bw−b‖²/2 and z = w−tB*(Bw−b). Start anywhere, with
t > 0 and t‖B‖² ≤ 1. The proximal formulas themselves only need t > 0.
For [separable penalties](../Optimlib/Convex/SeparableProx.lean)
on a finite product of real inner product spaces, use proper closed
convex terms. The sum is proper exactly when each term is proper.
Under properness, lower semicontinuity, epigraph convexity, domain
membership and subgradients are all characterized componentwise.
`prox_separableSum_apply` handles different block dimensions and inputs
outside the domain. [SeparableProx](../OptimlibTest/SeparableProx.lean)
checks an empty product and an indicator paired with absolute value.

- [Lasso and Elastic Net](../Optimlib/Algorithm/SparseProx.lean):
  for λ‖w‖₁ + γ‖w‖²/2, λ > 0, γ ≥ 0, threshold each zⱼ at tλ,
  **then** divide by 1+tγ. This uses the penalized objective, not a
  rescaling of the final estimator (Zou and Hastie, 2005).
  At γ=0, `proximalGradientStep_lasso` gives ISTA and a zero gradient
  mapping is equivalent to the Lasso KKT conditions. At γ>0, the solution
  is unique with growth coefficient γ. [SparseProx](../OptimlibTest/SparseProx.lean)
  checks both thresholds, nonunit t and the wrong order of operations.
- [Group Lasso](../Optimlib/Algorithm/GroupLasso.lean): use disjoint
  groups with penalties λᵢ‖wᵢ‖, λᵢ > 0 (Yuan and Lin, 2006; weights
  include any group-size factor). The conjugate is the indicator of
  the product of radius-λᵢ balls. `blockSoftThreshold` returns zero for
  ‖zᵢ‖ ≤ tλᵢ and (1−tλᵢ/‖zᵢ‖)zᵢ otherwise. A minimizer p exists;
  `groupLasso_gap_le` bounds the objective error at k ≥ 1 by
  ‖w₀−p‖²/(2tk). [GroupLasso](../OptimlibTest/GroupLasso.lean) checks
  the singleton reduction and why scalar thresholding fails on a vector.

### Finite screening

For Lasso use the [scaled residual above](#which-ℓ₁-term).
[lassoScaledGap](../Optimlib/Duality/LassoScreening.lean) is the measured
gap Δ(w), not the objective error e(w) = P(w)−min P. Let C = 1+‖B‖‖b‖/λ.
Then e ≤ Δ ≤ (1+C²)e + 2‖b‖C√(2e). For **any** sequence with e → 0,
Δ eventually falls below each positive tolerance. The set
`lassoScreened` eventually equals the coordinates with strict slack
δⱼ = λ−∣⟪aⱼ,y⋆⟫∣ > 0, even if the sequence alternates between solutions.
Fixing the screened coordinates at zero preserves all minimizers. A zero
coordinate can have δⱼ=0 and never pass. See
[LassoScreening](../OptimlibTest/LassoScreening.lean).

[lasso_proximalGradient_rate](../Optimlib/Algorithm/LassoConvergence.lean)
uses the [polyhedral rate](#polyhedral-growth) below. If eₖ ≤ qᵏe₀,
0 < q < 1, set D = (1+C²)e₀ + 2‖b‖C√(2e₀). Then Δₖ ≤ D(√q)ᵏ.
A sufficient condition for screening is 2‖aⱼ‖√(2D) q^(k/4) < δⱼ.
Only the proof needs q, D and δⱼ. [LassoConvergence](../OptimlibTest/LassoConvergence.lean)
checks D=0 and zero columns. In the [worked example](../Examples/Lasso.lean),
B=[1,1,1/2], b=2, λ=1 and t=1/4. Starting at zero gives (1/4,1/4,0)
in one step. Δ drops from 1/2 to 1/8; the third score drops from 1 to 3/4.
This screens the third column before optimality without selecting one
solution from the segment (s,1−s,0), 0 ≤ s ≤ 1.

## Proximal gradient and restart

Let F = f+g with f convex, ∇f globally L-Lipschitz, g proper closed
convex, t > 0, tL ≤ 1. Write S = argmin F ≠ ∅, d(x) = dist(x,S),
e(x) = F(x)−min F. Set `Tx = prox g t (x − t∇f(x))`,
[G(x) = (x − Tx)/t](../Optimlib/Algorithm/GradientMapping.lean)
and r(x) = ‖G(x)‖. Then G(x)=0 iff Tx=x iff x ∈ S.
For feasible x, t r(x)²/2 ≤ F(x)−F(Tx) and G(x)+∇f(Tx)−∇f(x) ∈ ∂F(Tx).
Iterating the 2/3-averaged T from any x₀ gives square-summable increments
and convergence to **some** solution (`proximalGradient_tendsto`).
[GradientMapping](../OptimlibTest/GradientMapping.lean) has
(2⁻ᵏ,1) → (0,1), not (0,0), for f(u,v)=u²/2, g=0.

### Growth and error bounds

On F ≤ c, use the [model](../Optimlib/Algorithm/ProximalPL.lean)
`mₓ(z) = f(x)+⟪∇f(x),z−x⟫+‖z−x‖²/(2t)+g(z)`.
Model PL requires D = 2(F(x)−mₓ(Tx))/t ≥ 2μe(x).
For F(x₀) ≤ c and 0 < tμ ≤ 1,
`HasProximalPLOn.proximalGradient_gap_le` gives e(xₖ) ≤ qᵏe(x₀),
q = 1−tμ. Although D ≥ r², replacing D by r² fails near zero
for [g(x)=∣x∣](../OptimlibTest/ProximalPL.lean), f=0, t=1.

- [Quadratic growth](../Optimlib/Algorithm/ProximalErrorBound.lean)
  e ≥ αd²/2 (α > 0) gives μ = min(1,αt/2)/(2t).
  Conversely, `HasProximalPLOn.compositeQuadraticGrowth` gives α = (1−√q)²/t.
- The [Luo–Tseng (1993)](https://doi.org/10.1007/BF02096261) variant
  `HasLuoTsengErrorBound` uses the scaled residual: d ≤ κr for F ≤ c,
  r ≤ η.
  Growth gives κ = t+2/α. Conversely, for κ,η > 0 the bound gives
  α = t/κ² on F ≤ min(c,min F+tη²/2). Near one solution the same
  constants relate `HasLocalQuadraticGrowth` to `MetricSubregularAt` for G.
  [ProximalErrorBound](../OptimlibTest/ProximalErrorBound.lean) shows
  ∣x∣ admits no common κ across levels with t=η=1.

### Polyhedral growth

For F(x) = h(Bx)+g(x), the [Hoffman argument](optimization-foundations.md#linear-error-bounds)
gives `IsPolyhedralFunction.exists_compositeQuadraticGrowth`. On
F ≤ c with R = c−min F ≥ 0 one can take α = 2/[K²(√(2/μ)+√R)²].
The level matters: absolute value admits no global positive α.
Without polyhedral g, even local growth can fail for g(x)=x⁴ and B=0.

If ∇h is Lₕ-Lipschitz and 0 < t with tLₕ‖B‖² ≤ 1, start in that sublevel.
[polyhedral_proximalGradient_rate](../Optimlib/Algorithm/PolyhedralConvergence.lean)
gives eₖ ≤ qᵏe₀ and dₖ ≤ √(2e₀/α)(√q)ᵏ, q = 1−min(1,αt/2)/2.
No injectivity or strict complementarity is needed. For Lasso the sign
vectors give a finite maximum and μ=Lₕ=1. For Elastic Net with γ>0,
`elasticNet_proximalGradient_rate` instead uses α=γ and bounds distance
to the unique solution. `polyhedral_restart_bounds` supplies both the
fixed restart threshold and the adaptive bound with κ=t+2/α.
[PolyhedralConvergence](../OptimlibTest/PolyhedralConvergence.lean)
counts rejected trials as well as accepted blocks.

### Inexact steps

Require (xᵢ−xᵢ₊₁)/t−∇f(xᵢ) ∈ ∂εᵢg(xᵢ₊₁) for 0 ≤ i < N.
A [model value error](../OptimlibTest/InexactProximalGradient.lean)
is insufficient even for g=0. For N ≥ 1,
[inexactProximalGradient_average_le_infDist](../Optimlib/Algorithm/InexactProximalGradient.lean)
bounds e at the feasible **average of x₁ through x_N** by
`(d(x₀)²/(2t) + ∑ᵢ εᵢ)/N`. A constant error ε adds ε to the exact
average bound, not ε/N. For feasible x₀, 0 < tμ ≤ 1 and model PL at every input,
`HasProximalPLOn.inexact_gap_le` expands e(xᵢ₊₁) ≤ qe(xᵢ)+εᵢ into the
**last iterate** bound
`e(x_N) ≤ q^N e(x₀) + ∑ᵢ εᵢ q^(N−1−i)`.

### Restart

Unlike the original FISTA recurrence of [Beck–Teboulle (2009)](https://doi.org/10.1137/080716542),
[acceleratedExtrapolate](../Optimlib/Algorithm/AcceleratedGradient.lean)
uses zero initial momentum then (i−1)/(i+2) for i ≥ 1.
[Objectives can increase](../OptimlibTest/AcceleratedGradient.lean).
[Fixed restart](../Optimlib/Algorithm/RestartedFISTA.lean) resets momentum
and keeps the better endpoint. With growth α on F ≤ c and F(x₀) ≤ c,
`HasCompositeQuadraticGrowth.restartedFISTA_gap_le` bounds e after k blocks
of m ≥ 1 steps by `[4/(αt(m+1)²)]^k e(x₀)`.
[RestartedFISTA](../OptimlibTest/RestartedFISTA.lean) checks halving at
α=2, t=1/4, m=3.

[AdaptiveRestart](../Optimlib/Algorithm/AdaptiveRestart.lean) starts feasible
with length m ≥ 1. Stop at r=0. Keep trial z and length ℓ iff
F(z) ≤ F(x) and r(z) ≤ r(x)/2. Otherwise retry from x, doubling ℓ
instead of halving a growth estimate as in
[Fercoq–Qu (2019)](https://doi.org/10.1093/imanum/drz007).
For analysis assume d ≤ κr at every block start (κ>0).
Luo–Tseng suffices if F(x₀)≤c and r(x₀)≤η. Then
r(z) ≤ 2κr(x)/(t(ℓ+1)), so t(ℓ+1) ≥ 4κ guarantees acceptance.

After a acceptances and b rejections, ℓ=m·2ᵇ, r ≤ r₀/2ᵃ, d ≤ κr₀/2ᵃ,
where r₀=r(x₀). For a ≥ 1, `e ≤ 2(κr₀/2^(a−1))²/(t(m+1)²)`.
For ε > 0 take the least integers R,N ≥ 0 with t(m·2ᴿ+1) ≥ 4κ and
r₀/2ᴺ ≤ ε. Then b ≤ R. `AdaptiveRestart.complexity` gives N acceptances
or earlier termination within N+R trials: at most (N+1)m·2ᴿ−m iterations
including failures, plus 1+N+R residual evaluations.
[AdaptiveRestart](../OptimlibTest/AdaptiveRestart.lean)
checks f(x)=x², g=0, x₀=m=1, t=1/6. The rule rejects 2/3 despite the
decrease and accepts 4/9 after a retry. The two trials cost three iterations
and three residual evaluations.

## Singular value thresholding

For a real rectangular matrix X use the Frobenius inner product, including
when X represents a linear operator. Let Sθ replace each positive singular
value σ by max(σ−θ,0). For θ ≥ 0, `ThinSVD.thresholdSVD` keeps only σ > θ.
[Singular value thresholding](../Optimlib/Algorithm/SingularValueThresholding.lean)
proves that the result is independent of the choice of singular vectors.
Its rank counts the surviving columns, including multiplicity.
For t, λ > 0, `prox_nuclearPenalty` gives S(tλ) as the proximal map of
λ times the nuclear norm. This is the shrinkage operator of Cai, Candès
and Shen (2010), not their full iteration. [Tests](../OptimlibTest/SingularValueThresholding.lean)
cover a repeated value at the threshold, a change of basis, transposition,
empty matrices and scalar soft thresholding.

By Moreau decomposition,
[metricProjection_operatorNormBall](../Optimlib/Algorithm/OperatorNormProjection.lean)
gives X−Sθ(X) as the closest matrix in **Frobenius distance** with
operator norm at most θ. This clips singular values at θ, rather than
scaling the entire matrix. At θ=2, [diag(3,1)](../OptimlibTest/OperatorNormProjection.lean)
projects to diag(2,1); at θ=0 the projection is zero.

### Matrix completion

For observed entries Ω, [observationMask](../Optimlib/Convex/ObservationMask.lean)
is the self-adjoint projection PΩ that zeros unobserved entries. Minimize
‖PΩ(X−D)‖²/2 + λ‖X‖∗ for λ > 0. The loss gradient PΩ(X−D) is 1-Lipschitz
even for an empty mask. From any X₀ take 0 < t ≤ 1 and set
Xₖ₊₁ = S(tλ)(Xₖ−tPΩ(Xₖ−D)). At t=1, `matrixCompletionStep_one` fills
missing entries from the current X and then shrinks, as in Soft-Impute
(Mazumder, Hastie and Tibshirani, 2010), here at fixed λ.

[MatrixCompletion](../Optimlib/Algorithm/MatrixCompletion.lean) proves
existence, convergence to some minimizer and objective error at most
‖X₀−P‖²/(2tk) for every minimizer P and k ≥ 1. At the **actual limit** P,
`matrixCompletion_identifies_rank` gives eventual rank equality if
−PΩ(P−D) = λUV* + W, where U,V are the thin singular frames of P,
U*W=0, WV=0 and ‖W‖op < λ. This does not fix the singular vectors.
See [the threshold equality failure](../OptimlibTest/RankIdentification.lean).
With only the two diagonal entries 2 observed and λ=1,
[both the identity and the all-ones matrix](../OptimlibTest/MatrixCompletion.lean)
minimize the objective. With full observation the unit step solves it.
Neither statement identifies an unknown matrix from incomplete data.

## Attouch convergence

If all the proximal maps converge, do the objectives converge? Not without
a value to fix the additive constant. For proper lower semicontinuous convex
functions on a finite-dimensional real inner product space, the following
conditions are equivalent. Fix any t > 0.

1. The functions Fₙ epi-converge to f.
2. The graphs of ∂Fₙ converge to the graph of ∂f and
   `HasSubdiffValueAnchor F f` holds. This means that one sequence of graph
   points (xₙ,uₙ) tends to a graph point (x,u) with Fₙ(xₙ) → f(x).
3. For every center z, proxₜ Fₙ(z) → proxₜ f(z), and for **one** center the
   Moreau envelope values converge at the same step t.

See [Attouch's theorem](../Optimlib/Variational/Attouch.lean),
`epiConverges_iff_graphConverges_convexSubdiff` and
`epiConverges_iff_tendsto_prox`. This finite-dimensional version of
Rockafellar and Wets, *Variational Analysis* (1998), Theorem 12.35,
uses sequences. It does not require pointwise convergence of Fₙ, even at a
finite boundary point with an empty subdifferential.

Without a value anchor, `graphConverges_convexSubdiff_iff_tendsto_prox`
relates graph convergence to pointwise convergence of the prox alone.
Convergence at one fixed positive step implies it at every positive step.

[Proximal stability](../Optimlib/Variational/AttouchProx.lean) separates two
uses of boundedness:

- `EpiConverges.tendsto_prox_moreauEnvelope` allows zₙ → z. Adding the
  positive quadratic term gives eventually bounded sublevels, even for an
  affine objective. The prox points, the envelopes and the original values
  at the prox points converge. For any fixed positive step,
  [value normalization](../Optimlib/Variational/AttouchValue.lean) gives
  uniform convergence on compact sets of the prox, the envelope and its
  gradient.
- For **unregularized** minima, `EpiConverges.minimizer_stability` uses
  `EventuallyLevelBounded` and an eventual choice of minimizers. The minimum
  values converge and each cluster point minimizes f. A unique limiting
  minimizer gives convergence of the chosen points.

[Attouch tests](../OptimlibTest/Attouch.lean) use a moving singleton, center 3
and t = 2. They also check two failures: Fₙ = f + 1 preserves every prox but
not the anchor; Fₙ(x) = (x/(n+1) − 1)² epi-converges to 1 while its minimum
is 0 at x = n+1.

## Finite identification

For a **fixed** function g, identification means that all sufficiently late
iterates belong to a specified set M. It does not bound the first such index.
The convex results below use the geometric conditions of Lewis (2002),
*Active Sets, Nonsmoothness, and Sensitivity*, and Hare and Lewis (2004),
*Identifying Active Constraints via Partial Smoothness and Prox-Regularity*.
They use convex subgradients, not the full nonconvex theory.

[Partial smoothness](../Optimlib/Variational/PartialSmoothness.lean)
`IsPartlySmoothAt g M p` requires a local C² chart at p, a finite C² restriction,
inner and outer continuity of ∂g along M, and equality of the normal space
with the span of subgradient differences. `IsPartlySmoothAt.identifies` proves
eventual membership from zₖ → p, uₖ → u, uₖ ∈ ∂g(zₖ) eventually and
**u ∈ ri ∂g(p)**. [Chart tests](../OptimlibTest/PartialSmoothness.lean)
include a parabola, a point and a full-dimensional set.

- For [proximal gradient](../Optimlib/Algorithm/ProximalIdentification.lean),
  use a fixed positive step t and a Lipschitz gradient. If xₖ → p,
  the subgradient Gₜ(xₖ) − ∇f(xₖ) at **xₖ₊₁** tends to −∇f(p).
  `proximalGradient_tendsto_identifies` obtains the limit under the
  [convex convergence assumptions](#proximal-gradient-and-restart) and tests
  nondegeneracy at that limit. In the [boundary example](../OptimlibTest/ProximalIdentification.lean),
  f(x) = (x−1)²/2 and g(x) = |x|. With x₀ > 0 and 0 < t < 1 the iterates
  (1−t)ᵏx₀ never equal zero.
- For a [moving kink](../OptimlibTest/MovingKink.lean), gₙ(x) = |x−1/(n+1)|,
  all three Attouch conditions hold. The points zₙ = 1/(n+1) have zero
  subgradients but never enter the limiting set {0}.

### What becomes constant?

| Model | Sufficient condition and conclusion | Replay |
| --- | --- | --- |
| [Lasso](../Optimlib/Variational/LassoIdentification.lean), λ > 0 | At the limit p require absolute correlation strictly below λ on each zero coordinate. `lasso_identifies` fixes the entire sign pattern, hence the support. Unlike Gap Safe, this is an eventual result, not a deletion rule for the current point. | [Signs and support](../OptimlibTest/LassoIdentification.lean) · [screening and rates](../Examples/Lasso.lean) |
| [Polyhedral indicator](../Optimlib/Variational/PolyhedralIdentification.lean) | For C = {x : Bx ≤ d, Ax = b}, require −∇f(p) ∈ ri N_C(p). `Mixed.proximalGradient_identifies` gives membership in the relative interior of the minimal face, equality of minimal faces and equality of the tight inequality indices. Multipliers need not be unique. | [Redundant rows and lower dimension](../OptimlibTest/PolyhedralIdentification.lean) |
| [Nuclear penalty](../Optimlib/Algorithm/RankIdentification.lean), λ > 0 | Given convergence to P, `proximalGradient_identifies_rank` uses −∇f(P) = λUV* + W, U*W = 0, WV = 0 and ‖W‖op < λ. It fixes rank, not singular vectors. | [Rectangular 2 × 3 example](../OptimlibTest/RankIdentification.lean): at equality, rank-one iterates converge to zero without a rank change. |

Real rectangular matrices use [Frobenius coordinates](../Optimlib/Analysis/Frobenius.lean)
and [thin SVD](../Optimlib/Convex/ThinSVD.lean) P = UΣV* with positive
singular values only. [Nuclear norm](../Optimlib/Convex/NuclearNorm.lean)
is their sum and the dual of the operator norm. For the
[subdifferential](../Optimlib/Convex/NuclearSubdiff.lean) use ≤ instead of <
in the table. The strict test characterizes the relative interior.
Replay [coordinates](../OptimlibTest/Frobenius.lean),
[zero and repeated singular values](../OptimlibTest/ThinSVD.lean),
[duality](../OptimlibTest/NuclearNorm.lean) and
[complementary blocks](../OptimlibTest/NuclearSubdiff.lean).

The [fixed-rank chart](../Optimlib/Variational/FixedRank.lean) has tangent
directions T with T(ker P) contained in the range of P.
The [positive square root](../Optimlib/Analysis/OperatorSquareRoot.lean) and
[polar factor](../Optimlib/Analysis/OperatorPolar.lean) give
[restricted smoothness](../Optimlib/Variational/NuclearSmoothness.lean)
without differentiating individual singular vectors. The
[polar test](../OptimlibTest/OperatorPolar.lean) shows a discontinuity at
a change of rank.

### Rates after identification

Let F = f + g with f convex and differentiable, ∇f L-Lipschitz, and g proper,
closed and convex. Take a proximal gradient orbit with t > 0 and Lt ≤ 1.
Suppose xₖ tends to a minimizer p, eventually stays in M, and
F(x) − F(p) ≥ α‖x − p‖²/2 on nearby feasible
points of M for α > 0. Then
[`proximalGradient_identified_rate`](../Optimlib/Algorithm/IdentifiedConvergence.lean)
gives some N ≥ 1 such that for every n ≥ 0, with q = 1/(1+αt/4) and
`δ = F(x_N) − F(p)`,

- `F(x_{N+n}) − F(p) ≤ qⁿδ`;
- `‖x_{N+n} − p‖ ≤ (√q)ⁿ√(2δ/α)`.

A [positive definite Hessian in local coordinates](../Optimlib/Analysis/RestrictedGrowth.lean)
suffices when the restricted objective is C² and locally finite at the
minimum. The [curved example](../OptimlibTest/RestrictedGrowth.lean)
restricts a linear height function to a parabola. For Lasso, independence
of the active columns suffices. The proof uses growth and descent rather than a spectral rate for a linearized
iteration. Compare Liang, Fadili and Peyré (2017), *Activity Identification
and Local Linear Convergence of Forward–Backward-type Methods*.
[Rate tests](../OptimlibTest/IdentifiedConvergence.lean) include the
proximal iteration for x⁴: identification alone gives no geometric rate.
