# Optimization foundations: hypotheses and limits

The results below use `import Optimlib`. Names are relative to `Optimlib`.
Run `lake build` first, then `lake env lean` with any linked test or example
path, for example `lake env lean Examples/BauschkeCombettes2017.lean`.
The examples are applications of the cited results, not transcriptions of the
sources.

## Monotone operators and splitting

[Bauschke and Combettes (2017)](https://link.springer.com/book/10.1007/978-3-319-48311-5)
treat Hilbert-space fixed points and splitting. **Norm convergence of an entire
orbit** below uses finite dimension. Firm nonexpansiveness, the step estimates
and the Minty correspondence do not require finite dimension.

| Result | Assumptions and conclusion | Replay and boundary case |
| --- | --- | --- |
| [Averaged maps](../Optimlib/Analysis/Averaged.lean) | For `0 < α < 1` and a fixed point `p`, `IsAveraged.last_increment_sq_le` bounds the squared last increment by `α ‖x − p‖² / ((1 − α) n)` for `n > 0`. `IsAveraged.exists_tendsto_iterate` gives convergence to some fixed point. | [Averaged](../OptimlibTest/Averaged.lean): negation has a fixed point but oscillates; translation is averaged but has no fixed point. |
| [Minty correspondence](../Optimlib/Variational/MaximalMonotone.lean) · [Bauschke, Moffat and Wang](https://arxiv.org/abs/1101.4688) | For positive `t`, `mintyEquiv` pairs maximal monotone graphs with firmly nonexpansive maps. The hard direction uses [one-point extension](../Optimlib/Analysis/OnePointExtension.lean) with constant one. `isMaximalMonotoneGraph_convexSubdiff` uses proper lower semicontinuous convex functions in finite dimension. | [MaximalMonotone](../OptimlibTest/MaximalMonotone.lean): monotonicity cannot be omitted. A one-pair graph can have an empty resolvent value. [Extension tests](../OptimlibTest/OnePointExtension.lean) include an expanding pair. |
| [Moreau envelope](../Optimlib/Algorithm/MoreauEnvelope.lean) · [Parikh and Boyd (2014), §3](https://stanford.edu/~boyd/papers/prox_algs.html) | For the same functions and `t > 0`, `prox_add_smul_prox_fenchelConjugate` uses reciprocal scale and input `x/t` for the [conjugate](../Optimlib/Convex/ConjugateClosed.lean). `hasGradientAt_moreauEnvelope` gives `(x − prox f t x)/t`, with Lipschitz bound `1/t`. For a closed convex set the envelope of its indicator is the squared distance divided by `2t`. | [MoreauEnvelope](../OptimlibTest/MoreauEnvelope.lean): both Huber thresholds, the polar sign and an open ray where inverse subgradient recovery fails. |
| [Douglas–Rachford](../Optimlib/Algorithm/DouglasRachford.lean) | `IsMaximalMonotoneGraph.douglasRachford_tendsto` assumes a zero of the sum. The first resolvent, applied to the limiting state, gives a solution. `douglasRachford_prox_tendsto` takes a subgradient split rather than an ambient continuity assumption. | [Quadratic plus linear](../Examples/BauschkeCombettes2017.lean): from zero the state tends to 2 and the shadow to 1. [Parallel lines](../OptimlibTest/DouglasRachford.lean) give unbounded drift. |
| [ADMM dual iteration](../Optimlib/Algorithm/ADMMSplitting.lean) · [Eckstein and Bertsekas (1992)](https://doi.org/10.1007/BF01581204) | For an exact orbit and a saddle point, `ADMMProblem.IsOrbit.tendsto_dual` gives convergence of the unscaled multiplier. The dual state is `y − ρ Bz`; the Douglas–Rachford recurrence starts **after the first step**. The block images converge. Injectivity suffices to recover convergence of the corresponding block. | [ADMMSplitting](../OptimlibTest/ADMMSplitting.lean): at penalty 1 the actual first state is 2/3, not the predicted 5/9. Zero residuals can coexist with oscillating primal blocks. |

## Linear error bounds

[Hoffman (1952), §2, p. 263](https://nvlpubs.nist.gov/nistpubs/jres/049/4/V49.N04.A05.pdf)
uses fixed coefficients, a consistent right-hand side and positively homogeneous
measurements. [Hoffman1952](../Examples/Hoffman1952.lean) specializes the library
result to the original hypotheses. The library only needs strict positivity of
the violation measurement on nonzero **nonnegative** residuals.

| Result | Assumptions and conclusion | Replay and boundary case |
| --- | --- | --- |
| [Mixed inequalities and equalities](../Optimlib/Variational/Hoffman.lean) | `Mixed.exists_hoffman B A` selects one positive constant **before** `d,b`. If `Bx ≤ d, Ax = b` is consistent, a feasible repair has distance at most this constant times `‖(Bx − d)⁺‖ + ‖Ax − b‖`. `Mixed.exists_hoffman_infDist` gives the distance bound. `Mixed.exists_hoffman_rhs` also compares two consistent right-hand sides. | [Hoffman](../OptimlibTest/Hoffman.lean): the distance is `√5` with violation 2. Repeated rows and empty systems are allowed; inconsistent rows admit no repair. A coefficient tending to zero rules out a universal constant. |
| [Sharp LP bounds and exact penalties](../Optimlib/Problem/ExactPenalty.lean) · applications | With finite LP value, `exists_lp_infDist_le_gap` adds a cost row to bound distance to the optimal face. For a globally Lipschitz objective and a nonempty polyhedron, `Mixed.optimalValue_penalty` requires penalty weight at least `L H`. Equality of minimizer sets uses a strict inequality. | [ExactPenalty](../OptimlibTest/ExactPenalty.lean): at the threshold an infeasible minimizer can appear. No linear gap bound holds for the quadratic on the half-line. |
| [Most violated half-space](../Optimlib/Algorithm/HalfspaceCorrection.lean) · application | With at least one inequality and a consistent system, `Mixed.exists_halfspaceCorrection_rate` gives one geometric bound for **squared distance to the set**, not distance to a prescribed feasible point. Ties are allowed. | [HalfspaceCorrection](../OptimlibTest/HalfspaceCorrection.lean): from `(−2,−1)` the orthant example takes two steps. Always choosing a fixed row can stall. |

## Convex functions and sets

See the [convex analysis guide](convex-analysis.md) for the full topic index,
including the distinction between relative and ordinary interior, the
subdifferential rules for maxima and suprema, and the duality between
strong convexity and smoothness.

For [inexact proximal steps](convex-analysis.md#inexact-steps-and-exact-subgradients),
the bound is on the average of the **outputs**. For nonsmooth
[mirror descent](convex-analysis.md#mirror-descent), it is on the average
of the **input points**. For [accelerated smoothing](convex-analysis.md#smoothing-a-maximum),
the last-iterate bound uses a minimizer of the smoothed problem.
See [marginal values and sensitivity](convex-analysis.md#marginal-values-and-sensitivity)
for the sign of a multiplier under a change in the right-hand side.

[Rockafellar, *Convex Analysis* (1970)](https://press.princeton.edu/books/ebook/9781400873173/convex-analysis-pdf)
uses extended values. `effectiveDomain` excludes `⊤`; properness also rules out
`⊥` and requires a nonempty domain. The recession cone of the empty set is the
whole space under the library's universal definition.

| Source | Result and assumptions | Replay and boundary case |
| --- | --- | --- |
| §§6, 23 | [Relative interior](../Optimlib/Convex/RelativeInterior.lean) commutes with linear images of convex sets in finite dimension. For proper convex functions, [convexSubdiff_add_comp_of_ri](../Optimlib/Convex/SubdiffRelative.lean) needs a relative-interior domain point mapped into the other relative interior. Neither closedness nor ambient continuity is required. | [SubdiffRelative](../OptimlibTest/SubdiffRelative.lean): a zero map into the endpoint of the domain of `−√x` breaks the chain rule. [Relative splitting](../OptimlibTest/IntegratedRelativeSplitting.lean) uses the sum rule on transverse axes: the state reaches `(t,0)` in one step and the shadow is zero. |
| §§8–9 | For a nonempty closed convex set, [isBounded_iff_recessionCone_eq_singleton](../Optimlib/Convex/Recession.lean) uses finite dimension. [isClosed_linear_image_of_recessionCone](../Optimlib/Convex/ClosedLinearImage.lean) needs reversibility of recession directions in the kernel. Under this condition `recessionCone_linear_image` also gives equality of recession cones. | [Recession](../OptimlibTest/Recession.lean): an exponential epigraph has a nonclosed projection. Even a closed image can have more recession directions than the image of the recession cone. |
| §§8, 13 | For a proper closed convex function, [recessionFunction_eq_supportFunction](../Optimlib/Convex/RecessionFunction.lean) identifies the recession function with support of the conjugate domain. Positivity off zero implies bounded sublevels and attainment in finite dimension. | [RecessionFunction](../OptimlibTest/RecessionFunction.lean): one feasible unit step need not have finite asymptotic cost. An empty sublevel cannot certify growth. |
| §§5, 9, 16 | [fenchelConjugate_infimalConvolution](../Optimlib/Convex/InfimalConvolution.lean) requires proper terms, not attainment. For proper closed convex terms in finite dimension, strict positivity of the sum of recession costs in opposite nonzero directions gives an exact split at every finite value. | [InfimalConvolution](../OptimlibTest/InfimalConvolution.lean): the exponential convolved with zero has constant value zero but no minimizing decomposition. [Rockafellar1970](../Examples/Rockafellar1970.lean) computes distance to an interval, its conjugate and its endpoint subgradient. |
| §19 | [IsPolyhedralSet](../Optimlib/Convex/Polyhedron.lean) uses finitely many continuous linear inequalities. [IsPolyhedralSet.image](../Optimlib/Convex/PolyhedralImage.lean) uses finite-dimensional elimination, without the reversible-kernel condition. | [Polyhedron](../OptimlibTest/Polyhedron.lean): triangle projection, a half-strip with a one-sided kernel direction, and an inconsistent system. |
| §19 | In finite dimension a proper [polyhedral function](../Optimlib/Convex/PolyhedralFunction.lean) is a finite maximum of affine functions on a polyhedral domain and has a polyhedral conjugate. [IsPolyhedralFunction.convexSubdiff_graph](../Optimlib/Convex/PolyhedralGraph.lean) gives a **finite union** of polyhedra. | [PolyhedralFunction](../OptimlibTest/PolyhedralFunction.lean): the graph for absolute value has three pieces. The midpoint of two graph points need not be in the graph. |
| §24, Theorem 24.8 | [rockafellarPotential](../Optimlib/Variational/CyclicMonotone.lean) constructs a proper closed convex function whose subgradient graph contains the cyclically monotone graph. In finite dimension [maximal cyclic monotonicity](../Optimlib/Variational/MaximalCyclic.lean) characterizes equality with such a graph. | [CyclicMonotone](../OptimlibTest/CyclicMonotone.lean): a quarter-turn is monotone, but a triangular cycle has gain 1. |

## Variational analysis

[Rockafellar and Wets, *Variational Analysis*](https://sites.math.washington.edu/~rtr/papers/rtr169-VarAnalysis-RockWets.pdf)
distinguish convergence of sets, functions and minimizers. In particular, epi
convergence permits a **moving recovery point**. It does not prevent minimizers
from escaping to infinity.

| Source | Public result and scope | Replay and boundary case |
| --- | --- | --- |
| Chapters 4–6 | [PKConverges](../Optimlib/Variational/SetLimit.lean) uses subsequences for the outer limit and eventual selections for the inner limit. [GraphConverges.inverse](../Optimlib/Variational/GraphLimit.lean) exchanges input and output. [Limiting normals](../Optimlib/Variational/NormalLimit.lean) require a feasible base point. | [SetLimit](../OptimlibTest/SetLimit.lean): vertical limiting graph, alternating sets and escaping fibers. [NormalLimit](../OptimlibTest/NormalLimit.lean): new normals on the truncating sphere. |
| [Theorem 7.33](https://sites.math.washington.edu/~rtr/papers/rtr169-VarAnalysis-RockWets.pdf#page=274) | [EpiConverges.minimization](../Optimlib/Variational/EpiMinimizers.lean) assumes proper lower semicontinuous objectives and limit on a proper metric space, [epi convergence](../Optimlib/Variational/EpiConvergence.lean) and an eventual common bound at **each** sublevel. Values converge to a finite minimum. The limit solution set and eventually the approximating ones are nonempty and compact. The latter are eventually uniformly bounded. | [EpiConvergence](../OptimlibTest/EpiConvergence.lean): the outer limit of minimizers can be a strict subset of the limit solution set. A moving well breaks value convergence without the sublevel bound. |
| Chapters 8 and 10 | At a finite point, [regular and limiting subgradients](../Optimlib/Variational/NonconvexSubdiff.lean) coincide for proper convex functions. In finite dimension the [intersection rule](../Optimlib/Variational/NormalIntersection.lean) gives [limitingSubdiff_add_subset](../Optimlib/Variational/SubdiffCalculus.lean) for proper lower semicontinuous terms with no nonzero opposing horizon subgradients. | [NonconvexSubdiff](../OptimlibTest/NonconvexSubdiff.lean): the limiting slopes of negative absolute value at zero are just the endpoints. [SubdiffCalculus](../OptimlibTest/SubdiffCalculus.lean): strict inclusion, and failure without the qualification. |
| [Theorem 9.40](https://sites.math.washington.edu/~rtr/papers/rtr169-VarAnalysis-RockWets.pdf#page=387) | At a graph point in finite dimension, **local** closedness suffices. [aubinAt_iff_limitingCoderivative_zero](../Optimlib/Variational/AubinCriterion.lean) tests whether the coderivative at zero is exactly the zero singleton. The infimum of admissible constants equals the [coderivative norm](../Optimlib/Variational/AubinNormal.lean), including infinity. [Metric regularity](../Optimlib/Variational/MetricRegularity.lean) corresponds to the inverse map's Aubin property. | [MetricRegularity](../OptimlibTest/MetricRegularity.lean): the zero-direction test can fail to imply the Aubin property on a graph that is not locally closed. Absolute value is subregular at zero but not regular there. |
| Chapter 13 | [secondSubderivative](../Optimlib/Variational/SecondSubderivative.lean) uses the joint lower limit of the quotient with denominator `t²/2`. Twice epi differentiability requires recovery for **every** prescribed positive null sequence. | [SecondSubderivative](../OptimlibTest/SecondSubderivative.lean): for `abs x + x²` at zero with slope one, the result is `2w²` on the nonnegative ray and infinity elsewhere. An ordinary joint limit need not exist. |

[VariationalBridges](../OptimlibTest/VariationalBridges.lean) derives fixed-output
subregularity from Hoffman and an exact convex sum rule from relative interiors.
[RockafellarWets1998](../Examples/RockafellarWets1998.lean) applies Theorems 7.33
and 9.40 to a [moving bound](../Optimlib/Problem/ParametricQuadratic.lean), in the
spirit of [Bonnans and Shapiro, Chapter 4](https://link.springer.com/book/10.1007/978-1-4612-1394-9).
For `min x²` subject to `x ≥ p`, the response `max p 0` has modulus one but no
derivative at zero. For converging parameters and nonnegative errors tending to
zero, [approximate solutions](../OptimlibTest/IntegratedParametricVI.lean) converge
to that response. The projection iteration instead keeps the parameter fixed.

## Variational inequalities and complementarity

[Facchinei and Pang, Volume I](https://link.springer.com/book/10.1007/b97543)
and [Volume II](https://link.springer.com/book/10.1007/b97544) motivate the
existence, residual and projection results. The last two rows distinguish
last-iterate convergence from [Nemirovski's averaged bound](https://www2.isye.gatech.edu/~nemirovs/SIOPT_MP_2004.pdf).
The estimates here use Euclidean geometry.

| Result | Assumptions and conclusion | Replay and boundary case |
| --- | --- | --- |
| [Sperner](../Optimlib/Analysis/Sperner.lean) and [Brouwer](../Optimlib/Analysis/Brouwer.lean) | `Kuhn.odd_fullCells` counts fully labelled cells for positive mesh denominator. A shrinking cluster gives `exists_fixedPoint_compact_convex` in finite dimension. [exists_isVISolution_compact_convex](../Optimlib/Variational/VIExistence.lean) needs a continuous field on a nonempty compact convex set, not monotonicity or full dimension. | [Sperner](../OptimlibTest/Sperner.lean) checks adjacent cells and invalid labels. [VIExistence](../OptimlibTest/VIExistence.lean) includes three solutions and a discontinuous field with none. |
| [Natural residual](../Optimlib/Variational/NaturalResidual.lean) | For a nonempty closed convex set and positive step, `naturalResidual_eq_zero_iff` tests a VI solution even from an infeasible input. For strong monotonicity `μ > 0`, Lipschitz bound `L ≥ μ` and `0 < t < 2μ/L²`, [exists_viStep_tendsto](../Optimlib/Variational/StrongVI.lean) proves geometric convergence. | [VIResidual](../OptimlibTest/VIResidual.lean): zero step, zero contraction factor, sharp lower bound and a monotone cubic without a linear residual bound. |
| [P-matrices](../Optimlib/Complementarity/PMatrix.lean) | Positive principal minors characterize [uniqueness](../Optimlib/Complementarity/Linear.lean) for every right-hand side. [isPMatrix_iff_forall_existsUnique_lcp](../Optimlib/Complementarity/LCPExistence.lean) also proves existence. [IsLCPSolution.le_residual_bound](../Optimlib/Complementarity/LCPResidual.lean) applies globally. Without the P-matrix condition, the Hoffman estimate covers only cells containing a solution. | [LinearComplementarity](../OptimlibTest/LinearComplementarity.lean): a nonmonotone shear and scalar nonuniqueness. [LCPResidual](../OptimlibTest/LCPResidual.lean): on a cell without a solution the residual can stay one while the distance grows. |
| [Extragradient](../Optimlib/Algorithm/Extragradient.lean) | On a nonempty closed convex set in finite dimension, for a monotone Lipschitz field with a solution, feasible start, `t > 0` and `tL < 1`, `extragradient_tendsto` gives a common solution limit for both sequences. | [Extragradient](../OptimlibTest/Extragradient.lean): a rotation at half step contracts squared norms by `13/16`. At `tL = 1` a nonsolution can be stationary. |
| [Mirror-Prox](../Optimlib/Algorithm/MirrorProx.lean) | Two [Bregman steps](../Optimlib/Convex/Bregman.lean) share a center. With a monotone Lipschitz field on a convex domain, valid prox updates, `t > 0`, `tL ≤ σ` and initial divergence bounded by `Ω`, `mirrorProx_gap_le` bounds the weak gap of the average of `N > 0` predictions by `Ω/(Nt)`. | [MirrorProx](../OptimlibTest/MirrorProx.lean): equality at the threshold and a nonvanishing last gap. [EntropyMirrorProx](../OptimlibTest/EntropyMirrorProx.lean): comparison points may have zero mass in a coordinate, but centers must be positive. |

[Nemirovski2004](../Examples/Nemirovski2004.lean) uses the
[entropy update](../Optimlib/Algorithm/EntropyMirrorProx.lean) on two simplices.
For the game with diagonal entries 2 and 1, the uniform start has saddle gap
`1/2`. The first prediction is nonuniform. The gap of the averaged predictions is at most
`4 log(2)/N`. This particular game is an application, not a hypothesis of the method.

## Semismooth Newton methods

[GeneralizedJacobian](../Optimlib/Analysis/GeneralizedJacobian.lean) takes limits of
derivatives **at differentiability points** for `bJacobian`, then the convex hull
for `clarkeJacobian`. Local Lipschitz continuity in finite dimension gives
nonempty compact values and upper hemicontinuity. Continuity alone can leave
[both sets empty](../OptimlibTest/GeneralizedJacobian.lean).
[SemismoothAt](../Optimlib/Analysis/Semismooth.lean) requires local Lipschitz
continuity, right directional derivatives and an error of smaller order than
the displacement, uniformly over the Clarke matrices **at the displaced point**.
The strong version bounds the error by a constant times the squared displacement.

| Source and scope | Public result | Additional results and replay |
| --- | --- | --- |
| [Qi and Sun (1993)](https://doi.org/10.1007/BF01581275), as stated in their [survey, §2, Theorem 2.1](https://www.polyu.edu.hk/ama/profile/dfsun/files/qsreview1.pdf#page=3) | [SemismoothAt.semismoothNewton_local_clarkeJacobian](../Optimlib/Algorithm/SemismoothNewton.lean) gives local superlinear convergence at a root when every Clarke matrix there is invertible. Strong semismoothness gives a quadratic bound. | [semismoothNewton_local](../Optimlib/Algorithm/SemismoothNewtonFamily.lean) separates the matrix family, nonemptiness, local bounds, closed graph at the root and uniform remainder. [SemismoothNewton](../OptimlibTest/SemismoothNewton.lean) distinguishes the two Bouligand slopes of the absolute value from the singular Clarke choice. |
| [Chen, Chen and Tseng (2004), Proposition 7](https://math.ntnu.edu.tw/~jschen/Papers/socfunc-MP.pdf#page=21) | [semismooth_socSpectralMap_iff](../Optimlib/Cone/SecondOrder/SpectralSemismooth.lean) transfers global semismoothness both ways in finite dimension. For order `ρ > 0`, `semismoothOrder_socSpectralMap` transfers only to order `min(1,ρ)` in the forward direction. | The local equivalences test the two spectral values, including coincident values and the scalar ray. The forward estimate also works in arbitrary inner product spaces. [SpectralSemismooth](../OptimlibTest/SpectralSemismooth.lean) shows that preserving orders above one can fail. |
| [Sun and Sun (2002), Theorem 4.13 and Corollary 4.15](https://defengwebsite.github.io/files/SS_02.pdf#page=18) | [stronglySemismoothAt_spectralAbs and stronglySemismoothAt_psdProjection](../Optimlib/Cone/PositiveSemidefinite/ProjectionSemismooth.lean) apply to real symmetric matrices with the Frobenius norm. | The [absolute-value derivative](../Optimlib/Cone/PositiveSemidefinite/AbsDerivative.lean) follows from the squared identity and compression, without differentiating a choice of basis. [AbsDerivative](../OptimlibTest/AbsDerivative.lean) and [PSDSemismooth](../OptimlibTest/PSDSemismooth.lean) check repeated roots, crossing eigenvalues and the nonlinear kernel block. |

- `semismoothAt_iff_hadamard` uses positive steps and moving directions.
  [HasRightDerivative.exists_mem_clarkeJacobian](../Optimlib/Analysis/DirectionalJacobian.lean)
  represents each right derivative separately. One matrix need not work for all
  [directions](../OptimlibTest/DirectionalJacobian.lean). The
  [calculus](../Optimlib/Analysis/SemismoothCalculus.lean) handles linear combinations
  and smooth inner maps. A [continuously differentiable inner map](../OptimlibTest/Semismooth.lean)
  need not preserve a quadratic error without control of its derivative.
- [stronglySemismoothAt_socProjection](../Optimlib/Cone/SecondOrder/ProjectionSemismooth.lean)
  applies the scalar positive part. [bJacobian_socProjection](../Optimlib/Cone/SecondOrder/ProjectionJacobian.lean)
  gives two choices at a nonzero boundary and all attainable frames and weights
  at zero. The [six regions](../OptimlibTest/SOCSemismooth.lean) distinguish
  these limits from convex combinations.
- [Natural residuals](../Optimlib/Complementarity/SemismoothResidual.lean)
  and [cone KKT systems](../Optimlib/Optimality/SemismoothKKT.lean) use
  positive steps and an explicit family of linearizations. Require all
  selected models at the root to be invertible for the local rates. A
  [product of Jacobians](../OptimlibTest/SemismoothResidual.lean) need not
  give the exact Jacobian of a composition. Changing a single constraint
  can make a [boundary system singular](../OptimlibTest/SemismoothKKT.lean).

[SunSun2002](../Examples/SunSun2002.lean) applies these results to trace one
and diagonal costs 1 and 2. The projection input has eigenvalues 1 and −1;
the cross coefficient is `1/2`. The optimal value is 1. Equal costs instead
give a segment of optimal roots.
[IntegratedSplittingVI](../OptimlibTest/IntegratedSplittingVI.lean) solves
one SOC problem by splitting, extragradient and local Newton iteration. The
extragradient step is `1/4`. At step 1 the Newton model is `I + V`, where
[IsFirmlyNonexpansive.id_add_clarkeJacobian](../Optimlib/Algorithm/FirmJacobian.lean)
bounds its inverse norm by 1.

## Facial reduction

[Borwein and Wolkowicz (1981)](https://doi.org/10.1017/S1446788700017250)
and [Drusvyatskiy and Wolkowicz (2017)](https://arxiv.org/abs/1706.03705)
motivate the reduction to a minimal face. The results here concern linear
conic constraints in finite dimension. Strict feasibility after reduction
is relative to the span of the current face.

| Result | Assumptions and conclusion | Replay and boundary case |
| --- | --- | --- |
| [exists_facialChain](../Optimlib/Duality/FacialReduction.lean) | For a feasible system each certified cut preserves feasibility and strictly lowers the span dimension. A terminal chain reaches the [minimal face](../Optimlib/Cone/Face.lean). | [FacialReduction](../OptimlibTest/FacialReduction.lean): a redundant multiplier need not give a proper cut. |
| [reduced_dual_attainment](../Optimlib/Duality/ReducedConic.lean) | At a terminal face with a finite optimal value the reduced dual attains that value. A reduced multiplier certifies the original dual only if its slack belongs to the original positive dual. | [ReducedConic](../OptimlibTest/ReducedConic.lean): strict dual inclusion, redundant equations and an unbounded ray. |
| [IsConeFace.exists_psdLift](../Optimlib/Cone/PositiveSemidefinite/Face.lean) | A nonempty PSD face is the image of a PSD cone of equal or lower dimension by an orthonormal lift, with [compression](../Optimlib/Cone/PositiveSemidefinite/FaceMap.lean) as inverse on the face. | [PSDFace](../OptimlibTest/PSDFace.lean): a feasible system that needs two successive cuts. |

[DrusvyatskiyWolkowicz2017](../Examples/DrusvyatskiyWolkowicz2017.lean)
constructs a singular SDP with value `−2`, zero gap and **no original dual
maximizer**. Changing the last right-hand side from 0 to `s²`, for `s > 0`,
changes the value by `−4s`, ruling out local Lipschitz continuity.
[ReducedSDPPath](../OptimlibTest/ReducedSDPPath.lean) starts at the identity
in the compressed trace-two problem. Weight `1/16` passes the decrement test;
weight 1 fails. The lifted iterates are primal feasible. The vanishing gap
bound is for the **reduced** dual.

## Numerical optimization

[Nocedal and Wright (2006), second edition](https://users.iems.northwestern.edu/~nocedal/book/toc.html)
organize the following methods by chapter. The estimates are exact-arithmetic
results. A step certificate is not a convergence theorem for a complete solver.

| Chapters and method | Public theorem and conditions | Replay and boundary case |
| --- | --- | --- |
| 3, 6: line search and curvature | [exists_strongWolfe](../Optimlib/Algorithm/Wolfe.lean) needs differentiability along a lower-bounded ray, strict descent and `0 < c₁ < c₂ < 1`. With Lipschitz gradient and a lower bound, `zoutendijk_summable` controls the squared directional components. | [Wolfe](../OptimlibTest/Wolfe.lean): an Armijo step can fail curvature. Vanishing components alone do not imply a vanishing gradient. |
| 6: quasi-Newton updates | [bfgs_of_wolfe](../Optimlib/Algorithm/QuasiNewton.lean) uses weak curvature and endpoint gradients to preserve positive definiteness. `inverseDFP_spec` uses the reverse secant equation. `sr1_guarded` preserves symmetry from a symmetric input. | [QuasiNewton](../OptimlibTest/QuasiNewton.lean): guarded SR1 can be indefinite; a skipped update can miss the secant. |
| 4: trust regions | [cauchy_decrease](../Optimlib/Algorithm/TrustRegion.lean) bounds predicted improvement for a nonzero gradient and positive radius. The acceptance test also needs positive predicted decrease and a sufficiently accurate model. | [TrustRegion](../OptimlibTest/TrustRegion.lean): negative curvature takes the boundary; an oversized step can fail. |
| 5: linear conjugate gradients | [cg_terminates](../Optimlib/Algorithm/LinearCG.lean) solves a symmetric positive definite system in at most `n` steps in dimension `n`. | [LinearCG](../OptimlibTest/LinearCG.lean): an indefinite but solvable system with zero denominator. |
| 7: inexact Newton | [inexactNewton_error](../Optimlib/Algorithm/InexactNewton.lean) controls the new error by `M(Le + Kη)e` for error `e`, forcing factor `η`, derivative Lipschitz bound `L`, norm bound `K` and inverse bound `M`. In the local convergence ball, uniformly small forcing that tends to zero gives superlinear convergence. | [InexactNewton](../OptimlibTest/InexactNewton.lean): a fixed relative error can give only a linear rate. |
| 16: active sets | [blockingStep_maximal](../Optimlib/Algorithm/ActiveSetQP.lean) takes the largest feasible fraction of a step. For positive definite Hessian and independent working rows, `workingSet_zero_step` gives optimality if active inequality multipliers are nonnegative. | [ActiveSetQP](../OptimlibTest/ActiveSetQP.lean): an omitted tight constraint can block all progress, including after deletion. |
| 17: penalties and multipliers | [penalty_cluster_minimizer](../Optimlib/Algorithm/QuadraticPenalty.lean) uses exact solves, continuous data, a lower bound, feasibility and diverging positive weights. [multiplier_descent](../Optimlib/Algorithm/AugmentedLagrangian.lean) uses convexity, affine equalities, an exact solve and a KKT pair. | [QuadraticPenalty](../OptimlibTest/QuadraticPenalty.lean) and [AugmentedLagrangian](../OptimlibTest/AugmentedLagrangian.lean): finite penalties, multiplier signs and nonunique primal solutions. |
| 18: sequential quadratic programming | [sqp_zero_iff_kkt](../Optimlib/Algorithm/SequentialQuadratic.lean) identifies zero-step certificates. `sqp_eq_newton` uses twice continuously differentiable equality data, a surjective constraint derivative and positivity of the Lagrangian Hessian on its kernel. | [SequentialQuadratic](../OptimlibTest/SequentialQuadratic.lean): a full nonlinear step can leave a residual of `9/16`; a certificate need not minimize an indefinite model. |

[NocedalWright2006](../Examples/NocedalWright2006.lean) compares conjugate
gradients with BFGS initialized at the identity. Both use step lengths `1/2`
and `2/3` and reach `(1,1/3)`. This is a two-dimensional calculation, not an
equivalence for arbitrary starts or line searches.

## Polyhedra and integer optima

[Schrijver (1986), chapters 7–8, 19 and 22–23](https://books.google.com/books?id=FPMYAQAAIAAJ)
covers linear systems, total unimodularity (TU), integrality and cuts. In
[IntegerPolyhedron](../Optimlib/Problem/IntegralPolyhedron.lean), `P A b` means
`x ≥ 0, Ax ≤ b` with integer data cast to real coordinates. `Z S` consists of
the integer vectors whose images under `ι` belong to `S`. `Integral S` means
equality with their convex hull, **without** taking its closure.

| Question | Public theorem and conditions | Replay and boundary case |
| --- | --- | --- |
| Which points are vertices? | [Mixed.mem_extremePoints_iff_activeKer](../Optimlib/Convex/PolyhedralVertex.lean) tests whether the equality rows and tight inequalities at a feasible point have trivial common kernel. | [PolyhedralVertex](../OptimlibTest/PolyhedralVertex.lean): duplicates, empty minor and a tight nonvertex. |
| When is a finite inequality description possible? | In finite dimension, [minkowskiWeyl](../Optimlib/Convex/MinkowskiWeyl.lean) gives a finite convex hull plus a finitely generated cone. The [height-zero slice](../Optimlib/Convex/HomogeneousPolyhedron.lean) gives the recession cone for **nonempty** sets. | [MinkowskiWeyl](../OptimlibTest/MinkowskiWeyl.lean) checks the empty exception. [PolyhedralSlice](../OptimlibTest/PolyhedralSlice.lean) uses [vertices orthogonal to the lineality space](../Optimlib/Convex/PolyhedralSlice.lean) for a strip with no vertices of its own. |
| How do generator signs change after a cut? | [fg_iff_dualFG](../Optimlib/Cone/Polyhedral.lean) relates finite generation and finite dual data for real finite-dimensional inner product spaces. Integer or rational rows give integer ray generators. | [PolyhedralCone](../OptimlibTest/PolyhedralCone.lean): filtering alone misses a new boundary ray. A line of irrational slope need not have integer generators. |
| When are all these polyhedra integral? | [hoffmanKruskal](../Optimlib/Problem/HoffmanKruskal.lean) requires **every** integer right-hand side, not a single instance. It is equivalent to total unimodularity of the integer matrix. See also [Schrijver's course, Corollary 8.2a](https://www-users.cse.umn.edu/~reiner/Classes/Schrijver2004.pdf#page=138). | [TotallyUnimodular](../OptimlibTest/TotallyUnimodular.lean) checks [signed rows and minors](../Optimlib/Analysis/TotallyUnimodular.lean). [HoffmanKruskal](../OptimlibTest/HoffmanKruskal.lean) compares the same row `[2]` with bounds 1 and 2. |
| Does the relaxation change the value? | [optimalValue_eq_integer_of_integral](../Optimlib/Problem/IntegerHull.lean) includes infeasibility and unboundedness. For a nonempty polyhedron a linear objective is bounded below exactly when it is nonnegative on recession directions. [IntegerPolyhedron.strong_duality_of_recessionCone](../Optimlib/Problem/IntegerHullSlack.lean) uses nonpositive dual multipliers. | [IntegerHull](../OptimlibTest/IntegerHull.lean): the optimum can include fractional points. [IntegerAttainment](../OptimlibTest/IntegerAttainment.lean): [integer_minimizers_nonempty_of_bddBelow](../Optimlib/Problem/IntegerAttainment.lean) needs a feasible integer point and a lower bound, not TU. The IP can attain 1 while the LP attains 1/2. |
| When can a flow be integral? | [incidence_tu](../Optimlib/Problem/Incidence.lean) uses net inflow. [exists_integral_flow_minimizer](../Optimlib/Problem/IntegralFlow.lean) allows real costs, with integer balances, integer capacities and real feasibility. | [IntegralFlow](../OptimlibTest/IntegralFlow.lean): two parallel edges carry one unit at cost 2, but cannot meet a demand of 3. |
| What does one cut certify? | [cgCut_valid](../Optimlib/Problem/CuttingPlane.lean) uses nonnegative row weights and an integer combined normal. Rounding down the combined right-hand side preserves all feasible integer points. | [CuttingPlane](../OptimlibTest/CuttingPlane.lean): the lower bound increases from −4 to −3. A constant objective need not improve. This is not a convergence result for repeated cuts. |

[Schrijver1986](../Examples/Schrijver1986.lean) specializes the
[assignment theorem](../Optimlib/Problem/Assignment.lean) to costs
`[[4,1],[2,5]]`. The cross assignment costs 3; the diagonal costs 9.
[Assignment](../OptimlibTest/Assignment.lean) shows why giving every vertex
an incident edge does not guarantee a perfect matching.
[IntegratedAssignmentBound](../OptimlibTest/IntegratedAssignmentBound.lean)
also includes a redundant equality. For diagonal mass `θ ∈ [0,1]` the gap is
`6θ` and the Frobenius distance to the optimal face is `2θ`. The
[Hoffman distance estimate](../Optimlib/Problem/ExactPenalty.lean) bounds that
distance without having to parametrize the feasible set.

## Symmetric cones

[Faraut and Korányi (1994), chapters I–IV](https://academic.oup.com/book/54470)
provide the geometric and algebraic setting. The following results use
`IsJordanProduct` in a finite-dimensional real inner product space. They do
not assume an associative product or a matrix representation. The closed
cone consists of squares; its interior requires strictly positive spectrum.
The general Jordan results in this section, including `spectralParts_iff`,
are in the `Optimlib.IsJordanProduct` namespace.

| Construction | Public API | Replay and boundary case |
| --- | --- | --- |
| Multiplication and eigenspaces | [cyclic_commutator](../Optimlib/Analysis/Jordan/Operators.lean), [peirce_cubic](../Optimlib/Analysis/Jordan/Peirce.lean) and [SpectralIdempotents.jointPeirce_decomposition](../Optimlib/Analysis/Jordan/JointPeirce.lean) describe the weights of multiplication by idempotents. | [JointPeirce](../OptimlibTest/JointPeirce.lean): multiplication can have eigenvalues absent from the Jordan spectrum. |
| Spectral calculus | [Powers](../Optimlib/Analysis/Jordan/SpectralPowers.lean) in the cyclic subspace yield [orthogonal idempotents](../Optimlib/Analysis/Jordan/SpectralIdempotents.lean). [spectralMap_eq_sum](../Optimlib/Analysis/Jordan/Spectral.lean) permits nonprimitive systems. [Splitting](../Optimlib/Analysis/Jordan/Primitive.lean) gives [exists_jordanFrame](../Optimlib/Analysis/Jordan/Frame.lean). | [JordanSpectral](../OptimlibTest/JordanSpectral.lean) checks repeated coefficients and incomplete sums. [JordanTrace](../OptimlibTest/JordanTrace.lean) tests [multiplicities](../Optimlib/Analysis/Jordan/Trace.lean), unequal primitive norms and the empty determinant 1. |
| Quadratic representation | [quadraticRepresentation](../Optimlib/Analysis/Jordan/Quadratic.lean) acts by products of eigenvalues on joint spaces. [fundamental_formula](../Optimlib/Analysis/Jordan/Fundamental.lean) holds even for singular inputs. | [JordanFrame](../OptimlibTest/JordanFrame.lean): on the off-diagonal direction, `diag(2,3)` gives 6 rather than the squared multiplication weight 25/4. |
| Projection and transport | [innerDual_squareCone](../Optimlib/Cone/Symmetric/Squares.lean) gives self-duality. [coneProjection_squareCone_sub_eq_iff](../Optimlib/Cone/Symmetric/Projection.lean) tests feasibility and zero Jordan product. [squareCone_homogeneous](../Optimlib/Cone/Symmetric/Homogeneity.lean) transports interior points by a linear cone automorphism. | [SymmetricCone](../OptimlibTest/SymmetricCone.lean): orthogonality alone is insufficient. [Homogeneity](../OptimlibTest/Homogeneity.lean): a singular square root can lose a direction. |
| Faces | [existsUnique_peirceFace](../Optimlib/Cone/Symmetric/Faces.lean) identifies every nonempty face by a unique idempotent. | [SymmetricFaces](../OptimlibTest/SymmetricFaces.lean) includes the zero face and a non-idempotent cut. [IntegratedJordanFace](../OptimlibTest/IntegratedJordanFace.lean) identifies the face `X₃₃ = 0` with the lifted cone of 2 × 2 PSD matrices and proves that projection commutes with this lift. |

[SymmetricModels](../OptimlibTest/SymmetricModels.lean) applies
[spectralParts_iff](../Optimlib/Cone/Symmetric/Models.lean) to three models.
Only the SOC and PSD positive parts use the strong semismoothness theorems
above. The [barrier comparison](../Optimlib/Algorithm/InteriorPoint/JordanBarrier.lean)
uses the existing barriers from [Boyd and Vandenberghe, §11.6](https://web.stanford.edu/~boyd/cvxbook/).
On the interior, write the value as `−a log detJ(x)`, the ambient gradient
as `−b x⁻¹` and the Hessian as `b P(x⁻¹)`. The inverse is spectral.
The degree is `b ‖e‖²` for unit `e`; it need not equal the Jordan rank.

| Model | Trace of the product | (a, b) and degree | Replay |
| --- | --- | --- | --- |
| [Orthant](../Optimlib/Cone/Symmetric/JordanOrthant.lean) | Ambient inner product | [(1,1), number of coordinates](../Optimlib/Algorithm/InteriorPoint/JordanOrthantBarrier.lean) for nonempty indices | [JordanOrthant](../OptimlibTest/JordanOrthant.lean) |
| [Lorentz cone](../Optimlib/Cone/Symmetric/JordanSOC.lean) | Twice the inner product with nontrivial spatial space; the inner product on the scalar ray | [(1,2) or (2,2), degree 2](../Optimlib/Algorithm/InteriorPoint/JordanSOCBarrier.lean), respectively | [JordanSOC](../OptimlibTest/JordanSOC.lean) |
| [PSD](../Optimlib/Cone/Symmetric/JordanPSD.lean) with [rank-one projectors](../Optimlib/Cone/Symmetric/JordanPSDFrame.lean) | Trace inner product | [(1,1), matrix size](../Optimlib/Algorithm/InteriorPoint/JordanPSDBarrier.lean) for nonempty indices | [JordanPSD](../OptimlibTest/JordanPSD.lean) |

[FarautKoranyi1994](../Examples/FarautKoranyi1994.lean) applies the nearest-point
formulation of [Boyd and Vandenberghe, §8.1.1](https://web.stanford.edu/~boyd/cvxbook/).
The projection of `[[1,3],[3,1]]` is the all-2 matrix. Its half squared
distance is 2. The projection of the Lorentz point `(1,3)` is `(2,2)` at
cost 1. The factor of two comes from the Frobenius norm on this matrix slice.
