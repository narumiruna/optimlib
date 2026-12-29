# Optimization theorem index

In the first six tables, each row links to a theorem in
`Optimlib`, a worked example and a case that tests an assumption or a limit
of the result. The examples are in `Optimlib.Examples`. The conditions here
are a guide; use the linked Lean signature for the exact quantifiers and types.

[Build the library](../README.md#build) first. Run each command from the
repository root. The tests and paper examples import only `Optimlib`.
For example, to inspect the general conic certificate:

```sh
lake env lean --stdin <<'LEAN'
import Optimlib
#check Optimlib.conic_optimal_of_eq
#print axioms Optimlib.conic_optimal_of_eq
LEAN
```

- [Foundations](#foundations)
- [Geometry and optimality](#geometry-and-optimality)
- [Models and certificates](#models-and-certificates)
- [Algorithms](#algorithms)
- [Second-order cone research](#second-order-cone-research)
- [Applications](#applications)
- [Cross-checks and limits](#cross-checks-and-limits)

A second-order cone (SOC) is a Lorentz cone. A certificate for a cone uses
the **positive dual**: the slack pairs nonnegatively with every cone element.
The polar used for outward normals has the opposite sign. The Karush–Kuhn–Tucker
(KKT) conditions use nonnegative multipliers for inequalities of the form
`g ≤ 0`. MFCQ denotes the Mangasarian–Fromovitz constraint qualification.
PSD means positive semidefinite. ADMM is the alternating direction method
of multipliers.

For a model-by-model route through *Convex Optimization*, see the
[Boyd and Vandenberghe index](boyd-vandenberghe-2004.md). It lists source
sections, hypotheses, counterexamples and individual test commands.
Replay the [worked examples](../Examples/BoydVandenberghe2004.lean) with
`lake env lean Examples/BoydVandenberghe2004.lean`.

## Foundations

| Problem | Main conditions | Theorem | Example | Boundary or counterexample | Check |
| --- | --- | --- | --- | --- | --- |
| Identify an attained value | Feasible point, real objective | [`mem_minimizers_iff_optimalValue`](../Optimlib/Problem/Basic.lean) | [`square_on_interval`](../OptimlibTest/Problem.lean) | [`open_interval_unattained`](../OptimlibTest/Problem.lean) | `lake env lean OptimlibTest/Problem.lean` |
| Find the nearest point | Nonempty closed convex set in a real Hilbert space | [`existsUnique_nearestPoint`](../Optimlib/Problem/NearestPoint.lean) | [`nearestPoint_soc_vector_axis`](../OptimlibTest/NearestPoint.lean) | [`nearestPoint_nonconvex`](../OptimlibTest/NearestPoint.lean) | `lake env lean OptimlibTest/NearestPoint.lean` |
| Obtain a minimizer | Lower semicontinuity and a nonempty compact sublevel | [`minimizers_nonempty_of_isCompact_sublevel`](../Optimlib/Problem/Existence.lean) | [`finiteDimensional_minimizers_nonempty`](../OptimlibTest/ConvexMinimizers.lean) | [`sq_no_minimizer_Ioo`](../OptimlibTest/ConvexMinimizers.lean) | `lake env lean OptimlibTest/ConvexMinimizers.lean` |
| Control a gradient step | Differentiability and a Lipschitz gradient on the segment | [`gradient_step_le`](../Optimlib/Analysis/Descent.lean) | [`scalar_quadratic_step_eq`](../OptimlibTest/Descent.lean) | [`scalar_quadratic_critical_step`](../OptimlibTest/Descent.lean) | `lake env lean OptimlibTest/Descent.lean` |
| Test a subgradient by equality | Proper extended-real objective | [`fenchelYoung_eq_iff`](../Optimlib/Convex/Conjugate.lean) | [`abs_subdiff_zero`](../OptimlibTest/Conjugate.lean) | [`emptyIndicator_fenchelYoung_fails`](../OptimlibTest/Conjugate.lean) | `lake env lean OptimlibTest/Conjugate.lean` |
| Recover a function from its biconjugate | Finite dimensions, proper convex lower semicontinuous function | [`fenchelMoreau`](../Optimlib/Convex/Biconjugate.lean) | [`openInterval_biconjugate`](../OptimlibTest/Biconjugate.lean) | [`openInterval_biconjugate_lt_at_zero`](../OptimlibTest/Biconjugate.lean) | `lake env lean OptimlibTest/Biconjugate.lean` |
| Split a subgradient of a sum | Finite dimensions, proper convex terms finite at the point, one continuous at a common domain point | [`convexSubdiff_add`](../Optimlib/Convex/SubdiffSum.lean) | [`sum_rule_indicator_boundary`](../OptimlibTest/SubdiffSum.lean) | [`sum_rule_failure_without_continuity`](../OptimlibTest/SubdiffSum.lean) | `lake env lean OptimlibTest/SubdiffSum.lean` |

## Geometry and optimality

| Problem | Main conditions | Theorem | Example | Boundary or counterexample | Check |
| --- | --- | --- | --- | --- | --- |
| Certify linear feasibility or separation | Linear image of a finite nonnegative orthant, strict negative pairing for separation | [`farkas`](../Optimlib/Cone/Farkas.lean) | [`farkas_primal_certificate`](../OptimlibTest/Farkas.lean) | [`farkas_weak_certificate_counterexample`](../OptimlibTest/Farkas.lean) | `lake env lean OptimlibTest/Farkas.lean` |
| Check positive semidefiniteness | Finite real symmetric matrix, all eigenvalues nonnegative | [`mem_positiveSemidefiniteCone_iff_eigenvalues_nonneg`](../Optimlib/Cone/PositiveSemidefinite/Basic.lean) | [`psd_rank_one`](../OptimlibTest/PositiveSemidefinite.lean) | [`psd_negative_eigenvalue`](../OptimlibTest/PositiveSemidefinite.lean) | `lake env lean OptimlibTest/PositiveSemidefinite.lean` |
| Project a symmetric matrix onto the positive semidefinite cone | Finite real symmetric matrices with the trace pairing; eigenvalues need not be distinct | [`toMatrix_coneProjection_positiveSemidefiniteCone`](../Optimlib/Cone/PositiveSemidefinite/Spectral.lean) | [`psd_projection_off_diagonal`](../OptimlibTest/PSDSpectral.lean) | [`psd_sqrt_repeated`](../OptimlibTest/PSDSpectral.lean) | `lake env lean OptimlibTest/PSDSpectral.lean` |
| Obtain an attained dual optimum | Convex objective, cone-convex constraints, Slater point and finite primal value | [`lagrangeStrongDuality_of_slater`](../Optimlib/Duality/Slater.lean) | [`slater_unattained_primal`](../OptimlibTest/Lagrange.lean) | [`lagrange_unattained_dual`](../OptimlibTest/Lagrange.lean) | `lake env lean OptimlibTest/Lagrange.lean` |
| Find a Fenchel dual maximizer | Proper convex terms, continuity at a feasible image, finite infimum in finite dimensions | [`fenchelRockafellar`](../Optimlib/Duality/Fenchel.lean) | [`fenchel_open_ray`](../OptimlibTest/Fenchel.lean) | [`fenchel_adjoint_sign`](../OptimlibTest/Fenchel.lean) | `lake env lean OptimlibTest/Fenchel.lean` |
| Identify limiting normals | Convex set for equality with regular normals | [`limitingNormalConeAt_eq_regularNormalConeAt`](../Optimlib/Variational/ConvexNormal.lean) | [`normalHalfSpace_outward`](../OptimlibTest/NormalCone.lean) | [`normalAxes_vertical_not_regular`](../OptimlibTest/NormalCone.lean) | `lake env lean OptimlibTest/NormalCone.lean` |
| Find KKT multipliers | Feasible local minimum, differentiability, C¹ equalities and MFCQ | [`NLP.MFCQ.exists_kkt`](../Optimlib/Optimality/FirstOrder.lean) | [`duplicateConstraints_exists_kkt`](../OptimlibTest/FirstOrder.lean) | [`squareConstraint_no_kkt`](../OptimlibTest/FirstOrder.lean) | `lake env lean OptimlibTest/FirstOrder.lean` |
| Test the Lagrangian Hessian | C² data, local minimum, KKT and linearly independent active gradients | [`NLP.LICQ.lagrangianHessian_nonneg`](../Optimlib/Optimality/SecondOrder.lean) | [`halfLine_lagrangianHessian_nonneg`](../OptimlibTest/SecondOrderConditions.lean) | [`halfLine_zero_multiplier_strict`](../OptimlibTest/SecondOrderConditions.lean) | `lake env lean OptimlibTest/SecondOrderConditions.lean` |
| Prove quadratic growth | KKT, C² data and a positive Lagrangian Hessian on nonzero critical directions | [`NLP.KKT.hasQuadraticGrowthOn`](../Optimlib/Optimality/QuadraticGrowth.lean) | [`posDef_quadratic_growth`](../OptimlibTest/QuadraticGrowth.lean) | [`quartic_strict_not_quadratic_growth`](../OptimlibTest/QuadraticGrowth.lean) | `lake env lean OptimlibTest/QuadraticGrowth.lean` |

## Models and certificates

| Problem | Main conditions | Theorem | Example | Boundary or counterexample | Check |
| --- | --- | --- | --- | --- | --- |
| Attain both linear program optima | Nonempty standard-form feasible set and objective bounded below; no strict feasibility required | [`lp_strong_duality`](../Optimlib/Problem/LinearProgram.lean) | [`lp_no_strict_feasibility`](../OptimlibTest/LinearProgram.lean) | [`lp_unbounded_ray`](../OptimlibTest/LinearProgram.lean) | `lake env lean OptimlibTest/LinearProgram.lean` |
| Verify a quadratic program | Symmetric positive semidefinite Hessian and a valid certificate | [`QPCertificate.mem_minimizers`](../Optimlib/Problem/QuadraticProgram.lean) | [`qp_nearestPoint_orthant`](../OptimlibTest/QuadraticProgram.lean) | [`qp_wrong_sign_multiplier`](../OptimlibTest/QuadraticProgram.lean) | `lake env lean OptimlibTest/QuadraticProgram.lean` |
| Verify a conic optimum | Primal and dual feasibility and equal objectives | [`conic_optimal_of_eq`](../Optimlib/Problem/ConicProgram.lean) | [`sdp_diagonal_optimal`](../OptimlibTest/SemidefiniteProgram.lean) | [`sdp_invalid_slack`](../OptimlibTest/SemidefiniteProgram.lean) | `lake env lean OptimlibTest/SemidefiniteProgram.lean` |
| Certify a product of second-order cones | Primal feasibility and complementarity with the dual slack in every block | [`socpBlocks_optimal_of_complementary`](../Optimlib/Cone/SecondOrder/ConicProgram.lean) | [`socp_two_blocks`](../OptimlibTest/SecondOrderProgram.lean) | [`socp_bad_second_slack`](../OptimlibTest/SecondOrderProgram.lean) | `lake env lean OptimlibTest/SecondOrderProgram.lean` |
| Turn a variational inequality into a projection | Nonempty closed convex set, positive step | [`isVISolution_iff_projection_eq`](../Optimlib/Variational/Inequality.lean) | [`vi_interval_positive_step`](../OptimlibTest/VariationalInequality.lean) | [`vi_zero_step_counterexample`](../OptimlibTest/VariationalInequality.lean) | `lake env lean OptimlibTest/VariationalInequality.lean` |

## Algorithms

| Problem | Main conditions | Theorem | Example | Boundary or counterexample | Check |
| --- | --- | --- | --- | --- | --- |
| Upgrade subsequence convergence | Fejér monotonicity and a subsequence converging to a solution | [`FejerMonotone.tendsto_of_subseq`](../Optimlib/Analysis/Convergence.lean) | [`fejer_converges`](../OptimlibTest/Convergence.lean) | [`fejerMonotone_not_convergent`](../OptimlibTest/Convergence.lean) | `lake env lean OptimlibTest/Convergence.lean` |
| Bound the best squared gradient norm in k steps | Differentiable objective bounded below, L-Lipschitz gradient, step 1/L with L positive and k ≥ 1 | [`gradientDescent_min_norm_gradient_sq_le`](../Optimlib/Algorithm/GradientDescent.lean) | [`gradientDescent_double_well_rate`](../OptimlibTest/GradientDescent.lean) | [`gradientDescent_stationary_not_optimal`](../OptimlibTest/GradientDescent.lean) | `lake env lean OptimlibTest/GradientDescent.lean` |
| Bound the projected last-iterate gap | Convex objective differentiable on a convex set, L-Lipschitz gradient, feasible start, minimizer, step 1/L with L positive and k ≥ 1 | [`projectedGradient_gap_le`](../Optimlib/Algorithm/ProjectedGradient.lean) | [`projectedGradient_halfLine`](../OptimlibTest/ProjectedGradient.lean) | [`projectedGradient_zero_index`](../OptimlibTest/ProjectedGradient.lean) | `lake env lean OptimlibTest/ProjectedGradient.lean` |
| Characterize a proximal step | Finite dimensions, proper closed convex function and positive step | [`prox_eq_iff`](../Optimlib/Algorithm/Proximal.lean) | [`prox_abs_thresholds`](../OptimlibTest/Proximal.lean) | [`prox_zero_step_fails`](../OptimlibTest/Proximal.lean) | `lake env lean OptimlibTest/Proximal.lean` |
| Accelerate a composite problem | Finite dimensions, smooth convex loss, proper closed convex penalty, minimizer, positive step with Lt ≤ 1 and k ≥ 1 | [`acceleratedProximalGradient_gap_le`](../Optimlib/Algorithm/AcceleratedGradient.lean) | [`acceleratedProximalGradient_abs_rate`](../OptimlibTest/AcceleratedGradient.lean) | [`acceleratedGradient_quadratic_not_antitone`](../OptimlibTest/AcceleratedGradient.lean) | `lake env lean OptimlibTest/AcceleratedGradient.lean` |
| Obtain a local Newton estimate | Invertible derivative at a zero and local Lipschitz control | [`exists_newtonBall`](../Optimlib/Algorithm/Newton.lean) | [`newton_square_simple_root`](../OptimlibTest/Newton.lean) | [`newton_square_no_quadratic_bound`](../OptimlibTest/Newton.lean) | `lake env lean OptimlibTest/Newton.lean` |
| Accept a full Newton step near a stationary point | Continuous Hessian coercive at the point, Newton equation and Armijo constant in (0, 1/2) | [`eventually_armijo_newton`](../Optimlib/Algorithm/LineSearch.lean) | [`quadratic_armijo_newton_full`](../OptimlibTest/LineSearch.lean) | [`indefinite_newton_not_armijo`](../OptimlibTest/LineSearch.lean) | `lake env lean OptimlibTest/LineSearch.lean` |
| Prove two-block ADMM residual convergence | Proper lower semicontinuous convex terms, positive penalty, saddle point and exact block minimizers | [`ADMMProblem.IsOrbit.tendsto_residual`](../Optimlib/Algorithm/ADMM.lean) | [`admm_consensus_convergence`](../OptimlibTest/ADMM.lean) | [`admm_escape_no_step`](../OptimlibTest/ADMM.lean) | `lake env lean OptimlibTest/ADMM.lean` |
| Bound the LP gap | Surjective equality map, nonempty index set, positive neighborhood start and tolerance | [`LPNeighborhood.gap_le_epsilon`](../Optimlib/Algorithm/InteriorPoint/ShortStep.lean) | [`lpShort_tolerance`](../OptimlibTest/InteriorPoint.lean) | [`lpShort_outside`](../OptimlibTest/InteriorPoint.lean) | `lake env lean OptimlibTest/InteriorPoint.lean` |

## Second-order cone research

| Problem | Main conditions | Theorem | Example | Boundary or counterexample | Check |
| --- | --- | --- | --- | --- | --- |
| Translate feasible accelerations | Complementary pair, tangent velocity and a lineality direction | [`secondOrderTangentSet_socComplementaritySet_add_lineality`](../Optimlib/Cone/SecondOrder/ComplementarityTangentAddition.lean) | [`lineality_first_add`](../OptimlibTest/ComplementarityLineality.lean) | [`lineality_coupled_translation`](../OptimlibTest/ComplementarityLineality.lean) | `lake env lean OptimlibTest/ComplementarityLineality.lean` |
| Compute a limiting coderivative | Finite-dimensional SOC at the vertex; no restriction on the covector | [`mem_socProjectionLimitingCoderivative_zero`](../Optimlib/Cone/SecondOrder/VertexCoderivative.lean) | [`limiting_vertex_mixed_weights`](../OptimlibTest/VertexCoderivative.lean) | [`limiting_vertex_scalar_not_midpoint`](../OptimlibTest/VertexCoderivative.lean) | `lake env lean OptimlibTest/VertexCoderivative.lean` |
| Test a complementarity-constrained minimum | Feasible local minimum, C² data in finite dimensions, derivative range plus tangent lineality fills target | [`socMPCC_secondOrder`](../Optimlib/Cone/SecondOrder/Optimality.lean) | [`preimage_parabola_min`](../OptimlibTest/Preimage.lean) | [`preimage_square_no_multiplier`](../OptimlibTest/Preimage.lean) | `lake env lean OptimlibTest/Preimage.lean` |
| Differentiate the squared Fischer–Burmeister merit | Finite-dimensional SOC, including the origin and singular roots | [`contDiff_socFBMerit`](../Optimlib/Cone/SecondOrder/MeritGradient.lean) | [`fbMerit_contDiffAt_origin`](../OptimlibTest/MeritGradient.lean) | [`fbAux_not_continuousAt_origin`](../OptimlibTest/MeritGradient.lean) | `lake env lean OptimlibTest/MeritGradient.lean` |
| Certify zero merit from stationarity | Finite-dimensional block maps differentiable at the point, column monotonicity of the signed adjoints | [`gradient_sum_socFBMerit_eq_zero_iff`](../Optimlib/Cone/SecondOrder/MeritStationarity.lean) | [`socFBMerit_descent_diagonal`](../OptimlibTest/MeritStationarity.lean) | [`socFBMerit_stationary_nonzero`](../OptimlibTest/MeritStationarity.lean) | `lake env lean OptimlibTest/MeritStationarity.lean` |
| Bound the distance to a complementary solution | Finite dimensions, continuous uniform ξ-P map (ξ > 1), complementary solution, positive power, exact solve with nonincreasing smoothing values, α > 0 and 0 < μ ≤ δ(α) | [`exists_powerPenalty_rate`](../Optimlib/Algorithm/PenaltyRate.lean) | [`powerPenalty_reciprocal_rate`](../OptimlibTest/PenaltyScale.lean) | [`penaltyScale_sqrt_no_uniform_threshold`](../OptimlibTest/PenaltyScale.lean) | `lake env lean OptimlibTest/PenaltyScale.lean` |
| Decide when an exact penalty step exists | Nonempty finite family of complete blocks, projection residual at least the tolerance and a current solution | [`exists_isPenaltyStep_iff`](../Optimlib/Algorithm/PenaltyStep.lean) | [`penaltyStep_threshold`](../OptimlibTest/PenaltyStep.lean) | [`penaltyStep_not_updated_alpha`](../OptimlibTest/PenaltyStep.lean) | `lake env lean OptimlibTest/PenaltyStep.lean` |
| Classify the coupled smoothing threshold | Positive initial parameters and threshold function, growth factor above one and reduction factor in (0, 1) | [`IsPenaltyUpdate.eventually_le_threshold_iff`](../Optimlib/Algorithm/PenaltyUpdate.lean) | [`penaltyUpdate_coupled_paths`](../OptimlibTest/PenaltyUpdate.lean) | [`penaltyUpdate_always_reset`](../OptimlibTest/PenaltyUpdate.lean) | `lake env lean OptimlibTest/PenaltyUpdate.lean` |

## Applications

| Problem | Main conditions | Theorem | Example | Boundary or counterexample | Check |
| --- | --- | --- | --- | --- | --- |
| Bound the expected gap of an average | Convex objective with a minimizer, positive horizon, adapted projected steps, uniform draws, distance and conditional moment bounds, prescribed step | [`IsStochasticSubgradient.average_rate`](../Optimlib/Algorithm/StochasticSubgradient.lean) | [`sampleQuadratic_expected_rate`](../OptimlibTest/StochasticSubgradient.lean) | [`sampleQuadratic_biased`](../OptimlibTest/StochasticSubgradient.lean) | `lake env lean OptimlibTest/StochasticSubgradient.lean` |
| Prove exact deterministic equivalence for robust constraints | Affine constraints with ball uncertainty and nonnegative radii | [`robustClosedBall_optimalValue`](../Optimlib/Cone/SecondOrder/Robust.lean) | [`robustBall_socp_value`](../OptimlibTest/Robust.lean) | [`robustBall_sampleFeasible_notRobust`](../OptimlibTest/Robust.lean) | `lake env lean OptimlibTest/Robust.lean` |
| Find a finite-domain minimizer or certify infeasibility | Finite covering tree and valid lower bounds | [`branchAndBound_correct`](../Optimlib/Algorithm/BranchAndBound.lean) | [`knapsack_branchAndBound`](../OptimlibTest/IntegerProgram.lean) | [`knapsack_wrong_pruning`](../OptimlibTest/IntegerProgram.lean) | `lake env lean OptimlibTest/IntegerProgram.lean` |
| Certify a global approximation | Known Lipschitz bound, closed cube [a,b]ⁿ with a ≤ b and positive tolerance | [`GlobalSearch.exists_dyadic_stop`](../Optimlib/Algorithm/GlobalSearch.lean) | [`globalSearch_square_grid`](../OptimlibTest/GlobalSearch.lean) | [`globalSearch_tolerance_not_exact`](../OptimlibTest/GlobalSearch.lean) | `lake env lean OptimlibTest/GlobalSearch.lean` |
| Support a weak Pareto point by a nonnegative nonzero weight | Convex upper image in a finite objective space | [`mem_weakParetoMinimizers_iff_weightedObjective`](../Optimlib/Problem/Pareto.lean) | [`paretoTradeoff_supported`](../OptimlibTest/Pareto.lean) | [`paretoThreePoints_unsupported`](../OptimlibTest/Pareto.lean) | `lake env lean OptimlibTest/Pareto.lean` |
| Find the unique Hilbert space tracking solution | Real Hilbert spaces, bounded linear state map, positive regularization | [`existsUnique_quadraticTracking`](../Optimlib/Problem/QuadraticControl.lean) | [`quadraticControl_hilbert`](../OptimlibTest/QuadraticControl.lean) | [`quadraticControl_zero_nonunique`](../OptimlibTest/QuadraticControl.lean) | `lake env lean OptimlibTest/QuadraticControl.lean` |

## Cross-checks and limits

| Check | What agrees and why | Command |
| --- | --- | --- |
| [Nearest point](../OptimlibTest/IntegratedProjection.lean) | For the nonnegative orthant, `orthant_nearestPoint_agreement` identifies the projection, the quadratic program optimum, the KKT point and the result of one unit projected step. `nearestPoint_nonselfdual_residual` shows why the residual belongs to the positive dual, not necessarily to the primal cone. | `lake env lean OptimlibTest/IntegratedProjection.lean` |
| [Conic certificates](../OptimlibTest/IntegratedConic.lean) | `integrated_socp_optimal` and `integrated_sdp_optimal` use `conic_optimal_of_eq` with multiplier −1 and primal value −3. `integrated_socp_invalid_dual` rules out using equality without dual feasibility. | `lake env lean OptimlibTest/IntegratedConic.lean` |
| [One complementary pair](../Examples/ChenYeZhangZhou2019.lean) | `Example51.corrected_eq` evaluates the second-order **necessary** condition at a nondegenerate minimum. The Hessian term is zero. Subtracting the support gives t² on the critical ray. This does not prove a general sufficient condition. | `lake env lean Examples/ChenYeZhangZhou2019.lean` |
| [Merit and penalty](../OptimlibTest/IntegratedComplementarity.lean) | In `projection_merit_and_powerPenalty`, the map x ↦ x − z has the projection as its unique zero-merit point by complementarity. Its uniform block inequality separately bounds the error of exact square-root smoothing solves for positive σ and sufficiently small μ at each α. | `lake env lean OptimlibTest/IntegratedComplementarity.lean` |
| [Parameter limits](../Examples/NguyenAlcantaraHaoChen2025.lean) | `LinearExample.convergent_solves` meets the threshold. In `uncoupled_solves`, μ tends to zero and α grows without bound, yet the residual stays one. Neither schedule is asserted to follow Algorithm 1. | `lake env lean Examples/NguyenAlcantaraHaoChen2025.lean` |

See [Applications](../README.md#applications) for the type of guarantee in
each model and [the paper index](../README.md#paper-index) for the sources.
The [smoothing counterexamples](../README.md#smoothing-power-penalty) explain
why the penalty bound uses nonincreasing smoothing **values**, not a
nonincreasing derivative.

- A bound on an objective gap or residual is not by itself convergence of the
  iterates. The stochastic estimate is in expectation, not almost sure.
- A finite tree needs a valid cover and bounds. The grid theorem gives an
  approximation, not exact global minimization. A weak Pareto point need not
  minimize every objective separately.
- Tracking assumes a bounded linear state map. The result does not establish
  well-posedness for an arbitrary differential equation.
- The methods use exact arithmetic. The proofs do not supply floating-point
  solvers, roundoff guarantees, or iteration guarantees for inexact subproblems.
  The cone barrier identities do not prove convergence of general semidefinite
  or second-order cone interior-point algorithms.
