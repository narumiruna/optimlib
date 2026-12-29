# optimlib guidelines

## Repository structure

Library and public API checks:

```text
optimlib/
├── Optimlib.lean                                       # Public entry point
├── Optimlib/                                           # Reusable results by mathematical concept
│   ├── Problem/
│   │   ├── Basic.lean                                  # Feasible minimizers and extended optimal values
│   │   ├── Reformulation.lean                          # Feasible images, cost transforms and epigraphs
│   │   ├── LinearFractional.lean                       # Positive and zero scales in affine LPs
│   │   ├── NormApproximation.lean                      # Residuals, nearest points and regularization
│   │   ├── ChebyshevCenter.lean                        # Inscribed balls and radius attainment
│   │   ├── Ellipsoid.lean                              # Volume and containment of ellipsoids
│   │   ├── GeometricProgram.lean                       # Positive variables and logarithmic objectives
│   │   ├── MaximumEntropy.lean                         # Optimal distributions with prescribed moments
│   │   ├── WaterFilling.lean                           # Log utility and the unique water level
│   │   ├── Existence.lean                              # Attainment from compact sublevels and coercivity
│   │   ├── LinearProgram.lean                          # Orthant specialization, LP certificates and attainment
│   │   ├── QuadraticProgram.lean                       # Convex QPs and affine constraints
│   │   ├── ConicProgram.lean                           # Conic feasibility, gap and certificates
│   │   ├── Robust.lean                                 # Worst-case coefficients and box reformulation
│   │   ├── IntegerProgram.lean                         # Relaxations and integer certificates
│   │   ├── Pareto.lean                                 # Weak and strong efficiency and scalarization
│   │   ├── QuadraticControl.lean                       # Optimal control and Tikhonov regularization
│   │   └── NearestPoint.lean                           # Squared distance, variational inequality and cone projection
│   ├── Convex/
│   │   ├── Minimizers.lean                             # Convex solution sets, uniqueness and local minima
│   │   ├── PointwiseSup.lean                           # Convex epigraphs of pointwise suprema
│   │   ├── PartialMinimization.lean                    # Fiber infima, domains and attainment
│   │   ├── Perspective.lean                            # Homogeneous lifts on positive scales
│   │   ├── Entropy.lean                                # Probability simplex, entropy and Gibbs inequality
│   │   ├── LogSumExp.lean                              # Softmax and both entropy conjugates
│   │   ├── LogDet.lean                                 # Convex negative log determinant
│   │   ├── Conjugate.lean                              # Proper functions, subdifferentials and conjugates
│   │   ├── Biconjugate.lean                            # Closed epigraphs and Fenchel–Moreau
│   │   └── SubdiffSum.lean                             # Subdifferential sum rule
│   ├── Analysis/
│   │   ├── Descent.lean                                # First-order bounds and the descent lemma
│   │   ├── Jordan.lean                                 # Inner-product identities for Jordan squares
│   │   ├── QuadraticObjective.lean                     # Symmetric Hessian and affine gradient
│   │   ├── QuadraticModel.lean                         # Line expansions and quadratic forms
│   │   ├── QuadraticRange.lean                         # Joint range of two homogeneous quadratic forms
│   │   ├── LocalHessian.lean                           # Local norms and third derivative tests
│   │   ├── SelfConcordance.lean                        # Hessian comparison and gradient error
│   │   ├── Convergence.lean                            # Iteration estimates and convergence criteria
│   │   ├── RightExpansion.lean                         # Parabolic expansion rules and radial coefficients
│   │   ├── TangentSet.lean                             # Positive steps and inner and outer tangent sets
│   │   ├── TangentSetDistance.lean                     # Distance and sequence criteria
│   │   ├── TangentProduct.lean                         # Product tangents under common step sequences
│   │   ├── FiniteSampling.lean                         # Prefix information, resampling and uniform expectations
│   │   ├── Smoothing.lean                              # Scalar negative-part smoothing and a failed assumption
│   │   ├── UniformBlock.lean                           # Fixed and pair-dependent block inequalities
│   │   ├── PenaltyScale.lean                           # Smoothing thresholds and power rates
│   │   └── TangentRetraction.lean                      # Tangency via fixed points of a retraction
│   ├── Duality/
│   │   ├── Lagrange.lean                               # Gap, saddle and sensitivity certificates
│   │   ├── Slater.lean                                 # Conic inequalities and strict feasibility
│   │   ├── AffineBound.lean                            # Affine Farkas and relative domain separation
│   │   ├── AffineSlater.lean                           # Mixed Slater multipliers and sensitivity
│   │   ├── SProcedure.lean                             # A single quadratic constraint and PSD certificates
│   │   ├── Fenchel.lean                                # Fenchel–Rockafellar dual attainment
│   │   ├── Conic.lean                                  # Conic duality and attainment under strict feasibility
│   │   └── Minimax.lean                                # Finite games on probability simplices
│   ├── Variational/
│   │   ├── NormalCone.lean                             # Regular, limiting and Clarke geometry
│   │   ├── TangentAddition.lean                        # Adding a moving-base direction to a tangent
│   │   ├── PreimageBound.lean                          # Local error bound from moving-base tangents
│   │   ├── PreimageTangent.lean                        # Lifting directions and accelerations
│   │   ├── ConvexNormal.lean                           # Indicators and projection optimality
│   │   ├── Coderivative.lean                           # Graph normals and coordinate changes
│   │   ├── Monotone.lean                               # Resolvents and Douglas–Rachford fixed points
│   │   └── Inequality.lean                             # VI and fixed points of projected steps
│   ├── Complementarity/
│   │   └── Problem.lean                                # Cone complementarity and constrained optimization
│   ├── Optimality/
│   │   ├── ConstraintQualification.lean                # Linearization, LICQ, MFCQ and feasible directions
│   │   ├── FirstOrder.lean                             # KKT existence and uniqueness
│   │   ├── DomainKKT.lean                              # Mixed constraints and domain normals
│   │   ├── CriticalCone.lean                           # Critical directions and Lagrangian Hessian
│   │   ├── SecondOrder.lean                            # Necessary curvature under LICQ
│   │   ├── NormalMultiplier.lean                       # Three normal multiplier sets
│   │   ├── Preimage.lean                               # Necessary second-order support bound
│   │   ├── QuadraticGrowth.lean                        # Growth and strict local optimality
│   │   └── Convex.lean                                 # Convex certificates and Slater necessity
│   ├── Algorithm/
│   │   ├── ProjectedGradient.lean                      # Projection steps and convex gap
│   │   ├── GradientDescent.lean                        # Stationarity and strong-convexity rates
│   │   ├── Subgradient.lean                            # Horizon-dependent bounds for averaged points
│   │   ├── Proximal.lean                               # Proximal map and soft thresholding
│   │   ├── ProximalGradient.lean                       # Forward–backward and proximal point
│   │   ├── AcceleratedGradient.lean                    # Accelerated potential and gap
│   │   ├── Newton.lean                                 # Local convergence and quadratic objectives
│   │   ├── EqualityConstrainedNewton.lean              # Block systems and local convergence
│   │   ├── SelfConcordantNewton.lean                   # Full steps and decrement estimates
│   │   ├── DampedNewton.lean                           # Step decrease and prefix bounds
│   │   ├── LineSearch.lean                             # Armijo backtracking
│   │   ├── InteriorPoint/
│   │   │   ├── LinearProgram.lean                      # Log barrier and Newton direction
│   │   │   ├── ShortStep.lean                          # Feasible iterates and geometric gap
│   │   │   ├── ConicBarrier.lean                       # Dual certificates from Newton directions
│   │   │   ├── PathFollowing.lean                      # One correction per weight and iteration bounds
│   │   │   ├── OrthantBarrier.lean                     # Orthant barrier and LP centers
│   │   │   ├── LorentzBarrier.lean                     # Single Lorentz block and SOC centers
│   │   │   ├── LogDetDerivative.lean                   # Gradient and Hessian on positive definite inputs
│   │   │   ├── LogDetBarrier.lean                      # PSD barrier and trace certificates
│   │   │   ├── SecondOrder.lean                        # Lorentz determinant and block centrality
│   │   │   └── Semidefinite.lean                       # Positive definiteness and log determinant
│   │   ├── StochasticSubgradient.lean                  # Expected gap of the average iterate
│   │   ├── BranchAndBound.lean                         # Finite tree search with certified pruning
│   │   ├── GlobalSearch.lean                           # Grid and cell bounds on a Lipschitz objective
│   │   ├── QuadraticControl.lean                       # Convergence for regularized linear tracking
│   │   ├── PowerPenalty.lean                           # Exact equation and common solution bound
│   │   ├── PenaltyRate.lean                            # Uniform error estimate and conditional limit
│   │   ├── PenaltyUpdate.lean                          # Two branches and incompatible parameter limits
│   │   ├── PenaltyStep.lean                            # Residual, stopping and subproblem index
│   │   └── ADMM.lean                                   # Two-block objective and feasibility bounds
│   └── Cone/
│       ├── Projection.lean                             # Projection, dual complementarity and nonexpansiveness
│       ├── Moreau.lean                                 # Polar cone, Moreau decomposition and orthant
│       ├── Product.lean                                # Finite Euclidean products of cones
│       ├── Farkas.lean                                 # Closed finitely generated cones and certificates
│       ├── PositiveSemidefinite/
│       │   ├── Basic.lean                              # Real symmetric matrices, trace pairing and self-duality
│       │   ├── Spectral.lean                           # Projection and the unique PSD square root
│       │   ├── MatrixFractional.lean                   # PSD block representation and convexity
│       │   ├── ConicProgram.lean                       # Trace gaps and SDP certificates
│       │   └── Jordan.lean                             # Symmetrized product and trace complementarity
│       └── SecondOrder/
│           ├── Basic.lean                              # SOC definition, membership, closedness and convexity
│           ├── SelfDuality.lean                        # SOC self-duality
│           ├── Complementarity.lean                    # Complementary pairs, reflection and projection test
│           ├── JordanProduct.lean                      # Jordan product and square
│           ├── JordanStructure.lean                    # SOC instance of the common Jordan laws
│           ├── Spectral.lean                           # Spectral decomposition and scalar maps
│           ├── Projection.lean                         # Spectral formulas for both projections
│           ├── FischerBurmeister.lean                  # Jordan square root and complementarity test
│           ├── Robust.lean                             # Ball uncertainty as second-order cone constraints
│           ├── ConicProgram.lean                       # SOCP certificates and quadratic reformulations
│           ├── NormApproximation.lean                  # Residual norm epigraph as an SOC
│           ├── NearestPoint.lean                       # Fischer–Burmeister test for a nearest point
│           ├── ProjectionDerivative.lean # First right derivative and Hadamard limit
│           ├── ProjectionSecondFormula.lean            # Second derivative by region
│           ├── ProjectionSecondDerivative.lean # Parabolic limits
│           ├── TangentCriterion.lean                   # First-order projection tests
│           ├── Tangent.lean                            # Tangent cones of the SOC and its negative
│           ├── ComplementarityTangent.lean             # First-order cases for complementary pairs
│           ├── SecondTangentCriterion.lean             # Second-order projection tests
│           ├── SecondOrderTangent.lean                 # SOC curvature and second-order frontier
│           ├── ComplementaritySecondBoth.lean          # Coupling at two nonzero points
│           ├── ComplementaritySecondBoundary.lean      # One nonzero boundary point
│           ├── ComplementarityTangentProduct.lean      # Tangents for heterogeneous SOC blocks
│           ├── ComplementarityLineality.lean           # Largest translation subspace
│           ├── ComplementarityRegularTangent.lean      # Moving-base Clarke tangents
│           ├── ComplementarityTangentAddition.lean     # Addition to feasible accelerations
│           ├── ProjectionGraph.lean                    # From complementarity pairs to graph normals
│           ├── RegularCoderivative.lean                # Six regular projection coderivative cases
│           ├── LimitingCoderivative.lean               # Limiting projection coderivatives away from zero
│           ├── VertexCoderivative.lean                 # Exact union at the vertex
│           ├── ComplementarityNormal.lean              # Regular and Clarke normal cases
│           ├── ComplementarityLimitingNormal.lean      # Limiting normal cases
│           ├── SecondSupport.lean                      # Support at the vertex and interior points
│           ├── SecondSupportBoth.lean                  # Support with two nonzero factors
│           ├── SecondSupportBoundary.lean              # Curvature and mixed terms on a single boundary
│           ├── Optimality.lean                         # Nondegeneracy and SOCMPCC necessary conditions
│           ├── Merit.lean                              # Squared residual and minimizers
│           ├── JordanInequality.lean                   # Joint bound for multiplication operators
│           ├── MeritAuxiliary.lean                     # Bounded auxiliary solution and unique actions
│           ├── MeritRoot.lean                          # Lipschitz control of the square root of a sum of squares
│           ├── MeritDerivative.lean                    # Derivative at all pairs
│           ├── MeritGradient.lean                      # Continuity of both partial gradients
│           ├── MeritFormulas.lean                      # Interior, singular and zero gradient formulas
│           ├── MeritPairing.lean                       # Euler identity and gradient pairing
│           ├── MeritStationarity.lean                  # Column monotonicity, stationarity and descent
│           ├── PowerPenalty.lean                       # Spectral smoothing and power inequalities
│           └── ComplementaritySecondOrderTangent.lean  # All six second-order cases
├── OptimlibTest/
│   ├── Problem.lean                                    # Feasibility, attainment and unboundedness
│   ├── Reformulation.lean                              # Cost jumps, unattained values and slack heights
│   ├── LinearFractional.lean                           # Zero scale, nonattainment and infeasibility
│   ├── ConvexCalculus.lean                             # Affine suprema and nonconvex infima
│   ├── PartialMinimization.lean                        # Unattained fibers and nonclosed projections
│   ├── Perspective.lean                                # Positive scales and the closed cone boundary
│   ├── NormApproximation.lean                          # Residuals, regularization and objective scales
│   ├── ChebyshevCenter.lean                            # Radius limits and dimension zero
│   ├── Entropy.lean                                    # Moment constraints and simplex boundaries
│   ├── LogSumExp.lean                                  # Finite attainment and infinite conjugates
│   ├── GeometricProgram.lean                           # Log values and positive domains
│   ├── AffineSlater.lean                               # Relative interior and perturbation signs
│   ├── DomainKKT.lean                                  # Domain normals and multiplier failures
│   ├── WaterFilling.lean                               # Thresholds and multiplier signs
│   ├── MatrixFractional.lean                           # Schur complements and singular inputs
│   ├── LogDet.lean                                     # Repeated eigenvalues and noncommuting matrices
│   ├── Ellipsoid.lean                                  # Interval models and vanishing volume
│   ├── SProcedure.lean                                 # Strict feasibility and quadratic bounds
│   ├── EqualityConstrainedNewton.lean                  # Singular kernels and equality repair
│   ├── SelfConcordance.lean                            # Local norms and independent domain conditions
│   ├── SelfConcordantNewton.lean                       # Full and damped steps on a slice
│   ├── ConicBarrier.lean                               # Near-center dual signs and gap
│   ├── PathFollowing.lean                              # Parameter update and tolerance boundaries
│   ├── OrthantBarrier.lean                             # LP decrement and iteration bounds
│   ├── LorentzBarrier.lean                             # Lorentz path and scalar ray
│   ├── LogDetBarrier.lean                              # Off-diagonal steps and singular matrices
│   ├── NearestPoint.lean                               # Projection tests and counterexamples
│   ├── ConvexMinimizers.lean                           # Convexity and attainment
│   ├── Descent.lean                                    # Sharp constants and critical step sizes
│   ├── QuadraticModel.lean                             # Second derivatives and nonsymmetric matrices
│   ├── Convergence.lean                                # Bounds, limits and a nonconvergent sequence
│   ├── Conjugate.lean                                  # Indicators, subgradients and conjugates
│   ├── Biconjugate.lean                                # Missing closedness and vertical separation
│   ├── SubdiffSum.lean                                 # Sum rule qualification
│   ├── Lagrange.lean                                   # Attainment, sensitivity and missing hypotheses
│   ├── Fenchel.lean                                    # Dual optimizer and adjoint sign
│   ├── Minimax.lean                                    # Matching pennies
│   ├── NormalCone.lean                                 # Crossed axes, convex sets and polar signs
│   ├── Coderivative.lean                               # Graph transform and inverse adjoint
│   ├── FirstOrder.lean                                 # Failed and redundant constraint qualifications
│   ├── ConvexKKT.lean                                  # Convexity and affine restrictions
│   ├── VariationalInequality.lean                       # Positive steps, product cones and distinct objectives
│   ├── ProjectedGradient.lean                          # Feasibility, index zero and squared distance
│   ├── GradientDescent.lean                            # Oscillation and nonoptimal stationary points
│   ├── Subgradient.lean                                # Averaging and zero bounds
│   ├── Proximal.lean                                   # Projection and threshold endpoints
│   ├── ProximalGradient.lean                           # Lasso and step restrictions
│   ├── AcceleratedGradient.lean                        # Potential, tolerance and nonmonotonicity
│   ├── Newton.lean                                     # Simple and multiple roots
│   ├── LineSearch.lean                                 # Full steps and indefinite Hessians
│   ├── Monotone.lean                                   # Reflections and fixed points
│   ├── ADMM.lean                                       # Consensus and subproblem nonattainment
│   ├── SecondOrderConditions.lean                      # Active inequalities with zero multipliers
│   ├── QuadraticGrowth.lean                            # Strict minima with and without quadratic growth
│   ├── LinearProgram.lean                              # LP certificates and infeasible or unbounded problems
│   ├── QuadraticProgram.lean                           # Singular objectives and multiplier signs
│   ├── ConicProgram.lean                               # Orthant, strict feasibility and duality
│   ├── SecondOrderProgram.lean                         # Norm epigraphs, rotated constraints and products
│   ├── SemidefiniteProgram.lean                        # Trace constraints and infeasible slacks
│   ├── InteriorPoint.lean                              # LP centrality, the first step and boundary failures
│   ├── SecondOrderBarrier.lean                         # Lorentz determinant, derivative and gap
│   ├── SemidefiniteBarrier.lean                        # Log determinant, positivity and trace gap
│   ├── TangentProduct.lean                             # Common-step product tangents and zero dimensions
│   ├── ComplementarityLineality.lean                   # Coupled and single-boundary translations
│   ├── ComplementarityRegularTangent.lean              # Clarke directions and excluded rays
│   ├── RegularCoderivative.lean                        # Graph signs, frames and the scalar ray
│   ├── LimitingCoderivative.lean                       # Boundary segments versus endpoint pairs
│   ├── VertexCoderivative.lean                         # Mixed weights and nonconvexity
│   ├── ComplementarityNormal.lean                      # Polarity, lineality and reflected normals
│   ├── ComplementarityLimitingNormal.lean              # Normal inclusions and exact vertex cases
│   ├── StochasticSubgradient.lean                      # Unbiased samples, adaptedness and biased draws
│   ├── Robust.lean                                     # Extremal coefficients and sample-only failure
│   ├── IntegerProgram.lean                             # Knapsack gap and valid versus invalid pruning
│   ├── GlobalSearch.lean                               # Evaluation counts and nonzero approximation error
│   ├── Pareto.lean                                     # Zero weights and unsupported efficient points
│   ├── QuadraticControl.lean                           # State elimination, iteration and loss of uniqueness
│   ├── PreimageBound.lean                              # Regular and degenerate square maps
│   ├── PreimageTangent.lean                            # Lifting and criticality counterexamples
│   ├── NormalMultiplier.lean                           # Unique and nonunique normal multipliers
│   ├── Preimage.lean                                   # Parabola and a failed range condition
│   ├── SecondSupport.lean                              # Vertex orthogonality and interior support
│   ├── SecondSupportBoth.lean                          # Signed support and coupled curvature
│   ├── SecondSupportBoundary.lean                      # Reflected rays and moving partners
│   ├── Merit.lean                                      # Zero set and positive minimum
│   ├── JordanInequality.lean                           # Operator bound and non-cone failure
│   ├── MeritAuxiliary.lean                             # Singular root solutions
│   ├── MeritRoot.lean                                  # Displacement bound and the corner at zero
│   ├── MeritDerivative.lean                            # Gradients on the ray and singular boundary
│   ├── MeritGradient.lean                              # Continuity despite the auxiliary selection
│   ├── MeritFormulas.lean                              # Explicit gradients and a singular inverse
│   ├── MeritPairing.lean                               # Zero pairing and strict positivity
│   ├── MeritStationarity.lean                          # Stationary counterexample and descent
│   ├── Smoothing.lean                                  # Limits, derivative obstruction and sharp error
│   ├── UniformBlock.lean                               # Block quantifiers and scale dependence
│   ├── PowerPenalty.lean                               # Fractional powers and the scalar axis
│   ├── PenaltyScale.lean                               # Thresholds and exponent checks
│   ├── PowerPenaltyBound.lean                          # Exact solves and feasible shifts
│   ├── PenaltyUpdate.lean                              # Both parameter paths and the threshold
│   ├── PenaltyStep.lean                                # Current-equation solves and stopping
│   ├── IntegratedProjection.lean                       # Nearest-point QP, KKT and projected steps
│   ├── IntegratedReformulation.lean                    # SOC height, projection and shifted QP
│   ├── IntegratedBarrier.lean                          # Newton solve, weak duality and tolerance
│   ├── IntegratedConic.lean                            # Shared SOCP and SDP optimality certificate
│   ├── IntegratedComplementarity.lean                  # Projection, zero merit and conditional penalty bound
│   ├── Cone.lean                                       # Boundary cases and counterexamples
│   ├── Moreau.lean                                     # Polar signs and orthant projections
│   ├── Product.lean                                    # Empty, single and heterogeneous blocks
│   ├── Farkas.lean                                     # Feasible and infeasible systems
│   ├── PositiveSemidefinite.lean                       # Zero, rank-one and indefinite matrices
│   ├── PSDSpectral.lean                                # Repeated eigenvalues and projection
│   ├── Jordan.lean                                     # Both products, nonassociativity and complementarity
│   ├── SecondOrder.lean                                # Spectral calculus and derivative tests
│   ├── Tangent.lean                                    # Positive steps and first-order cases
│   ├── ProjectionSecondDerivative.lean                 # Parabolic limits and thresholds
│   └── SecondOrderTangent.lean                         # Curvature and second-order cases
├── docs/
│   ├── boyd-vandenberghe-2004.md                       # Book sections, assumptions and replay commands
│   └── theorem-index.md                                # Results, assumptions, boundary cases and replay commands
├── Wanted/                                             # Open research goals stated with def_wanted and proof_wanted
└── Examples/
    ├── ChenYeZhangZhou2019.lean                        # Tangents, second-order optimality and Example 5.1
    ├── BoydVandenberghe2004.lean                       # Convex optimization models and certificates
    └── NguyenAlcantaraHaoChen2025.lean                 # Spectral identities and exact penalty solutions
```

- Keep `Optimlib/Cone/Projection.lean` independent of SOC modules.
- Derive the SOC projection criterion in `Complementarity.lean` from the general projection theorem and `SelfDuality.lean`.
- Keep `Wanted/`, `OptimlibTest/` and `Examples/` out of the library's import graph.
- Use only `import Optimlib` in paper examples and public API tests to check that `Optimlib.lean` exports the required results.
