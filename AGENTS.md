# optimlib guidelines

## Repository structure

Library and public API checks:

```text
optimlib/
├── Optimlib.lean                                       # Public entry point
├── Optimlib/                                           # Reusable results by mathematical concept
│   ├── Problem/
│   │   ├── IntegralPolyhedron.lean                     # Integer embeddings and the hull condition
│   │   ├── HoffmanKruskal.lean                         # Integrality for every integer right-hand side
│   │   ├── IntegerHull.lean                            # Recession bounds and integral linear optima
│   │   ├── IntegerHullSlack.lean                       # Standard form and the sign of the dual multipliers
│   │   ├── IntegerAttainment.lean                      # Bounded remainders and integer optima
│   │   ├── Incidence.lean                              # Directed edges, balance and total unimodularity
│   │   ├── IntegralFlow.lean                           # Minimum cost under integer capacities
│   │   ├── Assignment.lean                             # Allowed edges and perfect matchings
│   │   ├── CuttingPlane.lean                           # Valid rounding and relaxation bounds
│   │   ├── ParametricQuadratic.lean                    # Quadratic minimization above a moving bound
│   │   ├── ExactPenalty.lean                           # Optimal faces, penalty thresholds and repair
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
│   │   ├── PolyhedralVertex.lean                       # Active kernels and nonsingular submatrices
│   │   ├── HomogeneousPolyhedron.lean                  # Generator lifts and slices at heights zero and one
│   │   ├── MinkowskiWeyl.lean                          # Finite polyhedral representations
│   │   ├── PolyhedralSlice.lean                        # Lineality and vertices of an orthogonal slice
│   │   ├── Bregman.lean                                # Three-point estimate and Euclidean specialization
│   │   ├── RelativeInterior.lean                       # Images and intersections of relative interiors
│   │   ├── SubdiffRelative.lean                        # Relative-interior sum and linear chain rules
│   │   ├── ConjugateClosed.lean                        # Closed conjugates and subgradient inversion
│   │   ├── Recession.lean                              # Recession directions, rays and boundedness
│   │   ├── ClosedLinearImage.lean                      # Kernel directions and closed images
│   │   ├── RecessionFunction.lean                      # Support formula, bounded levels and attainment
│   │   ├── InfimalConvolution.lean                     # Decompositions, conjugates and exactness
│   │   ├── Polyhedron.lean                             # Finite half-space systems and recessions
│   │   ├── PolyhedralImage.lean                        # Elimination of coordinates and linear images
│   │   ├── PolyhedralFunction.lean                     # Affine maxima and polyhedral conjugates
│   │   ├── PolyhedralGraph.lean                        # Subgradient graphs as finite unions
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
│   │   ├── TotallyUnimodular.lean                      # Signed rows, minors and integer solutions
│   │   ├── GeneralizedJacobian.lean                    # Derivative limits and their convex hull
│   │   ├── Semismooth.lean                             # Uniform remainders and directional limits
│   │   ├── DirectionalJacobian.lean                    # Clarke selections along a direction
│   │   ├── SemismoothCalculus.lean                     # Linear combinations and smooth inner maps
│   │   ├── Kuhn.lean                                   # Ordered grid cells and their facets
│   │   ├── KuhnChain.lean                              # Representation by permutation walks
│   │   ├── KuhnAdjacency.lean                          # Incident cells and boundary openings
│   │   ├── KuhnCounting.lean                           # Parity from counting marked facets
│   │   ├── Sperner.lean                                # Fully labelled simplices and a shrinking cluster
│   │   ├── Brouwer.lean                                # Fixed points on compact convex sets
│   │   ├── Averaged.lean                               # Averaged and firm maps, residual bounds and limits
│   │   ├── OnePointExtension.lean                      # Same-constant extension in a Hilbert space
│   │   ├── Descent.lean                                # First-order bounds and the descent lemma
│   │   ├── Jordan/
│   │   │   ├── Operators.lean                          # Multiplication maps and the cyclic commutator
│   │   │   ├── Peirce.lean                             # Weights, projections and product rules
│   │   │   ├── SpectralIdempotents.lean                # Orthogonal systems and their spectral sums
│   │   │   ├── SpectralPowers.lean                     # Powers and the associative cyclic subspace
│   │   │   ├── Spectral.lean                           # Spectral decomposition without primitivity
│   │   │   ├── Primitive.lean                          # Splitting idempotents
│   │   │   ├── Frame.lean                              # Primitive frames and the Peirce one-space
│   │   │   ├── JointPeirce.lean                        # Joint decomposition and multiplication weights
│   │   │   ├── Quadratic.lean                          # Quadratic representation and polarization
│   │   │   ├── Fundamental.lean                        # Joint eigenvalues, inverse and fundamental formula
│   │   │   └── Trace.lean                              # Frame multiplicity, trace, determinant and rank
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
│   │   ├── FacialReduction.lean                        # Certificates, termination and relative Slater
│   │   ├── ReducedConic.lean                           # Primal images and reduced dual attainment
│   │   ├── Lagrange.lean                               # Gap, saddle and sensitivity certificates
│   │   ├── Slater.lean                                 # Conic inequalities and strict feasibility
│   │   ├── AffineBound.lean                            # Affine Farkas and relative domain separation
│   │   ├── AffineSlater.lean                           # Mixed Slater multipliers and sensitivity
│   │   ├── SProcedure.lean                             # A single quadratic constraint and PSD certificates
│   │   ├── Fenchel.lean                                # Fenchel–Rockafellar dual attainment
│   │   ├── Conic.lean                                  # Conic duality and attainment under strict feasibility
│   │   └── Minimax.lean                                # Finite games on probability simplices
│   ├── Variational/
│   │   ├── SetLimit.lean                               # Sequential inner and outer set limits
│   │   ├── GraphLimit.lean                             # Graph convergence, inversion and semicontinuity
│   │   ├── NormalLimit.lean                            # Local truncation and closed limiting normals
│   │   ├── EpiConvergence.lean                         # Epigraph limits and recovery sequences
│   │   ├── EpiMinimizers.lean                          # Values and approximate minimizers under epi limits
│   │   ├── NonconvexSubdiff.lean                       # Regular, limiting and horizon subgradients
│   │   ├── NormalIntersection.lean                     # Qualified limiting normals to an intersection
│   │   ├── SubdiffCalculus.lean                        # Qualified inclusion for sums
│   │   ├── MetricRegularity.lean                       # Regularity, subregularity and inverse stability
│   │   ├── AubinNormal.lean                            # Normal bounds and the coderivative norm
│   │   ├── AubinCriterion.lean                         # Aubin criterion and exact modulus
│   │   ├── SecondSubderivative.lean                    # Second difference quotients and epi recovery
│   │   ├── NaturalResidual.lean                        # Projection and cone residuals for VIs
│   │   ├── StrongVI.lean                               # Projection contraction and two-sided error bounds
│   │   ├── VIExistence.lean                            # Existence on compact convex sets
│   │   ├── MaximalMonotone.lean                        # Minty correspondence and maximal subdifferentials
│   │   ├── CyclicMonotone.lean                         # Closed chains and the Rockafellar potential
│   │   ├── MaximalCyclic.lean                          # Maximal cyclic monotonicity and convex subgradients
│   │   ├── Hoffman.lean                                # Uniform mixed linear error and sensitivity bounds
│   │   ├── NormalCone.lean                             # Regular, limiting and Clarke geometry
│   │   ├── TangentAddition.lean                        # Adding a moving-base direction to a tangent
│   │   ├── PreimageBound.lean                          # Local error bound from moving-base tangents
│   │   ├── PreimageTangent.lean                        # Lifting directions and accelerations
│   │   ├── ConvexNormal.lean                           # Indicators and projection optimality
│   │   ├── Coderivative.lean                           # Graph normals and coordinate changes
│   │   ├── Monotone.lean                               # Resolvents and Douglas–Rachford fixed points
│   │   └── Inequality.lean                             # VI and fixed points of projected steps
│   ├── Complementarity/
│   │   ├── SemismoothResidualFamily.lean               # Linear models for composed residuals
│   │   ├── SemismoothResidual.lean                     # Natural residuals and local Newton convergence
│   │   ├── PMatrix.lean                                # Principal minors and positive coordinate products
│   │   ├── Linear.lean                                 # Linear complementarity and sensitivity
│   │   ├── LCPExistence.lean                           # P-matrix solvability via a bounded VI
│   │   ├── LCPResidual.lean                            # Global and compatible-cell error bounds
│   │   └── Problem.lean                                # Cone complementarity and constrained optimization
│   ├── Optimality/
│   │   ├── SemismoothKKT.lean                          # Block linearizations for cone KKT systems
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
│   │   ├── FirmJacobian.lean                           # Bounds for derivatives and generalized Jacobians
│   │   ├── SemismoothNewtonFamily.lean                 # Uniform inverse bounds and local rates
│   │   ├── SemismoothNewton.lean                       # Bouligand and Clarke matrix selections
│   │   ├── Wolfe.lean                                  # Strong Wolfe steps and the Zoutendijk estimate
│   │   ├── QuasiNewton.lean                            # BFGS, inverse DFP and guarded SR1
│   │   ├── TrustRegion.lean                            # Cauchy decrease and acceptance
│   │   ├── LinearCG.lean                               # Conjugate directions and finite termination
│   │   ├── InexactNewton.lean                          # Forcing errors and local rates
│   │   ├── WorkingSetRows.lean                         # Adjoints and independence of gradient rows
│   │   ├── ActiveSetQP.lean                            # Blocking steps and deletion of constraints
│   │   ├── QuadraticPenalty.lean                       # Exact solves and feasible cluster points
│   │   ├── AugmentedLagrangian.lean                    # Equality multipliers and residuals
│   │   ├── SequentialQuadratic.lean                    # Zero-step certificates and Newton equivalence
│   │   ├── Extragradient.lean                          # Two projections and last-iterate convergence
│   │   ├── MirrorProx.lean                             # Bregman steps and the averaged weak VI gap
│   │   ├── EntropyMirrorProx.lean                      # Entropy geometry on one and two simplices
│   │   ├── MoreauEnvelope.lean                         # Moreau identity, gradient and distance
│   │   ├── DouglasRachford.lean                        # Orbit, shadow and inclusion limits
│   │   ├── ADMMSplitting.lean                          # Dual orbit and primal image convergence
│   │   ├── HalfspaceCorrection.lean                    # Most violated rows and geometric distance bounds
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
│   │   │   ├── JordanOrthantBarrier.lean               # Coordinate logarithms and inverse squares
│   │   │   ├── JordanSOCBarrier.lean                   # Trace factor and the scalar ray
│   │   │   ├── JordanPSDBarrier.lean                   # Spectral inverse and matrix congruence
│   │   │   ├── JordanBarrier.lean                      # Barrier degree from a spectral gradient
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
│       ├── Polyhedral.lean                             # Dual generation and integer ray generators
│       ├── Face.lean                                   # Minimal, exposed and support faces in their spans
│       ├── Projection.lean                             # Projection, dual complementarity and nonexpansiveness
│       ├── Moreau.lean                                 # Polar cone, Moreau decomposition and orthant
│       ├── Product.lean                                # Finite Euclidean products of cones
│       ├── Farkas.lean                                 # Closed finitely generated cones and certificates
│       ├── Symmetric/
│       │   ├── Squares.lean                            # Self-dual cone of squares and spectral positivity
│       │   ├── Projection.lean                         # Spectral truncation and complementarity
│       │   ├── Homogeneity.lean                        # Quadratic maps between interior points
│       │   ├── Faces.lean                              # Exposed faces indexed by idempotents
│       │   ├── JordanOrthant.lean                      # Coordinate product and basis frame
│       │   ├── JordanSOC.lean                          # Lorentz frames and scalar normalization
│       │   ├── JordanPSDFrame.lean                     # Rank-one projectors and matrix spectral maps
│       │   ├── JordanPSD.lean                          # Matrix trace, determinant and positive part
│       │   └── Models.lean                             # Complementary positive and negative spectral parts
│       ├── PositiveSemidefinite/
│       │   ├── AbsFrame.lean                           # Matrix absolute value in orthogonal coordinates
│       │   ├── AbsDerivative.lean                      # Spectral differences and the kernel block
│       │   ├── ProjectionRemainder.lean                # Uniform quadratic error at nonsingular endpoints
│       │   ├── ProjectionSemismooth.lean               # PSD projection and fixed-frame Clarke entries
│       │   ├── FaceMap.lean                            # Rectangular lifting and compression
│       │   ├── Face.lean                               # PSD faces, supports and positive definiteness
│       │   ├── Basic.lean                              # Real symmetric matrices, trace pairing and self-duality
│       │   ├── Spectral.lean                           # Projection and the unique PSD square root
│       │   ├── MatrixFractional.lean                   # PSD block representation and convexity
│       │   ├── ConicProgram.lean                       # Trace gaps and SDP certificates
│       │   └── Jordan.lean                             # Symmetrized product and trace complementarity
│       └── SecondOrder/
│           ├── SpectralSemismoothGeometry.lean         # Frames and scalar slices
│           ├── SpectralSemismoothEstimate.lean         # Remainder bound in rotating frames
│           ├── SpectralSemismooth.lean                 # Scalar to SOC transfer and order cap
│           ├── ProjectionSemismooth.lean               # Quadratic estimate for the SOC projection
│           ├── ProjectionJacobianDeriv.lean            # Classical derivatives in the open regions
│           ├── ProjectionJacobian.lean                 # Bouligand and Clarke cases at all points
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
│   ├── TotallyUnimodular.lean                          # Signed rows and non-unit minors
│   ├── PolyhedralVertex.lean                           # Duplicate rows and a tight nonvertex
│   ├── PolyhedralCone.lean                             # Balancing a cut and an irrational line
│   ├── MinkowskiWeyl.lean                              # Empty point sets, intervals and recession directions
│   ├── PolyhedralSlice.lean                            # A strip with no extreme points
│   ├── HoffmanKruskal.lean                             # Unbounded sets and the all-right-hand-sides condition
│   ├── IntegerHull.lean                                # Linear minima and fractional optimizers
│   ├── IntegerAttainment.lean                          # Attainment with a positive relaxation gap
│   ├── IntegralFlow.lean                               # Loops, parallel edges and insufficient capacity
│   ├── CuttingPlane.lean                               # One strict improvement and one constant bound
│   ├── JordanFrame.lean                                # Peirce products and the fundamental formula
│   ├── JordanSpectral.lean                             # Repeated coefficients and incomplete systems
│   ├── JointPeirce.lean                                # Diagonal and transverse spaces
│   ├── JordanTrace.lean                                # Frame multiplicity and scaled inner products
│   ├── SymmetricCone.lean                              # Spectral projection and feasibility
│   ├── Homogeneity.lean                                # Interior transport and a boundary obstruction
│   ├── SymmetricFaces.lean                             # Support idempotents and the empty face
│   ├── JordanOrthant.lean                              # Coordinate inversion and zero degree
│   ├── JordanSOC.lean                                  # Scalar and nonscalar barrier normalizations
│   ├── JordanPSD.lean                                  # Rotated frames and singular determinants
│   ├── SymmetricModels.lean                            # Three spectral tests and two semismooth maps
│   ├── IntegratedAssignmentBound.lean                  # Integral optimum and exact assignment distance
│   ├── IntegratedJordanFace.lean                       # Compression, Peirce spaces and projection
│   ├── Assignment.lean                                 # Forbidden edges and integral assignment costs
│   ├── GeneralizedJacobian.lean                        # Linear maps and a cusp with empty Jacobian
│   ├── Semismooth.lean                                 # Cancellation and fractional order
│   ├── DirectionalJacobian.lean                        # Directional selection on a crease
│   ├── SemismoothNewton.lean                           # Bouligand versus Clarke regularity
│   ├── SpectralSemismooth.lean                         # Repeated eigenvalues and the order cap
│   ├── SOCSemismooth.lean                              # Mixed directions and the vertex
│   ├── AbsDerivative.lean                              # Kernel compression and rotated frames
│   ├── PSDSemismooth.lean                              # Crossing eigenvalues and the singular endpoint
│   ├── SemismoothResidual.lean                         # Two cones and a failed chain equality
│   ├── SemismoothKKT.lean                              # Regular and singular boundary systems
│   ├── FacialReduction.lean                            # Zero faces and redundant equations
│   ├── PSDFace.lean                                    # Two necessary cuts and tilted supports
│   ├── ReducedConic.lean                               # Strict dual inclusion and rank loss
│   ├── ReducedSDPPath.lean                             # Starting decrement and lifted feasibility
│   ├── Wolfe.lean                                      # Curvature failure and vanishing angles
│   ├── QuasiNewton.lean                                # Secant equations and indefinite SR1 updates
│   ├── TrustRegion.lean                                # Model acceptance and nonpositive curvature
│   ├── LinearCG.lean                                   # Two-step solve and zero denominator
│   ├── InexactNewton.lean                              # Exact steps and fixed forcing
│   ├── ActiveSetQP.lean                                # Blocking, zero steps and negative multipliers
│   ├── QuadraticPenalty.lean                           # Feasibility versus finite penalties
│   ├── AugmentedLagrangian.lean                        # Multiplier signs and nonunique primal solutions
│   ├── SequentialQuadratic.lean                        # Equality linearization and indefinite models
│   ├── IntegratedSplittingVI.lean                      # One SOC optimum via splitting, VI and Newton
│   ├── SetLimit.lean                                   # Alternating, vertical and escaping graphs
│   ├── NormalLimit.lean                                # Truncation boundaries and missing endpoints
│   ├── EpiConvergence.lean                             # Moving indicators and escaping minimizers
│   ├── NonconvexSubdiff.lean                           # Discontinuous values and nonconvex slopes
│   ├── SubdiffCalculus.lean                            # Strict inclusion and a tangent intersection
│   ├── MetricRegularity.lean                           # Sharp moduli and the locally closed graph condition
│   ├── SecondSubderivative.lean                        # Critical directions and moving recovery paths
│   ├── VariationalBridges.lean                         # Hoffman and relative-interior specializations
│   ├── VIResidual.lean                                 # Feasible starts, sharp bounds and a flat field
│   ├── Sperner.lean                                    # Grid endpoints, adjacency and parity
│   ├── VIExistence.lean                                # Fixed points, compactness and continuity
│   ├── LinearComplementarity.lean                      # P-matrix tests and the nonmonotone shear
│   ├── LCPResidual.lean                                # Feasibility and incompatible cells
│   ├── Extragradient.lean                              # Rotation and critical step size
│   ├── MirrorProx.lean                                 # Predictor averages and the step threshold
│   ├── EntropyMirrorProx.lean                          # Positive centers and boundary comparisons
│   ├── IntegratedParametricVI.lean                     # Solution stability versus convergence of VI iterates
│   ├── Averaged.lean                                   # Relaxation, reflection and translation
│   ├── OnePointExtension.lean                          # Finite data and a punctured Hilbert space
│   ├── MaximalMonotone.lean                            # Empty graphs, Minty inverse and zero step
│   ├── CyclicMonotone.lean                             # Rotation, empty graph and multivalued potentials
│   ├── Hoffman.lean                                    # Active rows, nonunit constants and inconsistency
│   ├── SubdiffRelative.lean                            # Transverse axes and chain rule failure
│   ├── Recession.lean                                  # Reversible directions and nonclosed projection
│   ├── RecessionFunction.lean                          # Translated ray and empty sublevels
│   ├── InfimalConvolution.lean                         # Exact squares and unattained exponential
│   ├── Polyhedron.lean                                 # Elimination, empty and one-sided systems
│   ├── PolyhedralFunction.lean                         # Absolute value and nonconvex subgradient graph
│   ├── MoreauEnvelope.lean                             # Reciprocal scale, Huber function and open ray
│   ├── DouglasRachford.lean                            # Unbounded drift on parallel lines
│   ├── ADMMSplitting.lean                              # Initial multiplier and noninjective primal block
│   ├── HalfspaceCorrection.lean                        # Tied rows and a stalled selection
│   ├── ExactPenalty.lean                               # Threshold cases and nonattainment
│   ├── IntegratedRelativeSplitting.lean                # Relative sum rule and splitting on axes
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
│   ├── optimization-foundations.md                     # Source results, assumptions and counterexamples
│   ├── boyd-vandenberghe-2004.md                       # Book sections, assumptions and replay commands
│   └── theorem-index.md                                # Results, assumptions, boundary cases and replay commands
├── Wanted/                                             # Open research goals stated with def_wanted and proof_wanted
└── Examples/
    ├── Schrijver1986.lean                              # An assignment with and without a perfect matching
    ├── FarautKoranyi1994.lean                          # Two nearest points with different cost scales
    ├── SunSun2002.lean                                 # A trace SDP and local KKT convergence
    ├── DrusvyatskiyWolkowicz2017.lean                  # Nonattainment before facial reduction
    ├── NocedalWright2006.lean                          # CG and BFGS on the same quadratic
    ├── RockafellarWets1998.lean                        # Epi limits and exact sensitivity of a moving ray
    ├── Nemirovski2004.lean                             # Entropy Mirror-Prox on a two-by-two game
    ├── BauschkeCombettes2017.lean                      # A splitting limit distinct from its shadow
    ├── Hoffman1952.lean                                # Linear measurements and coefficient dependence
    ├── Rockafellar1970.lean                            # Interval distance from infimal convolution
    ├── ChenYeZhangZhou2019.lean                        # Tangents, second-order optimality and Example 5.1
    ├── BoydVandenberghe2004.lean                       # Convex optimization models and certificates
    └── NguyenAlcantaraHaoChen2025.lean                 # Spectral identities and exact penalty solutions
```

- Keep `Optimlib/Cone/Projection.lean` independent of SOC modules.
- Derive the SOC projection criterion in `Complementarity.lean` from the general projection theorem and `SelfDuality.lean`.
- Keep `Wanted/`, `OptimlibTest/` and `Examples/` out of the library's import graph.
- Use only `import Optimlib` in paper examples and public API tests to check that `Optimlib.lean` exports the required results.
