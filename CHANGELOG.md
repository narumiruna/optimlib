## 0.3.0

### Minor Changes

- Bound small primal and dual SDP margins when a vector or matrix witness is near a rational subspace selected after sampling. Support arbitrary real height limits of at least one and a joint dimension and height budget.

- Bound the number of rational subspaces of bounded height with a constant independent of both dimensions. Add uniform shifted Gaussian and determinant estimates, and count integer subgroups of a given finite index.

- Bound the exponent loss from fixed SDP coefficients on both record schedules. Use the input weights with exact or rounded exponents and keep the last label exponent exact.

- Bound the probability of a fresh row landing in a short interval for both SDP witness schedules. Construct integer directions for the two auxiliary grids, compare the original and split probabilities, and bound the residual of the vector measurement test.

- Bound the number of integer labels in short intervals and prove uniqueness at the final stage of both SDP witness schedules. Add record probability summation under explicit counting assumptions and comparisons between sufficient precision bounds.

- Count minor keys for rational subspaces by their projected integer lattices. Supply a common finite set of keys and a uniform bound on every label for the two SDP record schedules.

- Construct a single pivot order for all stages of an SDP record. Bound the number of retained positions and the error after correcting the pivot columns on both schedules.

- Add submodularity for penalized rational subspace costs, record schedules for dense SDP witnesses, low-height event bounds, and a finite sampling bound for row tests with candidate covers.

- Bound the probability of fitting rational row models to independent finite samples without an assumed candidate cover. Include shared and separate parameter blocks, nonuniform row laws, and counts for label tables restricted to a fixed number of positions.

- Add shared affine measurements and simultaneous rational LDL factorizations for finite samples. Bound the projected minors, pivot ratios, operator norms and polynomial degrees used by the SDP record schedules.

- Derive normalized slack and matrix product bounds for both SDP margins. Construct positive definite stage matrices on the full grid and bound the variables used by each rational factor column.

- Bound the probability of small primal and dual SDP margins on the full grid when a witness belongs to a fixed subspace or has sparse support. Add pivoted Schur complement estimates and joint rational predictors for grid entries.

- Prove the primal and dual high-cost probability bounds on the symmetric grid, including the short directions, integer rounding and disjoint-translate count. Use these bounds directly in the record precision estimates.

## 0.2.0

### Minor Changes

- Bound SDP margins on dense rational grids at linear precision. Add restricted
  margin witnesses, conditional moment estimates, rational subspace heights and
  scale selection results. Characterize inexact proximal steps for the zero
  function.

- Bound the probability of an SDP matrix witness near a fixed subspace.
  Add affine slice coordinates, vector margin transfer bounds, and an exact
  count of rational subspaces of height below the square root of two.

- Bound the probability of fitting integer grid entries by rational functions
  of shared parameters. Add strict polynomial sign counts and a conditional
  bound for both SDP pivot cases.

- Add primal and dual semidefinite feasibility margins and a characteristic polynomial test for positive semidefiniteness. Bound small margins under discrete perturbations and prove tail and moment bounds for adaptive sign tests.

## 0.1.0

### Minor Changes

- Extend KKT theory with Fritz John and approximate stationarity, Abadie and Guignard qualifications, multiplier sets, affine QP certificates, directional second-order necessity under MFCQ, convex subgradient conditions and Robinson strong regularity. ([#37](https://github.com/narumiruna/optimlib/pull/37) by [@narumiruna](https://github.com/narumiruna))

- Add LP bases and extreme points, two-phase simplex with Bland termination, dual simplex, revised updates and fixed-basis sensitivity bounds. ([#37](https://github.com/narumiruna/optimlib/pull/37) by [@narumiruna](https://github.com/narumiruna))

- Prove finite stopping for a revised inexact second-order cone penalty method, directional KKT and bilevel sensitivity, geometric Douglas–Rachford and ADMM rates for piecewise linear-quadratic objectives, and homogeneous conic certificates with splitting guarantees. ([#39](https://github.com/narumiruna/optimlib/pull/39) by [@narumiruna](https://github.com/narumiruna))

## 0.0.1

### Patch Changes

- Use `coneProjection_sub_eq_iff` to test complementarity by projecting the difference of two points. Specialize this test to the self-dual second-order cone. [Original PR #1](https://github.com/narumiruna/optimlib/pull/1) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Compute second-order cone projections and their right directional derivatives from spectral formulas. Use the Fischer–Burmeister residual to test complementarity. [Original PR #2](https://github.com/narumiruna/optimlib/pull/2) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Test first- and second-order tangency to the second-order cone complementarity set using directional derivatives of the projection, including at the origin. [Original PR #3](https://github.com/narumiruna/optimlib/pull/3) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Define `minimizers` and `optimalValue` for constrained problems. Characterize nearest points on nonempty closed convex sets and relate cone projections to optimality. [Original PR #4](https://github.com/narumiruna/optimlib/pull/4) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Decompose vectors using Moreau’s identity, project onto product cones block by block and use Farkas’ lemma to certify infeasibility of nonnegative linear systems. [Original PR #5](https://github.com/narumiruna/optimlib/pull/5) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Prove existence of minimizers from compact sublevels and recover closed proper convex functions by biconjugation. Add a subgradient sum rule and descent bounds for smooth objectives. [Original PR #6](https://github.com/narumiruna/optimlib/pull/6) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Project symmetric matrices onto the positive semidefinite cone by clipping negative eigenvalues. Prove uniqueness of the positive semidefinite square root and relate trace complementarity to a zero matrix product. [Original PR #7](https://github.com/narumiruna/optimlib/pull/7) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Bound objective gaps for gradient and projected gradient descent. For nonsmooth convex objectives, `subgradient_average_rate` bounds the gap at the average of the sampled iterates. [Original PR #8](https://github.com/narumiruna/optimlib/pull/8) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Prove dual attainment under Slater and Fenchel–Rockafellar conditions. Identify convex normals with subgradients of the indicator function and compute coderivatives from graph normals. [Original PR #9](https://github.com/narumiruna/optimlib/pull/9) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Obtain KKT multipliers at local minimizers under MFCQ and prove uniqueness under LICQ. Express variational inequalities as projection equations and, on cones, as complementarity conditions. [Original PR #10](https://github.com/narumiruna/optimlib/pull/10) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Bound the objective gap for accelerated proximal gradient and prove local quadratic convergence for Newton’s method. Characterize Douglas–Rachford fixed points and prove residual convergence for two-block ADMM. [Original PR #11](https://github.com/narumiruna/optimlib/pull/11) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Test the Lagrangian Hessian on the critical cone to prove second-order necessary conditions and sufficient conditions for quadratic growth. Add optimality certificates for linear, quadratic and conic programs. [Original PR #12](https://github.com/narumiruna/optimlib/pull/12) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Bound the number of short-step iterations needed to reach a target duality gap in a linear program. Derive centrality gap formulas for second-order and semidefinite cones. [Original PR #13](https://github.com/narumiruna/optimlib/pull/13) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Check first- and second-order tangency to finite products of second-order cone complementarity sets one block at a time. Identify the directions that preserve the tangent sets under translation. [Original PR #14](https://github.com/narumiruna/optimlib/pull/14) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Compute regular and limiting coderivatives of the second-order cone projection, including at the vertex. Characterize regular, limiting and Clarke normals to the complementarity set. [Original PR #15](https://github.com/narumiruna/optimlib/pull/15) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Verify error bounds for stochastic subgradients and Lipschitz global search, and certify branch-and-bound results. Add robust constraint reformulations, Pareto optimality tests and quadratic tracking guarantees. [Original PR #16](https://github.com/narumiruna/optimlib/pull/16) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Derive a second-order necessary condition for optimization with second-order cone complementarity constraints. Under the stated regularity condition, the regular, limiting and Clarke multipliers coincide and are unique. [Original PR #17](https://github.com/narumiruna/optimlib/pull/17) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Prove continuous differentiability of the Fischer–Burmeister merit function for second-order cones. Give conditions under which stationarity implies complementarity and construct a descent direction. [Original PR #20](https://github.com/narumiruna/optimlib/pull/20) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Bound the error of exact solutions to smoothed power penalty equations. Show why an infinite run of the prescribed parameter updates cannot satisfy both parameter limits required by the convergence theorem. [Original PR #21](https://github.com/narumiruna/optimlib/pull/21) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Verify convex reformulations for geometric programs, entropy maximization and other textbook models. Prove Newton step estimates and path-following bounds for orthant, Lorentz and semidefinite barriers. [Original PR #25](https://github.com/narumiruna/optimlib/pull/25) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Use Hoffman bounds to estimate distance to feasibility and facial reduction to recover dual attainment in reduced conic programs. Add results on monotone splitting, variational inequalities, semismooth Newton methods, integer optimization and symmetric cones. [Original PR #26](https://github.com/narumiruna/optimlib/pull/26) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Compute directional derivatives, subdifferentials, support functions and conjugates in finite dimensions. Construct subgradient iterates with an average-gap bound for globally Lipschitz convex functions. [Original PR #30](https://github.com/narumiruna/optimlib/pull/30) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Use Fenchel gaps to certify approximate solutions and bound errors in inexact proximal steps. Add smoothing and mirror descent estimates and relate perturbations to changes in the optimal value. [Original PR #31](https://github.com/narumiruna/optimlib/pull/31) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Prove rates for restarted proximal gradient, primal-dual splitting and Frank–Wolfe methods. Give conditions for finite identification of active sets and matrix rank, and certify safe screening in Lasso. [Original PR #32](https://github.com/narumiruna/optimlib/pull/32) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

- Bound convergence rates for backtracking ISTA and FISTA, coordinate descent, SVRG and SAGA. Certify Lasso screening and verify singular value thresholding for matrix completion. [Original PR #33](https://github.com/narumiruna/optimlib/pull/33) ([#34](https://github.com/narumiruna/optimlib/pull/34) by [@narumiruna](https://github.com/narumiruna))

