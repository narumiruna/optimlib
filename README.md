# optimlib

A Lean 4 library for optimization theory built on Mathlib. Use it to prove
that a solution exists, certify a candidate or bound an algorithm's error.
The library covers convex analysis, duality, constrained optimality, conic
programs, iterative methods and applications. It also formalizes the geometry
of second-order cone complementarity problems.

The [optimization foundations guide](docs/optimization-foundations.md) connects
source results to the Lean API. For example, it shows why a splitting method's
fixed point can differ from the solution and when a constraint violation
bounds the distance to feasibility. It also distinguishes convergence of
[approximate solutions under perturbations](Examples/RockafellarWets1998.lean)
from a [gap bound for averaged predictions](Examples/Nemirovski2004.lean).
Use the [SOC example](OptimlibTest/IntegratedSplittingVI.lean) to compare local
Newton convergence with global projection methods. The [singular SDP](Examples/DrusvyatskiyWolkowicz2017.lean)
shows why reducing a cone can restore dual attainment without changing the
primal optimum.

The [assignment example](OptimlibTest/IntegratedAssignmentBound.lean) gives
an exact distance to the optimal face from a fractional solution. The
[semidefinite face example](OptimlibTest/IntegratedJordanFace.lean) shows how
to compute a projection with a smaller matrix.

## Build

Install [Elan](https://github.com/leanprover/elan#installation) and run these
commands from the repository root. The first command gets precompiled Mathlib
dependencies for `Optimlib`. Keep `lean-toolchain` and `lake-manifest.json` to
use the project's Lean version and dependency revisions.

```sh
lake exe cache get Optimlib
lake build
```

Run `lake test` for all public API tests. [CI](.github/workflows/lean_action_ci.yml)
sorts the files under `OptimlibTest/` by path and distributes them across four
parallel jobs. To replay the first group, run `bash scripts/test-shard.sh 0 4`.
The other groups use indices `1`, `2`, and `3`.

A new CI run cancels the previous run for the same pull request. Manual
runs are independent. Each job fetches the Mathlib dependencies of `Optimlib`
and runs `lake --wfail build`. Job `0` also runs `lake lint`. It saves `.lake`
only if no cache matches the platform, toolchain and dependency manifest.

Lake builds the [axiom plugin](scripts/OptimlibTestAxioms.lean) before starting
the test files so that parallel builds do not race to link the same library.
Only `OptimlibTest` loads the plugin. It reuses the results of `#print axioms`
dependency searches within each file and uses Lean's internal axiom collector.
After a toolchain upgrade, compare the axiom lists from
`lake build OptimlibTest/ADMM.lean` with those from
`lake env lean OptimlibTest/ADMM.lean` (without the plugin).

To check all examples after the build, run:

```sh
for file in Examples/*.lean; do lake env lean "$file" || exit 1; done
```

`lake build Wanted` checks the statements of open research goals, not their proofs.

For changes that affect library users, [add a release note](.changenote/README.md).

## Minimizers and optimal values

[`minimizers f S`](Optimlib/Problem/Basic.lean) contains the feasible points
that attain the minimum of `f` on `S`. Unlike Mathlib's `IsMinOn f S x`, membership
requires `x ∈ S`. The same distinction applies to `localMinimizers` and
`IsLocalMinOn`. To maximize `f`, minimize its negative.

`optimalValue f S : EReal` is the infimum, not a selected solution. It is
`⊤` for an empty set and `⊥` for a problem unbounded below. A finite infimum
can also go unattained: the identity on $(0,1)$ has infimum zero but no minimizer.

```lean
import Optimlib

open Optimlib

example {X : Type*} {f : X → ℝ} {S : Set X} {x : X}
    (hx : x ∈ S) (h : optimalValue f S = f x) : x ∈ minimizers f S :=
  mem_minimizers_iff_optimalValue.mpr ⟨hx, h⟩
```

For a [convex objective on a convex set](Optimlib/Convex/Minimizers.lean),
the local and global solution sets agree and are convex. Strict convexity
gives **at most** one solution. To prove that the problem has a solution,
use [attainment on a nonempty compact sublevel](Optimlib/Problem/Existence.lean).
For instance, a lower semicontinuous coercive objective attains its minimum on
a nonempty closed feasible set in finite dimensions.

## Convex analysis

The [convex analysis guide](docs/convex-analysis.md) gives the hypotheses,
public declarations and counterexamples for each topic. The
[interval distance example](Examples/Rockafellar1970.lean) computes an
endpoint subdifferential by two methods, then uses it to evaluate every
right directional derivative.

To check a candidate without knowing the optimum, see
[Fenchel stopping certificates](docs/convex-analysis.md#fenchel-stopping-certificates)
and the [dual recovery and screening rules](docs/convex-analysis.md#dual-recovery-and-safe-screening).
The location of the linear map matters:

- For $\|x-b\|^2/2+\lambda\|Ax\|_1$, the [certificate example](Examples/FenchelCertificate.lean)
  bounds the distance to the unique primal solution. It derives feasible
  certificates from both dual gradient and primal-dual updates.
- For $\|Bw-b\|^2/2+\lambda\|w\|_1$, the [Lasso example](Examples/Lasso.lean)
  bounds the distance to the unique **dual** solution. It can certify a zero
  coordinate for every primal minimizer before the iteration converges.

For multiple minimizers, use [distance to the solution set](docs/convex-analysis.md#error-bounds-and-linear-convergence)
rather than distance to a chosen solution. See [Attouch's theorem](docs/convex-analysis.md#attouch-convergence)
for changing objectives and [finite identification](docs/convex-analysis.md#finite-identification)
for the support, active face or rank of a fixed problem.

Use [`convexSubdiff`](Optimlib/Convex/Conjugate.lean) for an extended-real
objective. A proper function never takes the value `⊥` and is finite somewhere.
At a finite base point, the subgradient inequality characterizes equality
in the Fenchel–Young bound.

```lean
import Optimlib

open Optimlib

example {f : ℝ → EReal} (hf : IsProperFunction f) (x : ℝ) :
    0 ∈ convexSubdiff f x ↔ IsMinOn f Set.univ x :=
  zero_mem_convexSubdiff_iff hf x
```

In finite-dimensional real inner product spaces:

- [`fenchelMoreau`](Optimlib/Convex/Biconjugate.lean) recovers a proper,
  lower semicontinuous function with convex epigraph from its biconjugate.
  For the indicator of $(0,1)$, the biconjugate instead vanishes at both endpoints.
- [`convexSubdiff_add`](Optimlib/Convex/SubdiffSum.lean) gives the subdifferential
  of a sum at a common finite point when both functions are proper and convex
  and the second is continuous at some common finite point.

## Smooth bounds and convergence estimates

- [`descent_lemma`](Optimlib/Analysis/Descent.lean) bounds the error above
  the linear model by $L\lVert y-x\rVert^2/2$ when the gradient is
  $L$-Lipschitz along the segment. The quadratic example shows why a step
  of $2/L$ can oscillate rather than decrease the objective.
- [`directionalSecond`](Optimlib/Analysis/QuadraticModel.lean) gives the
  quadratic coefficient before the factor $t^2/2$ in the line expansion.
  For $x^T A x/2$, the Hessian is $(A+A^T)/2$, even when $A$ is not symmetric.
- [Convergence estimates](Optimlib/Analysis/Convergence.lean) turn telescoping,
  reciprocal or geometric bounds into finite-step guarantees and limits.
  Fejér monotonicity gives convergence if a subsequence converges to a solution;
  monotonicity alone does not suffice.

## Duality and sensitivity

For the constraint $-g(x)\in K$, the multiplier belongs to the positive dual
$K^*$ and [the Lagrangian](Optimlib/Duality/Lagrange.lean) is
$f(x)+\langle g(x),y\rangle$. A feasible pair with zero gap certifies optimality.
Relaxing the constraint to $b-g(x)\in K$ gives the lower bound
$p(b)\ge p(0)-\langle b,y\rangle$ for an optimal multiplier at zero with
no duality gap.

- [Slater's condition](Optimlib/Duality/Slater.lean) gives equal values and a
  **dual** maximizer for a convex objective, cone-convex constraints, a strictly
  feasible point and a finite primal value. It need not give a primal minimizer.
- [Fenchel–Rockafellar](Optimlib/Duality/Fenchel.lean) uses the dual objective
  $-f^*(-A^*y)-g^*(y)$ for $f+g\circ A$. For proper convex functions in
  finite dimensions, assume a finite infimum and continuity of $g$ at $Ax$
  for some $x$ where both terms are finite.
- [Finite zero-sum games](Optimlib/Duality/Minimax.lean) have a mixed saddle
  point for nonempty action sets. The probability simplices are compact and
  convex, and the continuous payoff is convex in the minimizing strategy and
  concave in the maximizing strategy. Pure strategies need not suffice.

## Normals and coderivatives

[Regular, limiting and Clarke normal cones](Optimlib/Variational/NormalCone.lean)
can differ. At a feasible point in finite dimensions the regular normal is
the polar of the positive tangent cone. On a [convex set](Optimlib/Variational/ConvexNormal.lean)
all three normals equal the indicator subdifferential: $v$ is normal at $x$
if $\langle v,z-x\rangle\le 0$ for every feasible $z$. In particular, for the
projection $p$ of $z$, the outward normal is $z-p$.

Both [coderivatives](Optimlib/Variational/Coderivative.lean) test whether
$(u,-v)$ is a graph normal in the Euclidean product norm. For a linear map
the output is the singleton containing its adjoint applied to $v$. Under a
linear change of coordinates, normals transform by the inverse adjoint.

## Constrained optimality

In `Optimlib.NLP`, minimize $f(x)$ subject to $g_i(x)\le0$ and $h_j(x)=0$.
The [KKT conditions](Optimlib/Optimality/ConstraintQualification.lean) require
feasibility, nonnegative inequality multipliers, complementary slackness and
stationarity. Equality multipliers have no sign restriction.

- For differentiable objectives and inequalities and continuously differentiable
  equalities at a local minimizer, the Mangasarian–Fromovitz constraint
  qualification (MFCQ) makes the tangent and linearized cones equal and
  [guarantees KKT multipliers](Optimlib/Optimality/FirstOrder.lean).
  Linear independence of the active gradients (LICQ) also gives uniqueness.
  The [constraint qualifications](Optimlib/Optimality/Guignard.lean) satisfy
  LICQ ⇒ MFCQ ⇒ Abadie ⇒ Guignard. Equality of the two polar cones
  (Guignard) already suffices for KKT necessity.
- Without a qualification, [Fritz John](Optimlib/Optimality/FritzJohn.lean)
  allows a zero objective multiplier. MFCQ rules out exactly these abnormal
  multipliers. At a local minimum it is also equivalent to a nonempty bounded
  [KKT multiplier set](Optimlib/Optimality/MultiplierSet.lean), which is closed
  and convex. For $C^1$ data, every local minimum satisfies
  [approximate KKT](Optimlib/Optimality/ApproximateKKT.lean), and MFCQ turns
  approximate stationarity into exact KKT.
- For [convex differentiable objectives and inequalities with affine equalities](Optimlib/Optimality/Convex.lean),
  a KKT certificate gives global optimality. Strict feasibility relative to the
  equalities gives the converse, even if the equality gradients are dependent.
  Stationarity alone is not a minimum test for a nonconvex objective.
- For finite convex functions on the whole space, [subgradient KKT](Optimlib/Optimality/SubgradientKKT.lean)
  adds a convex domain normal and affine constraint normals to the weighted
  sum of subdifferentials. A point in the relative interior of the domain
  must satisfy the affine constraints and strictly satisfy the nonlinear
  inequalities for the necessity result.

A [variational inequality](Optimlib/Variational/Inequality.lean) on a nonempty
closed convex set asks for a feasible $x$ with
$\langle F(x),z-x\rangle\ge0$ for all feasible $z$. Equivalently,
$x=P(x-tF(x))$ for any fixed **positive** $t$. On a cone this becomes
[complementarity](Optimlib/Complementarity/Problem.lean) of $x$ and $F(x)$
with the positive dual. This covers the nonnegative orthant and products of
second-order cones. Optimizing an objective over complementary pairs is a
different problem: the feasible set can be nonconvex and changing the
objective can change the solution set.

For twice continuously differentiable data, a local minimizer under LICQ
has a [positive semidefinite Lagrangian Hessian](Optimlib/Optimality/SecondOrder.lean)
on the [critical cone](Optimlib/Optimality/CriticalCone.lean). Active
inequalities with zero multiplier need not hold as equalities in a critical
direction. Conversely, at a KKT point, strict positivity on every nonzero
critical direction implies [quadratic growth](Optimlib/Optimality/QuadraticGrowth.lean)
and strict local optimality without another constraint qualification.
Under MFCQ, **each critical direction** has a possibly different multiplier
that [maximizes the Lagrangian curvature](Optimlib/Optimality/DirectionalSecondOrder.lean)
with nonnegative maximum.

For $C^2$ data, `NLP.LICQ.strong_regularity` gives a [locally unique Lipschitz
primal-dual solution](Optimlib/Optimality/StrongRegularity.lean) as stationarity
and constraint right-hand sides vary. Its strong second-order condition tests
positive curvature on every nonzero direction tangent to the equalities and
positive-multiplier inequalities. Zero-multiplier inequalities may switch
activity. With strict complementarity, the [active-row response](Optimlib/Optimality/RobinsonKKT.lean)
is $C^1$ with derivative given by the inverse KKT matrix.

Under the same strong second-order condition and LICQ, even a switching
row admits a [directional derivative](Optimlib/Optimality/KKTDirectional.lean)
of the local KKT branch. A quadratic program determines the response. It
need not be additive. The [bilevel example](Examples/BilevelSensitivity.lean)
compares both directions at a switch and checks the
[chain rule](docs/optimization-foundations.md#directional-kkt-sensitivity)
on the smooth branches.

## Linear, quadratic and conic programs

For $Ax=b$, $x\in K$, the dual slack is $s=c-A^*y$. If $s$ belongs to
the positive dual, the [objective gap](Optimlib/Problem/ConicProgram.lean)
is $\langle s,x\rangle$. Zero gap certifies both optimizers.

- In a [linear program](Optimlib/Problem/LinearProgram.lean), feasibility
  and a lower bound suffice for both optima to be attained with equal values.
  For a surjective constraint map, [basic feasible solutions](Optimlib/Algorithm/SimplexVertex.lean)
  are exactly the extreme points. `LPBasis.exists_optimal_basis` gives an optimal
  vertex whenever the feasible set is nonempty and the objective is bounded below.
  [Two-phase simplex](Optimlib/Algorithm/SimplexPhaseI.lean) adds one artificial column
  equal to the right-hand side. A positive Phase I optimum gives a [Farkas
  certificate](OptimlibTest/Simplex.lean) $A^*y\ge 0$, $\langle b,y\rangle<0$;
  a zero optimum gives a feasible basis.
  `LPBasis.two_phase_range` also handles dependent equations.
  [Bland's rule](Optimlib/Algorithm/SimplexBland.lean) prevents cycling even if a
  [pivot](Optimlib/Algorithm/Simplex.lean) changes the basis but not the point.
  The proofs describe finite paths with exact real arithmetic, not an executable solver.
  For a dual-feasible start, [dual simplex](Optimlib/Algorithm/DualSimplex.lean)
  pivots on slacks using the projection onto the kernel of the constraint map.
  [Revised updates and sensitivity](Optimlib/Algorithm/RevisedSimplex.lean) give
  the new prices and reduced costs, and the exact perturbed value when the
  same basis remains primal and dual feasible.
- For a [convex quadratic program](Optimlib/Problem/QuadraticProgram.lean)
  with symmetric positive semidefinite Hessian and affine constraints,
  `mem_minimizers_iff_exists_qpCertificate` characterizes global optimality
  without strict feasibility or independent rows. It does not imply uniqueness.
- In finite dimensions, [conic strong duality](Optimlib/Duality/Conic.lean)
  gives attainment on the opposite side: strict primal feasibility and finite
  primal value give a dual optimizer, and vice versa.
- [Second-order cone programs](Optimlib/Cone/SecondOrder/ConicProgram.lean)
  include product cones, the norm epigraph and rotated quadratic constraints.
  For [semidefinite programs](Optimlib/Cone/PositiveSemidefinite/ConicProgram.lean)
  the gap is the trace of $XS$. With both sides feasible, it vanishes
  exactly when $XS=0$.
  For feasibility alone, the [SDP sign tests](docs/optimization-foundations.md#sdp-feasibility-margins)
  use opposite signs: a negative primal margin or a positive dual margin
  certifies feasibility. A zero margin can occur with either answer.
  [Diagonal shifts and adaptive precision](docs/sdp/sdp-diagonal-shifts.md)
  bound the probability of a small margin and the cost of deciding feasibility.
  For dense rational inputs, [`DenseSDP`](Optimlib/Cone/PositiveSemidefinite/DenseMargin.lean)
  gives the one-diagonal bounds at $16N$ bits for either sampling law
  when $b\ne0$ (primal) or $A_0\not\succeq0$ (dual).
- The [homogeneous self-dual embedding](docs/optimization-foundations.md#homogeneous-self-dual-embedding)
  uses $s=\tau c-A^*y$ and $\kappa=\langle b,y\rangle-\langle c,x\rangle$.
  Divide by $\tau>0$ for a zero-gap pair. Positive $\kappa$ certifies primal
  or dual infeasibility; a descent ray proves primal unboundedness only with
  a feasible point. Every LP has a decodable solution, but a
  [weakly infeasible SDP](OptimlibTest/WeaklyInfeasible.lean) can have only
  solutions with $\tau=\kappa=0$.

## First-order methods

The iteration theorems concern exact arithmetic. For a differentiable objective
with $L$-Lipschitz gradient, take a step of length $1/L$, with $L>0$.

| Assumptions | Guarantee |
|---|---|
| [Convex, closed convex feasible set, feasible start and minimizer](Optimlib/Algorithm/ProjectedGradient.lean) | The projected iterates remain feasible. The objective gap at step $k>0$ is at most $L\lVert x_0-x^*\rVert^2/(2k)$. |
| [Unconstrained, strongly convex](Optimlib/Algorithm/GradientDescent.lean), $0<m\le L$ | The objective gap contracts by a factor $1-m/L$ per step. With a minimizer, the iterates converge to it. |
| Unconstrained, lower bound $b$, possibly nonconvex | The minimum squared gradient norm over the first $k>0$ points is at most $2L(f(x_0)-b)/k$. A stationary point need not minimize the objective. |

For a nonsmooth convex objective, [`subgradient_average_rate`](Optimlib/Algorithm/Subgradient.lean)
bounds the objective gap at the **average of the first $N$ sampled points** by
$RG/\sqrt{N}$. Here $R$ bounds the initial distance to a solution and $G$ bounds
the sampled subgradient norms. For positive bounds use the step $R/(G\sqrt{N})$;
for a zero bound the stationary update suffices. The average need not be the last iterate.

For a globally $G$-Lipschitz convex function on a finite-dimensional real
inner product space, [`exists_subgradient_average_rate_of_lipschitzWith`](Optimlib/Algorithm/Subgradient.lean)
constructs an orbit with this bound. You need not provide subgradients.
The [absolute-value example](OptimlibTest/Subgradient.lean) starts at 2
and compares the average with the minimizer 0.

When a linear minimization oracle is available, [Frank-Wolfe methods](docs/optimization-foundations.md#frank-wolfe-methods)
avoid projections. The [probability simplex example](Examples/SimplexAlgorithms.lean)
compares a standard, away and pairwise step with a projected gradient step.
All four stay feasible. At a solution the Frank-Wolfe gap and gradient
mapping both vanish.

[Coordinate descent](docs/optimization-foundations.md#coordinate-descent)
updates one block. [SVRG and SAGA](docs/optimization-foundations.md#variance-reduction)
sample a component of a finite sum and update the full vector. The
[two-component example](Examples/FiniteSumMethods.lean) checks the
first steps and enumerates all four histories of two independent draws.

## Composite objectives and splitting

For proper lower semicontinuous convex $g$ on a finite-dimensional real
inner product space and $t>0$, [the proximal map](Optimlib/Algorithm/Proximal.lean)
uniquely minimizes $g(z)+\lVert z-x\rVert^2/(2t)$. It is firmly nonexpansive.
Indicators recover projection, and absolute value gives soft thresholding.

Let $f$ be convex with $L$-Lipschitz gradient and $p$ minimize $f+g$.
For $t>0$, $Lt\le1$ and $k\ge1$:

- [Forward–backward](Optimlib/Algorithm/ProximalGradient.lean) applies the prox
  of $g$ after a gradient step for $f$. The gap at $x_k$ is bounded by
  $\lVert x_0-p\rVert^2/(2tk)$. Setting $f=0$ gives the proximal point method.
- [Acceleration](Optimlib/Algorithm/AcceleratedGradient.lean) starts at $x_0$
  without extrapolation, then uses momentum $(k-1)/(k+2)$ for the next step.
  The bound becomes $2\lVert x_0-p\rVert^2/(t(k+1)^2)$. The potential decreases;
  the objective need not. Setting $g=0$ gives the smooth method.

[Backtracking ISTA and FISTA](docs/optimization-foundations.md#proximal-backtracking)
choose each step by checking the smooth part at the trial point. The
[rectangular matrix example](Examples/MatrixCompletion.lean) uses
[singular value thresholding](docs/convex-analysis.md#singular-value-thresholding)
and verifies two rejections before the first accepted update.

[Sparse models](docs/convex-analysis.md#sparse-proximal-steps) use scalar
or block thresholding. In [Lasso](Examples/Lasso.lean) the objective error
and the distance to the **solution set** decay geometrically even with
repeated columns. The [screening test](docs/convex-analysis.md#finite-screening)
uses the current gap, not the unknown optimum or the rate constant.

[Proximal gradient and restart](docs/convex-analysis.md#proximal-gradient-and-restart)
connect the gradient mapping to error bounds and convergence. The adaptive
rule checks both the objective and the residual. Its work bound includes
rejected blocks. For an objective with a linear coupling, see the
[primal-dual methods](docs/optimization-foundations.md#primal-dual-methods).
A bound for the restricted gap of an average need not hold for the last
iterate or for the full Fenchel gap.

[Douglas–Rachford](Optimlib/Variational/Monotone.lean) uses reflected resolvents.
A fixed point gives a solution after applying the first resolvent. For two
convex objectives the converse uses the subdifferential sum rule qualification.

[Two-block ADMM](docs/optimization-foundations.md#two-block-admm) minimizes
$f(x)+g(z)$ subject to $Ax+Bz=b$. A recession condition guarantees that both
block updates exist. Zero primal and dual residuals certify a saddle point.
For an exact orbit and a saddle point, the **last** squared primal residual
at step $k+1$ is at most $\Phi_0/k$ for $k\ge1$. The **average** of outputs
$1$ through $N$ has absolute objective error and feasibility error of order
$1/N$. With injective block maps the three components converge to a common
saddle point. A separate geometric bound for the multiplier and dual state
requires a smooth, strongly convex first objective with full domain and a
positive lower bound on $\lVert A^*v\rVert$ for unit vectors $v$.
For two [piecewise linear-quadratic objectives](docs/convex-analysis.md#piecewise-linear-quadratic-functions),
an exact orbit and a saddle point suffice for a
[geometric bound](docs/optimization-foundations.md#geometric-rate-for-plq-objectives)
on the dual state, multiplier, block images, residuals and distance to the
saddle **set**. A primal block can still oscillate.

## Newton steps and line search

- [Newton's method](Optimlib/Algorithm/Newton.lean) converges locally with a
  quadratic error bound near a nonsingular root when the derivative is
  Lipschitz nearby. A full step solves a positive definite
  [quadratic](Optimlib/Analysis/QuadraticObjective.lean) in finite dimensions.
- [Armijo backtracking](Optimlib/Algorithm/LineSearch.lean) terminates on a
  descent direction. For a lower-bounded objective with Lipschitz gradient,
  uniform angle and relative direction-length bounds imply vanishing gradient
  norms. At a stationary point with continuous, uniformly positive Hessian,
  sufficiently nearby Newton steps pass the unit-step test for $0<c<1/2$.

## Interior-point methods

The [linear program barrier](Optimlib/Algorithm/InteriorPoint/LinearProgram.lean)
is the negative sum of coordinate logarithms on the positive orthant.
With $n>0$ variables, centrality $x_i s_i=\mu>0$ implies a gap of $n\mu$.
The [short-step method](Optimlib/Algorithm/InteriorPoint/ShortStep.lean)
starts from a strictly feasible primal-dual point with average complementarity
$\mu$ and $\sum_i |x_i s_i-\mu|\le\mu/4$. For surjective $A$, the Newton
system has a unique solution and the full update preserves this neighborhood.
After $k$ steps the gap is $q^k n\mu$ for $q=1-1/(8n)$.
`LPNeighborhood.gap_le_epsilon` gives a logarithmic iteration threshold
for each positive tolerance. This assumes an initial point in the neighborhood.

The [SOC barrier](Optimlib/Algorithm/InteriorPoint/SecondOrder.lean) uses the
negative logarithm of the Lorentz determinant on the positive sheet. The
[SDP barrier](Optimlib/Algorithm/InteriorPoint/Semidefinite.lean) uses the
negative log determinant on positive definite matrices. Setting the dual
slack to $-\mu$ times the barrier gradient gives gaps of $2\mu$ per SOC block
and $n\mu$ for an $n$-by-$n$ matrix. These are centrality identities, not
iteration bounds for SOCP or SDP.

## Applications

| Problem | Verified guarantee | Boundary |
| --- | --- | --- |
| [Stochastic subgradients](Optimlib/Algorithm/StochasticSubgradient.lean) | On a convex problem, projected steps with conditionally unbiased samples and a conditional second-moment bound $G^2$ give an expected average-iterate gap at most $RG/\sqrt{N}$ for the specified horizon and step. $R$ bounds the initial distance. | [Uniform finite sampling](Optimlib/Analysis/FiniteSampling.lean) uses the history before each draw. No almost-sure convergence claim. |
| [Robust affine constraints](Optimlib/Problem/Robust.lean) | Nonnegative radii give an exact [SOC formulation for balls](Optimlib/Cone/SecondOrder/Robust.lean) and an LP lifting for boxes. Both preserve attainable objectives and the extended optimum. | Finitely many sample tests alone do not certify a ball. |
| [Integer optimization](Optimlib/Problem/IntegerProgram.lean) | Relaxations and feasible incumbents bound the optimum. [Branch and bound](Optimlib/Algorithm/BranchAndBound.lean) returns a minimizer or proves infeasibility on a finite covered tree with valid bounds. | Node visits are bounded by the tree size. Comparisons are exact, not executable floating-point operations. |
| [Lipschitz global search](Optimlib/Algorithm/GlobalSearch.lean) | A feasible $\delta$-net bounds the gap by $L\delta$. In a nondegenerate cube with the maximum norm, $n$ subdivisions per axis give $n^d$ distinct corners sampled in dimension $d$. | Dyadic refinement terminates at any positive tolerance with a certified cell bound, not necessarily an exact minimizer. |
| [Vector objectives](Optimlib/Problem/Pareto.lean) | Positive weights imply Pareto optimality; nonnegative nonzero weights imply weak Pareto optimality. A convex upper image gives the converse for weak optimality. | A point of a nonconvex upper image can be efficient without any supporting weights. |
| [Quadratic tracking](Optimlib/Problem/QuadraticControl.lean) | For a bounded linear state map between real Hilbert spaces and $r>0$, elimination gives a unique regularized solution. [Gradient descent](Optimlib/Algorithm/QuadraticControl.lean) at step $1/(\lVert A\rVert^2+r)$ converges in norm with a geometric objective bound. | The state map is an input. This does not prove well-posedness for a general PDE. |

## Nearest points and cone projections

In a real Hilbert space, a nonempty closed convex set has a unique minimizer of
[`halfSquaredDist z`](Optimlib/Problem/NearestPoint.lean), the function
$x \mapsto \lVert x-z\rVert^2/2$. For a closed convex cone `K`, these tests are equivalent:

- `p` minimizes that function over `K`.
- `p ∈ K` and $\langle p-z,w-p\rangle \ge 0$ for all $w\in K$.
- `coneProjection K z = p`.
- `p` and `p - z` are orthogonal, with `p ∈ K` and `p - z` in the positive dual.

For the second-order cone (SOC), the [Fischer–Burmeister test](Optimlib/Cone/SecondOrder/NearestPoint.lean)
expresses all four conditions by the single equation
`socFischerBurmeister p (p - z) = 0`.

In the SOC, the boundary points `x = (1, 1)` and
`y = (1, -1)` are orthogonal. The projection of `x - y` is therefore `x`.

```lean
import Optimlib

open Optimlib

example :
    let x : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 1)
    let y : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, -1)
    coneProjection (secondOrderCone ℝ) (x - y) = x := by
  dsimp only
  rw [secondOrderCone_projection_sub_eq_iff]
  norm_num [WithLp.prod_inner_apply]
```

For any closed convex cone `K : ProperCone ℝ H` in a real Hilbert space,
[`Optimlib.coneProjection_sub_eq_iff`](Optimlib/Cone/Projection.lean) states

$$
\Pi_K(x-y)=x \iff x\in K \land y\in K^\ast \land \langle x,y\rangle=0.
$$

The **positive dual** $K^\ast$ contains exactly the points $y$ such that
$\langle w,y\rangle \ge 0$ for every $w\in K$. The noncomputable function
`coneProjection K z` selects the unique point of `K` nearest to `z`.
Import `Optimlib.Cone.Projection` to use this result without SOC theory.

The [SOC](Optimlib/Cone/SecondOrder/Basic.lean) consists of pairs $(t,u)$ with
$\lVert u\rVert\le t$. The type `WithLp 2 (ℝ × E)` uses the Euclidean product
norm, not the maximum norm. Since this cone is self-dual,
[`Optimlib.secondOrderCone_projection_sub_eq_iff`](Optimlib/Cone/SecondOrder/Complementarity.lean)
uses $y\in K$ in place of $y\in K^\ast$.

## Cone decompositions and infeasibility certificates

The [polar cone](Optimlib/Cone/Moreau.lean) uses nonpositive inner products.
It equals the negative of the positive dual. With the positive dual, Moreau's
decomposition subtracts the projection of the **negated** input:

$$
z = \Pi_K(z) - \Pi_{K^\ast}(-z), \qquad
\langle \Pi_K(z), \Pi_{K^\ast}(-z) \rangle = 0.
$$

`moreau_decomposition_unique` identifies both projections from a feasible
orthogonal decomposition. The nonnegative orthant is self-dual and its
projection is the coordinatewise positive part. In a [finite product of cones](Optimlib/Cone/Product.lean)
with the ℓ² norm, both the positive dual and projection work block by block.

[`farkas`](Optimlib/Cone/Farkas.lean) proves that **exactly one** system is feasible
for a continuous linear map from a finite Euclidean space to a real Hilbert space:

1. $Ax=b$ with $x\ge 0$.
2. $A^*y\ge 0$ with $\langle b,y\rangle<0$.

For example, $x_1+x_2=-1$ has no nonnegative solution: take $y=1$ in the
second system. The proof uses closedness of the image of a finitely generated
cone. An arbitrary closed cone, such as a PSD cone, need not have a closed image.

## Positive semidefinite matrices

[`SymmetricMatrix ι`](Optimlib/Cone/PositiveSemidefinite/Basic.lean) bundles a
real symmetric matrix. For finite indices its inner product is the trace of the
matrix product and its norm is the Frobenius norm. In **this space** the positive
semidefinite (PSD) cone is self-dual. No norm is installed on all matrices.

- [Projection](Optimlib/Cone/PositiveSemidefinite/Spectral.lean) keeps the
  eigenvectors and replaces each eigenvalue by its positive part. A PSD input
  also has a unique PSD square root.
- For PSD matrices $A$ and $B$, [trace complementarity](Optimlib/Cone/PositiveSemidefinite/Jordan.lean)
  is equivalent to $AB=0$, and also to $(AB+BA)/2=0$.
- The [shared Jordan laws](Optimlib/Analysis/Jordan.lean) show that pairing a
  Jordan square with the unit gives the squared norm for both PSD and SOC
  products. Neither example requires associativity.

```lean
import Optimlib

open Optimlib

example {ι : Type*} [Fintype ι] {x : SymmetricMatrix ι}
    (hx : x ∈ positiveSemidefiniteCone ι) :
    ∃! y : SymmetricMatrix ι, y ∈ positiveSemidefiniteCone ι ∧
      y.toMatrix * y.toMatrix = x.toMatrix :=
  SymmetricMatrix.existsUnique_sqrt hx
```

## SOC spectral calculus

For $x=(t,u)$, the spectral values are $t-\lVert u\rVert$ and $t+\lVert u\rVert$.
[`socSpectralMap`](Optimlib/Cone/SecondOrder/Spectral.lean) applies a real function
`f` to both values and recombines the results. On the scalar axis the result is
$(f(t),0)$, even if the vector space has dimension zero.

- [`socJordanProduct`](Optimlib/Cone/SecondOrder/JordanProduct.lean) maps $(t,u)$ and
  $(s,v)$ to $(ts+\langle u,v\rangle,tv+su)$. Its square `socSquare` is the
  spectral map for $f(t)=t^2$.
- [`socPosPart` and `socNegPart`](Optimlib/Cone/SecondOrder/Projection.lean) use
  $\max(t,0)$ and $\max(-t,0)$. They equal the projections of $x$ and $-x$,
  respectively, and their **difference** is $x$.
- [`socJordanSqrt`](Optimlib/Cone/SecondOrder/FischerBurmeister.lean) gives the unique
  square root in the cone for inputs in the cone. The Fischer–Burmeister function
  takes this root of the sum of the two squares and subtracts $x+y$.

Convert the zero test to a spectral formula without assuming either input is in the cone:

```lean
import Optimlib

open Optimlib

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (x y : WithLp 2 (ℝ × E)) :
    socFischerBurmeister x y = 0 ↔ socPosPart (x - y) = x := by
  rw [socFischerBurmeister_eq_zero_iff_projection, coneProjection_secondOrderCone_eq_socPosPart]
```

For the projection $P$, `socProjectionDirectionalDeriv x d` gives the limit of
$(P(x+hd)-P(x))/h$ as $h$ approaches zero **from the right**. The formula covers
both cone interiors, both nonzero boundaries, the region between the cones and
the origin. At the origin the derivative is $P(d)$, so it need not be linear in $d$.

## SOC tangent sets

Let $\Omega$ be the set of complementary pairs in one SOC. Start at $(x,y)\in\Omega$.
The following tests use only differences between the two components:

1. A direction $(d,w)$ is tangent exactly when $D(x-y;d-w)=d$.
2. **For a tangent direction**, an acceleration $(p,q)$ is feasible to second
   order exactly when $B(x-y;d-w,p-q)=p$.

Here $D$ is the right derivative above. [`socProjectionSecondDirectionalDeriv`](Optimlib/Cone/SecondOrder/ProjectionSecondFormula.lean)
computes $B$ along a parabolic path. Its [Hadamard limit](Optimlib/Cone/SecondOrder/ProjectionSecondDerivative.lean)
keeps the first direction fixed and allows the acceleration to vary:

$$
B(z;d,p)=\lim_{h\downarrow0,\ p'\to p}
\frac{P(z+hd+\tfrac12 h^2p')-P(z)-hD(z;d)}{\tfrac12 h^2}.
$$

For a geometric test instead, use `mem_secondOrderTangentSet_socComplementaritySet_cases`
or one of its six cases. For example, at the origin the tangent direction becomes
the new base point. If the direction is also zero, the feasible accelerations
are exactly the complementary pairs:

```lean
import Optimlib

open Optimlib

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p q : WithLp 2 (ℝ × E)) :
    (p, q) ∈ secondOrderTangentSet (socComplementaritySet E) (0, 0) (0, 0) ↔
      (p, q) ∈ socComplementaritySet E := by
  have h : ((0 : WithLp 2 (ℝ × E)), 0) ∈ socComplementaritySet E := by
    simp [socComplementaritySet]
  rw [mem_secondOrderTangentSet_socComplementaritySet_zero h,
    mem_posTangentConeAt_socComplementaritySet_zero]
```

The [outer tangent sets](Optimlib/Analysis/TangentSet.lean) require feasible
perturbations along **some** sequence of positive steps tending to zero. The inner
sets require them along **every** such sequence. Both constructions agree for
$\Omega$ at each order. The outer pair type `V × V` uses the maximum norm.
Convergence in this norm and in the Euclidean product norm both mean convergence
of each component, so the tangent sets agree even though distances can differ.

For a [finite product of SOC complementarity sets](Optimlib/Cone/SecondOrder/ComplementarityTangentProduct.lean),
both orders split by block. Inner and outer tangent sets agree for each
block, so one step sequence works for all of them. Arbitrary products of
sets need not have this property.

For a single pair, [the regular (Clarke) tangent](Optimlib/Cone/SecondOrder/ComplementarityRegularTangent.lean)
is the largest subspace whose addition preserves the tangent cone. Adding
it also preserves the [second-order tangent set](Optimlib/Cone/SecondOrder/ComplementarityTangentAddition.lean)
in each tangent direction, including when the two accelerations are coupled.

## SOC projection coderivatives and normals

The [graph change of coordinates](Optimlib/Cone/SecondOrder/ProjectionGraph.lean)
takes $(x,y)$ to $(x-y,x)$ and its adjoint takes $(a,b)$ to $(a+b,-a)$.
Thus $u$ belongs to the coderivative at $x-y$ applied to $v$ exactly when
$(u-v,-u)$ is normal to the complementary pairs at $(x,y)$. This holds
separately for regular and limiting normals. The pair space uses the
Euclidean product inner product.

In finite dimensions, the coderivative is the adjoint derivative in
smooth regions. At a nonzero boundary the limiting set can be a segment
or just its two endpoints. At zero it is a union, not a convex hull.
[Regular and Clarke normals](Optimlib/Cone/SecondOrder/ComplementarityNormal.lean)
come from the polar of the tangent and the orthogonal complement of its
largest translation subspace, respectively. [Limiting normals](Optimlib/Cone/SecondOrder/ComplementarityLimitingNormal.lean)
come from the limiting coderivative. All six cases include the ray
(total dimension one): there is no spatial unit vector, so only the
axis and vertex formulas can apply.

## SOC complementarity constraints

For $F(x)\in\Omega$ at a local minimum with $C^2$ data, condition (32)
requires the derivative range plus the largest tangent translation
subspace to fill the target. [`socMPCC_secondOrder`](Optimlib/Cone/SecondOrder/Optimality.lean)
proves that the regular, limiting and Clarke multiplier sets are the
same singleton. In each critical direction, the Lagrangian Hessian
bounds the support of the actual second-order tangent set from above.
This is a **necessary** condition, not a sufficient one.

The proof replaces the external steps in [Chen et al., Theorem 5.4](https://math.ntnu.edu.tw/~jschen/Papers/CYZZ2019-SIOPT-2019.pdf#page=19)
with the following Lean results. Reference numbers in this table are the paper’s.

| Step in the paper | Lean argument |
| --- | --- |
| Polarity [18, Corollary 11.25] and (33)–(34) | [`exists_unique_normalMultiplier`](Optimlib/Optimality/NormalMultiplier.lean) proves uniqueness by testing the derivative range and the tangent subspace. |
| Regularity and normal chain rule [12, Theorem 4] | [`exists_preimage_error_bound`](Optimlib/Variational/PreimageBound.lean) proves a local distance estimate directly. Lifting first-order directions then gives multiplier existence without assuming a normal chain rule. |
| Tangent chain rule [18, Proposition 13.13] | [`mem_posTangentConeAt_preimage_of_bound` and `mem_secondOrderTangentSet_preimage_of_bound`](Optimlib/Variational/PreimageTangent.lean) lift directions and accelerations. `fderiv_eq_zero_of_lifted_tangent` identifies the critical directions at the minimum. |
| Auxiliary problem (35) and duality (36), using [2] and [4] | [`secondOrder_preimage`](Optimlib/Optimality/Preimage.lean) removes a translation direction, applies `isLocalMinOn_secondOrder_nonneg` to each lifted acceleration, then takes the supremum. No convexification or duality-gap assumption is needed. |

## Fischer–Burmeister merit

The [merit](Optimlib/Cone/SecondOrder/Merit.lean) is half the squared norm of
the Fischer–Burmeister residual. Its zero set is exactly the complementary
pairs. For finitely many blocks the sum is nonnegative. If a zero exists,
the global minimizers are exactly the zeros; otherwise even a constant
positive merit can have minimizers.

In finite dimensions the merit is [continuously differentiable](Optimlib/Cone/SecondOrder/MeritGradient.lean),
even though the residual need not be differentiable at zero. For
$z=\sqrt{x^2+y^2}$ and residual $\varphi=z-x-y$, take any solution of
$z\circ h=\varphi$. The partial gradients are $x\circ h-\varphi$ and
$y\circ h-\varphi$. [A bounded solution exists](Optimlib/Cone/SecondOrder/MeritAuxiliary.lean);
the two products are unique even when $h$ is not.

For differentiable maps $F,G$ with derivatives $A,B$ at the point,
[`ColumnMonotoneAdjoints`](Optimlib/Cone/SecondOrder/MeritStationarity.lean)
requires $A^*u-B^*v=0$ to imply $\langle u,v\rangle\ge 0$.
Under this condition, stationarity of the sum is equivalent to zero merit.
If $B$ is invertible and the gradient is nonzero, $-B^{-1}g_x$ is a strict
descent direction, where $g_x$ collects the first partial gradients. This
does not prove convergence of a solver.

## Smoothing power penalty

[Equation (10)](Optimlib/Algorithm/PowerPenalty.lean) requires an **exact**
solution of $F(x)=\alpha\Phi^-(\mu,x)^\sigma$, with positive parameters.
The [spectral power](Optimlib/Cone/SecondOrder/PowerPenalty.lean) is applied
to each scalar smoothing value. Three distinctions matter when using
[Nguyen et al. (2025)](https://math.ntnu.edu.tw/~jschen/Papers/SPPA-SOCCP-JOGO-2025.pdf):

1. [Assumption 2.1(b)](https://math.ntnu.edu.tw/~jschen/Papers/SPPA-SOCCP-JOGO-2025.pdf#page=4) asks for a decreasing derivative.
   [`IsNegSmoothing.not_antitone_deriv`](Optimlib/Analysis/Smoothing.lean)
   shows that even a nonincreasing derivative contradicts (a): it would
   force a concave limit. The proof on [p. 46](https://math.ntnu.edu.tw/~jschen/Papers/SPPA-SOCCP-JOGO-2025.pdf#page=8) uses
   nonincreasing **values**. The estimates below state that condition
   explicitly. The square-root smoothing satisfies it. The paper says
   that Assumption 2.1 is not required for $\sigma\ge 1$ on p. 42;
   the bounds here use the value condition for all $\sigma>0$.
   [`LinearExample.escaping_unbounded`](Examples/NguyenAlcantaraHaoChen2025.lean)
   shows why pointwise smoothing alone is not enough. At $\sigma=\alpha=1$,
   a positive smooth family admits exact solutions $1/\mu$ for every $\mu>0$.
   They escape every fixed bound as $\mu$ decreases to zero.
2. [Definition 3.1](https://math.ntnu.edu.tw/~jschen/Papers/SPPA-SOCCP-JOGO-2025.pdf#page=6) fixes one block for all pairs.
   [`UniformFixedBlockP`](Optimlib/Analysis/UniformBlock.lean) is impossible
   for two or more nontrivial blocks: vary a different block. A fixed
   witness implies `UniformBlockP`, which allows a different witness for
   each pair. The estimates work for both quantifier orders.
3. [`exists_powerPenalty_rate`](Optimlib/Algorithm/PenaltyRate.lean)
   assumes finite dimensions, continuous $F$, a solution $p$, the smoothing
   conditions above and a uniform block inequality with $\rho>0$, $\xi>1$.
   Continuity of $F$ suffices here, whereas the [paper's introduction](https://math.ntnu.edu.tw/~jschen/Papers/SPPA-SOCCP-JOGO-2025.pdf#page=2)
   assumes continuously differentiable blocks.
   For fixed $\sigma>0$ one constant $C>0$ works for every $\alpha>0$:
   $\lVert p-x\rVert\le C/\alpha^{1/(\xi\sigma)}$ when
   $0<\mu\le\delta(\alpha)$. Only the threshold may depend on
   $\alpha$. The two limits separately do not ensure this error bound.

In the same module, `exists_powerPenalty_block_bounds` proves both
[estimates in (15)](https://math.ntnu.edu.tw/~jschen/Papers/SPPA-SOCCP-JOGO-2025.pdf#page=10).
One constant bounds the smoothed and actual negative parts in every block
at rate $1/\alpha^{1/\sigma}$. It does not depend on either parameter.

[Algorithm 1](Optimlib/Algorithm/PenaltyStep.lean) stops when the maximum
block projection residual is strictly below tolerance. The residual uses
block $i$ of $F(x)$, including for coupled maps. The next point solves
the equation at the **current** parameters, not the updated ones.

For arbitrary sequences of exact solves,
`exists_powerPenalty_convergence` gives a positive threshold function $\delta$.
If $\alpha_k\to+\infty$ and eventually
$0<\mu_k\le\min(\delta(\alpha_k),1/\alpha_k)$, then $\mu_k\to0$ and the
solutions converge to $p$.

[Algorithm 1 on p. 51](https://math.ntnu.edu.tw/~jschen/Papers/SPPA-SOCCP-JOGO-2025.pdf#page=13)
restricts both the initial smoothing $\mu_0$ and the reset threshold $\tau$
to $(0,1)$. The update classification allows any $\mu_0>0$ and any real $\tau$.
For $\alpha_0>0$, $c_1>1$ and $0<c_2<1$,
[`IsPenaltyUpdate.eventually_le_threshold_iff`](Optimlib/Algorithm/PenaltyUpdate.lean)
shows that the capped threshold holds eventually **exactly when** resets
are finite. Then the penalty becomes constant. Infinitely many resets
make the penalty diverge but prevent smoothing from tending to zero.
Thus no infinite run meets both requirements of this convergence theorem.
This does not rule out convergence by another argument or give a guarantee
for numerical Newton steps.

### Inexact solves and finite stopping

The [nonterminating run](OptimlibTest/PenaltySchedule.lean) uses one
three-dimensional cone, $e=(1,0,0)$, $F(x)=x+e$ and $x_0=e$. Zero solves
the original problem. With square-root smoothing, $\sigma=\alpha_k=1$,
$\mu_k=2^{-k}/4$, $c_1=2$ and $c_2=\tau=1/2$, take
$x_{k+1}=(-3+\sqrt{1+8\mu_k^2})e/4$. Every step solves the exact equation.
The violation stays below $\tau$, so no reset occurs, but the projection
residual stays above $\varepsilon=1/4$. The
[outputs converge](Examples/InexactSOCCP.lean) to $-e/2$ instead of zero.
This example uses
$\tau>\varepsilon$. It does not contradict the paper's
[Theorem 3.5](https://math.ntnu.edu.tw/~jschen/Papers/SPPA-SOCCP-JOGO-2025.pdf#page=10)
or address experiments with $\tau=\varepsilon$.

[Inexact solves](Optimlib/Algorithm/PenaltyAccuracy.lean) bound the **equation**
residual in each block by $\eta\ge0$. Zero tolerance recovers the exact equation.
For positive $\alpha,\mu$, a solution $p$, `UniformBlockP F ρ ξ` and $\sigma=1$,
`IsInexactPowerPenaltySolution.sqrt_bound` gives

$$
\rho\lVert p-x\rVert^\xi \le \alpha\mu^2 +
  \frac{\lVert F(p)\rVert^2}{4\alpha} + \eta\lVert p-x\rVert.
$$

For $\rho>0$, $\xi>1$, $\alpha_k\to\infty$, $\alpha_k\mu_k^2\to0$ and
$\eta_k\to0$, the solves converge to $p$ without continuity. Continuity
at $p$ and complete blocks give eventual success of the projection test.

The [alternative update](Optimlib/Algorithm/PenaltySchedule.lean) leaves
`IsPenaltyStep` unchanged. Start with positive parameters and stop if the
projection residual is below $\varepsilon>0$. Otherwise solve at the current
parameters, then use $r=4$ if the **current** violation exceeds $\tau$ and
$r=2$ otherwise. Replace $(\alpha,\mu,\eta)$ by
$(r\alpha,\mu/r,\eta/2)$. Both branches divide $\alpha\mu^2$ by $r$.

For $\sigma=1$, complete blocks and a globally $m$-strongly monotone,
$L$-Lipschitz map ($0<m\le L$), [finite stopping](Optimlib/Algorithm/PenaltyRun.lean)
includes the inner solves. With $G=F-\alpha\Phi^-(\mu,\cdot)$, take
[unprojected steps](Optimlib/Algorithm/PenaltyInner.lean) of size
$m/(L+\alpha)^2$ along $-G$. `penaltyInnerCount` gives the first $n\ge0$
with $(1-m^2/(L+\alpha)^2)^{n/2}\lVert G(z_0)\rVert\le\eta$.
`PenaltyState.inner_work_le` sums the per-round budgets. This is not a
global guarantee for Newton's method.

For [any fixed power](Optimlib/Algorithm/PenaltyPowerLimit.lean) $\sigma>0$,
retain the solution and block assumptions, continuity at $p$,
$\alpha_k\to\infty$ and $\eta_k\to0$. Then $\alpha_k\mu_k^{2\sigma}\to0$
suffices. The stronger condition $\alpha_k\mu_k^\sigma\to0$ also works:
multiplying $\alpha$ by $r$ and dividing $\mu$ by $r^{2/\sigma}$
divides this product by $r$. The inner solver above is specific to $\sigma=1$.
For shared positive parameters, [`sqrtPowerPenalty_scale_iff`](Optimlib/Algorithm/PenaltySharpness.lean)
makes the two limits on $\alpha_k$ and $\alpha_k\mu_k^{2\sigma}$ necessary
and sufficient for convergence of **all exact solves for all** shifts
$F(x)=x+ce$, $c\ge0$, not for each individual problem.

Replay the [worked example](Examples/InexactSOCCP.lean) and boundary cases:

```sh
lake --wfail build
for f in Examples/InexactSOCCP.lean OptimlibTest/Penalty*.lean; do
  lake env lean -DwarningAsError=true "$f" || exit 1
done
```

## Textbook examples

The [Boyd and Vandenberghe guide](docs/boyd-vandenberghe-2004.md) connects
selected models from *Convex Optimization* to the public theorems,
[worked examples](Examples/BoydVandenberghe2004.lean) and boundary tests.
It distinguishes preservation of feasibility, optimal values and minimizers.

## Paper index

The [2019 example](Examples/ChenYeZhangZhou2019.lean) specializes the library results
to dimension $m=n+1$, with `Fin n` indexing the vector coordinates.

| Source | Lean result |
| --- | --- |
| [Tang and Lim (2026), §2 and Appendix F](https://arxiv.org/abs/2612.27844) | [Primal and dual margins](Optimlib/Cone/PositiveSemidefinite/Feasibility.lean), the [PSD coefficient test](Optimlib/Cone/PositiveSemidefinite/Charpoly.lean) and a [finite-grid example](Examples/TangLim2026.lean). See [smoothed running time](docs/optimization-foundations.md#smoothed-running-time) for the additional bounds and their assumptions. |
| [Chen, Ye, Zhang and Zhou (2019), pp. 2987–2988, equation (2)](https://math.ntnu.edu.tw/~jschen/Papers/CYZZ2019-SIOPT-2019.pdf#page=3) | [`Optimlib.ChenYeZhangZhou2019.mem_complementaritySet_iff`](Examples/ChenYeZhangZhou2019.lean) expresses membership in $\Omega$ as a projection identity. |
| [Chen et al. (2019), Definitions 2.1–2.2](https://math.ntnu.edu.tw/~jschen/Papers/CYZZ2019-SIOPT-2019.pdf#page=4) | [Distance criteria](Optimlib/Analysis/TangentSetDistance.lean) relate feasible sequences to the distance residual divided by the squared step. |
| [Chen et al. (2019), Lemma 3.3 and Theorem 3.5](https://math.ntnu.edu.tw/~jschen/Papers/CYZZ2019-SIOPT-2019.pdf#page=7) | [Curvature of the cone and its negative](Optimlib/Cone/SecondOrder/SecondOrderTangent.lean) and [`tendsto_socProjection_second_hadamard`](Optimlib/Cone/SecondOrder/ProjectionSecondDerivative.lean). |
| [Chen et al. (2019), equations (3)–(4), Proposition 4.1 and Lemma 4.2](https://math.ntnu.edu.tw/~jschen/Papers/CYZZ2019-SIOPT-2019.pdf#page=10) | [First-order cases](Optimlib/Cone/SecondOrder/ComplementarityTangent.lean) and [second-order projection test](Optimlib/Cone/SecondOrder/SecondTangentCriterion.lean). The paper example gives `mem_tangent_iff` and `mem_secondOrderTangent_iff`. |
| [Chen et al. (2019), Theorems 4.3 and 4.5](https://math.ntnu.edu.tw/~jschen/Papers/CYZZ2019-SIOPT-2019.pdf#page=12) | `inner_eq_outer` and `secondOrder_cases` specialize the inner/outer equalities and the [six geometric cases](Optimlib/Cone/SecondOrder/ComplementaritySecondOrderTangent.lean), including the three alternatives on each single boundary. |
| [Chen et al. (2019), Corollary 4.4](https://math.ntnu.edu.tw/~jschen/Papers/CYZZ2019-SIOPT-2019.pdf#page=12) | `product_tangents` specializes the blockwise formulas and inner/outer equalities. |
| [Chen et al. (2019), Proposition 5.1, Corollary 5.2 and Proposition 5.3](https://math.ntnu.edu.tw/~jschen/Papers/CYZZ2019-SIOPT-2019.pdf#page=18) | `regular_tangent` gives the greatest translation subspace and `add_regular_tangent` gives both set equalities. |
| [Chen et al. (2019), Theorem 5.4 and Proposition 5.5](https://math.ntnu.edu.tw/~jschen/Papers/CYZZ2019-SIOPT-2019.pdf#page=19) | `socMPCC_secondOrder` and [support at zero or in the interior](Optimlib/Cone/SecondOrder/SecondSupport.lean), [on one boundary](Optimlib/Cone/SecondOrder/SecondSupportBoundary.lean) and [with both factors nonzero](Optimlib/Cone/SecondOrder/SecondSupportBoth.lean). |
| [Chen et al. (2019), Example 5.1](https://math.ntnu.edu.tw/~jschen/Papers/CYZZ2019-SIOPT-2019.pdf#page=24) | [`Example51.corrected_eq`](Examples/ChenYeZhangZhou2019.lean): on $(t,0,t,t)$ for $t\ge 0$ the Hessian term is zero, the support is $-t^2$, and the difference is $t^2$. |
| [Chen and Tseng (2005), Propositions 1–2](https://math.ntnu.edu.tw/~jschen/Papers/socmerit-MP.pdf#page=9) | [Explicit gradient branches](Optimlib/Cone/SecondOrder/MeritFormulas.lean), [derivative](Optimlib/Cone/SecondOrder/MeritDerivative.lean) and `contDiff_socFBMerit`. |
| [Chen and Tseng (2005), Lemma 6 and Proposition 3](https://math.ntnu.edu.tw/~jschen/Papers/socmerit-MP.pdf#page=19) | [Gradient pairing](Optimlib/Cone/SecondOrder/MeritPairing.lean), `gradient_sum_socFBMerit_eq_zero_iff` and `inner_gradient_sum_socFBMerit_neg` under (36). |
| [Outrata and Sun (2008), Theorems 1–2](https://defengwebsite.github.io/files/CoderivativeOfTheProjectSOC.pdf#page=6) | [Regular coderivatives](Optimlib/Cone/SecondOrder/RegularCoderivative.lean) and limiting sets. Lean puts the scalar first, rather than last. The spatial unit-vector formulas require total dimension at least two. |
| [Outrata and Sun (2008), Theorems 3–4](https://defengwebsite.github.io/files/CoderivativeOfTheProjectSOC.pdf#page=9) | [Nonzero boundary alternatives](Optimlib/Cone/SecondOrder/LimitingCoderivative.lean) and the [exact union at zero](Optimlib/Cone/SecondOrder/VertexCoderivative.lean). The ray is also checked directly against the positive part. |
| [Nguyen, Alcantara, Hao and Chen (2025), §2.1, Proposition 2.1(c)](https://math.ntnu.edu.tw/~jschen/Papers/SPPA-SOCCP-JOGO-2025.pdf#page=4) | [`Optimlib.mem_secondOrderCone_iff_inner_nonneg`](Optimlib/Cone/SecondOrder/SelfDuality.lean) proves pointwise self-duality. `Optimlib.innerDual_secondOrderCone` gives the cone equality for complete spaces. |
| [Nguyen et al. (2025), §2.1, equations (4)–(5)](https://math.ntnu.edu.tw/~jschen/Papers/SPPA-SOCCP-JOGO-2025.pdf#page=3) | [`spectral_decomposition` and `projection_parts`](Examples/NguyenAlcantaraHaoChen2025.lean) specialize `soc_spectral_decomposition`, `coneProjection_secondOrderCone_eq_socPosPart` and `coneProjection_secondOrderCone_neg_eq_socNegPart` to one finite-dimensional block. |
| [Nguyen et al. (2025), Proposition 3.4 and Theorem 3.5](https://math.ntnu.edu.tw/~jschen/Papers/SPPA-SOCCP-JOGO-2025.pdf#page=10) | [`exists_powerPenalty_block_bounds`](Optimlib/Algorithm/PenaltyRate.lean) proves (15). [`LinearExample.exactPoint_rate`, `convergent_solves` and `uncoupled_solves`](Examples/NguyenAlcantaraHaoChen2025.lean) show the threshold, convergence and a sequence with residual one. |
| [Nguyen et al. (2025), Algorithm 1](https://math.ntnu.edu.tw/~jschen/Papers/SPPA-SOCCP-JOGO-2025.pdf#page=13) | `LinearExample.first_step` uses (19)–(21). `not_tendsto_both_of_forall_isPenaltyStep` distinguishes infinite runs from sequences chosen for (16). |
| [Chen and Tseng (2005), equations (10)–(11)](https://math.ntnu.edu.tw/~jschen/Papers/socmerit-MP.pdf#page=4) | [`socFischerBurmeister_eq_zero_iff`](Optimlib/Cone/SecondOrder/FischerBurmeister.lean) characterizes complementarity. `socFischerBurmeister_eq_zero_iff_projection` gives the projection test in complete spaces. |
| [Outrata and Sun (2008), Lemma 2](https://defengwebsite.github.io/files/CoderivativeOfTheProjectSOC.pdf#page=5) | [`hasDerivWithinAt_socProjection` and `tendsto_socProjection_slope`](Optimlib/Cone/SecondOrder/ProjectionDerivative.lean) give the right derivative and its difference quotient limit, with the scalar coordinate first. |

Theorem 5.4 and Proposition 5.5 concern a single SOC complementarity pair.
