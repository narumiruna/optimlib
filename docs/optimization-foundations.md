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

## Two-block ADMM

[ADMMProblem](../Optimlib/Algorithm/ADMM.lean) minimizes $F(x,z)=f(x)+g(z)$
subject to $Ax+Bz=b$. The spaces are finite-dimensional and real. Both
functions are proper, lower semicontinuous and convex, and can take the value
$+\infty$. The constraint space has an inner product. The block spaces can
be normed spaces for the step comparison, last joint bound and self-step
criterion below. The results using adjoints, block attainment or averages
use inner products on the corresponding blocks.

With fixed $\rho>0$, `Step` minimizes in $x$, then $z$, then updates the
unscaled multiplier $y_i=y_{i-1}+\rho r_i$. For $i\ge1$ write

$$
r_i=Ax_i+Bz_i-b,\qquad d_i=Bz_i-Bz_{i-1},\qquad s_i=\rho A^*d_i.
$$

**Existence.** `IsOrbit` describes a given sequence; `Solvable` requires a
step from every state. In [ADMMSolvability](../Optimlib/Algorithm/ADMMSolvability.lean),
the block objective has the original effective domain. Its recession cost
is $f^\infty(d)$ on $\ker A$ and $+\infty$ elsewhere. If that cost is positive
on every nonzero kernel direction for both $(f,A)$ and $(g,B)$,
`exists_orbit_of_recessionFunction_pos` gives an orbit from any initial state.
No saddle is needed. `existsUnique_step_of_injective` assumes both maps are
injective. `existsUnique_step_of_isStronglyConvex` instead assumes both
functions are strongly convex with positive moduli.
[Zero-map tests](../OptimlibTest/ADMMSolvability.lean) distinguish the unique
quadratic update from two possible updates for the indicator of $[0,1]$.
[ADMM](../OptimlibTest/ADMM.lean) exhibits a saddle but no step from one start.

**Exact optimality.** [step_self_iff](../Optimlib/Algorithm/ADMMOptimality.lean)
identifies self-steps with saddle points, without uniqueness. `isSaddle_iff_kkt`
requires feasibility and the subgradients $-A^*y$ and $-B^*y$. After a step,
`Step.x_subgradient` and `Step.z_subgradient` give $-A^*y_i+s_i\in\partial f(x_i)$
and $-B^*y_i\in\partial g(z_i)$. Hence `Step.isSaddle_of_residuals_eq_zero`
needs only $r_i=s_i=0$, not a known solution. The [consensus step](../OptimlibTest/ADMM.lean)
from $(0,3,2)$ to $(1,1,2)$ has $r_1=0$ but $s_1=4$ and is not optimal.
See [Boyd et al., §3](https://web.stanford.edu/~boyd/papers/admm_distr_stats.html)
for the residual convention.

**Last output.** For an exact orbit and a saddle $p$, set $F^*=F(p.x,p.z)$ and
$\Phi_i=\lVert y_i-p.y\rVert^2/\rho^2+\lVert Bz_i-Bp.z\rVert^2$.
[Step.potential_le_of_step](../Optimlib/Algorithm/ADMMRate.lean) compares
any two steps, even without a saddle. Applied to successive steps it makes
$E_i=\lVert r_i\rVert^2+\lVert d_i\rVert^2$ nonincreasing, not necessarily
each term. Unlike the best-step result `IsOrbit.exists_residual_sq_le`,
`IsOrbit.jointResidualSq_le`, `IsOrbit.residual_sq_le` and
`IsOrbit.dualResidual_sq_le` bound the same output. They give,
for every $k\ge1$,

$$
\lVert r_{k+1}\rVert^2\le E_{k+1}\le\Phi_1/k\le\Phi_0/k,\qquad
\lVert s_{k+1}\rVert^2\le\rho^2\lVert A^*\rVert^2\Phi_0/k.
$$

`IsOrbit.summable_jointResidualSq` sums from $E_1$;
`IsOrbit.tendsto_mul_jointResidualSq` gives $kE_{k+1}\to0$.
[ADMMSplitting](../OptimlibTest/ADMMSplitting.lean) checks $E_1=2$ and $E_2=1/2$.
Compare [He and Yuan, non-ergodic rates](https://doi.org/10.1007/s00211-014-0673-6).

**Average output.** With the same orbit and saddle, [ADMMState.average](../Optimlib/Algorithm/ADMMErgodic.lean)
uses outputs $1$ through $N$, $N\ge1$. `IsOrbit.average_mem_and_value_le`
proves domain membership and Jensen's inequality even if the initial point
is outside the domains. Put $\bar F=F(\bar x,\bar z)$ and
$\bar r=A\bar x+B\bar z-b$. The gap uses the **fixed** multiplier $p.y$,
not a supremum over multipliers. The bounds are:

- `IsOrbit.average_gap_le`: $0\le\bar F+\langle p.y,\bar r\rangle-F^*\le\rho\Phi_0/(2N)$.
- `IsOrbit.average_residual_le`: $\lVert\bar r\rVert\le 2\sqrt{\Phi_0}/N$, from $\rho N\bar r=y_N-y_0$.
- `IsOrbit.average_value_abs_le`: $|\bar F-F^*|\le(\rho\Phi_0/2+2\lVert p.y\rVert\sqrt{\Phi_0})/N$.

[Consensus](../OptimlibTest/ADMMSplitting.lean) gives $(0,3/4)$ at $N=2$.
[ADMMErgodic](../OptimlibTest/ADMMErgodic.lean) gives $\bar F-F^*=-1$ but
zero gap at $N=1$. Compare [He and Yuan, ergodic rates](https://doi.org/10.1137/110836936).

**Joint limit.** With an exact orbit and a saddle, `IsOrbit.tendsto_objective`
gives convergence of the objective even when the blocks oscillate. With
inner products on both blocks, [IsOrbit.isSaddle_of_tendsto_subseq](../Optimlib/Algorithm/ADMMConvergence.lean)
uses one strictly increasing subsequence for all three components. Every
such limit is a saddle, even on the boundary of the effective domain.
If both maps are injective, `IsOrbit.tendsto_saddle_of_injective` gives
convergence of the entire triple to **one** saddle, not necessarily $p$.
The [zero-map orbit](../OptimlibTest/ADMMSplitting.lean) alternates between
$(1,1,0)$ and $(-1,-1,0)$, two saddles, without converging.

**Geometric dual rate.** [LinearRateData](../Optimlib/Algorithm/ADMMLinearRate.lean)
adds these assumptions: $f$ has full domain, is $\mu$-strongly convex and
differentiable with $L$-Lipschitz gradient, and
$\lVert A^*v\rVert\ge\alpha\lVert v\rVert$ for all $v$, with $\mu,L,\alpha>0$.
No smoothness of $g$ or injectivity of $B$ is required. The gradient of
`dualF` is $b-A\nabla f^*(-A^*y)$, with strong monotonicity modulus
$m=\alpha^2/L$ and Lipschitz bound $M=\max(m,\lVert A\rVert^2/\mu)$.
Reflect the prox of `dualG` first, then that of `dualF`. The second
reflection contracts by $c=\sqrt{1-4\rho m/(1+\rho M)^2}$, so
`LinearRateData.contractingWith_dualDR` gives $q=(1+c)/2<1$.
For $w_i=y_i-\rho Bz_i$ and $w_*=p.y-\rho Bp.z$,
`IsOrbit.dual_linear_rate` gives

$$
\lVert y_{k+1}-p.y\rVert\le\lVert w_{k+1}-w_*\rVert
\le q^k\lVert w_1-w_*\rVert,\qquad k\ge0.
$$

The [quadratic consensus test](../OptimlibTest/ADMMSplitting.lean) gives
$q=1/2$ for $\mu=L=\rho=2$, $\alpha=1$. The bound starts at $w_1$, not
$w_0$, and is not a primal rate. Compare the reflection argument in
[Giselsson and Boyd](https://web.stanford.edu/~boyd/papers/metric_select_DR_ADMM.html).

### Geometric rate for PLQ objectives

[`IsOrbit.geometric_rate_of_plq`](../Optimlib/Algorithm/ADMMErrorBound.lean)
assumes an exact orbit, a saddle point, real inner products on all three
finite-dimensional spaces and two [PLQ objectives](convex-analysis.md#piecewise-linear-quadratic-functions).
It does not require `LinearRateData` or injective maps. Use the Euclidean
product norm on $(x,z,y)$ and write $S$ for the saddle set.

At output $i$, the saddle residual graph contains $(s_i,0,r_i)$.
For $\lVert s_i\rVert+\lVert r_i\rVert$ sufficiently small, the distance
to $S$ is at most $K$ times this sum. Put
$H=K(\lVert A^*\rVert+1/\rho)$ and $C=(1+\rho\lVert B\rVert)H$.
For $w_i=y_i-\rho Bz_i$ and $D=\mathrm{Fix}(\mathrm{dualDR})$,
eventually $\mathrm{dist}(w_{i+1},D)\le C\lVert w_{i+1}-w_i\rVert$.
The triangle inequality gives the bound at $w_i$ with constant $1+C$.
This shift matters: the dual iteration starts at $w_1$.

For some $M>0$, $0<q<1$ and $N\ge0$, set $E_k=Mq^k$.
Let $w_\infty$ be the dual limit, $y_\infty$ its `dualG` prox image at step
$\rho$, and $v=(y_\infty-w_\infty)/\rho$. The bounds in `GeometricRate` are:

| Quantity | Bound | Range |
| --- | --- | --- |
| Errors of $w_{k+1}$ and $y_{k+1}$ relative to their limits | $E_k$ each | $k\ge0$ |
| Error of $Bz_{k+1}$ relative to $v$; norm of $r_{k+2}$ | $E_k/\rho$ each | $k\ge0$ |
| Error of $Ax_{k+2}$ relative to $b-v$ | $(1+q)E_k/\rho$ | $k\ge0$ |
| Norm of $s_{k+2}$ | $\lVert A^*\rVert E_k$ | $k\ge0$ |
| Distance of $(x_{k+2},z_{k+2},y_{k+2})$ to $S$ | $H E_k$ | $k\ge N$ |

The [noninjective example](../OptimlibTest/ADMMErrorBound.lean) takes
$f=0$, $g(z)=z^2$, $A(x_1,x_2)=x_1$ and $B=I$. The second coordinate of
$x_k$ alternates between $1$ and $-1$. The distance to the saddle set
tends to zero, but the distance to the saddle with second coordinate zero
is always at least one.

Replay the ADMM tests and inspect their axiom lists:

```sh
lake --wfail build
for f in OptimlibTest/*ADMM*.lean; do lake env lean -DwarningAsError=true "$f" || exit 1; done
```

## Primal-dual methods

In finite-dimensional real inner product spaces, take linear `A`, proper closed
convex `f,g` and real convex `h` with `L`-Lipschitz gradient.
On `dom f × dom g*`, set `ℒ(x,y) = f(x)+h(x)+⟪Ax,y⟫−g*(y)`.
[isFenchelSaddle_iff](../Optimlib/Duality/SaddleGap.lean) tests
`−∇h(x)−A*y ∈ ∂f(x)` and `Ax ∈ ∂g*(y)`. The restricted gap
`sup_{a∈X,b∈Y}(ℒ(x,b)−ℒ(a,y))` is nonnegative if `X×Y` contains a saddle.
On the full domains, `restrictedSaddleGap_eq_fenchelGap` gives
`fenchelGap` for `(f+h,g,A)`. [SaddleGap](../OptimlibTest/SaddleGap.lean) shows
zero gap on a singleton saddle test but infinite full gap.

Start anywhere with `τ,σ>0`. Write `P(F,t,r) = prox F t r`.
The **primal-first** scheme specializes
[Condat (2013)](https://doi.org/10.1007/s10957-012-0245-9)
and [Vũ (2013)](https://doi.org/10.1007/s10444-011-9254-8) to one map,
exact steps and no relaxation. For `h=0` it gives PDHG. Acceleration uses
the **dual-first** order of [Chambolle and Pock (2011)](https://doi.org/10.1007/s10851-010-0251-1).

| Result | Conditions and bound | Replay |
| --- | --- | --- |
| [Fixed steps](../Optimlib/Algorithm/PrimalDualSplitting.lean) | `x⁺ = P(f,τ,x−τ(∇h(x)+A*y))`, then `y⁺ = P(g*,σ,y+σA(2x⁺−x))`. `isPrimalDualStep_self_iff` identifies fixed points with saddles. | [PrimalDualSplitting](../OptimlibTest/PrimalDualSplitting.lean): `A=0` recovers proximal gradient; Moreau uses `1/σ`. |
| [Last iterates](../Optimlib/Algorithm/PrimalDualConvergence.lean) | With a saddle and `δ = τ⁻¹−σ‖A‖² > L/2`, `IsPrimalDualOrbit.tendsto` gives norm convergence to some saddle. The energy `E(u,v) = ‖u‖²/τ+‖v‖²/σ−2⟪Au,v⟫` relative to a saddle is nonincreasing and equivalent to the squared product norm. Increments vanish. | [PrimalDualConvergence](../OptimlibTest/PrimalDualConvergence.lean): for `f=h=0`, `g=δ_{0}`, `A=I`, `(x₀,y₀)=(1,0)`, steps `(2,1)` give divergence. |
| [Output averages](../Optimlib/Algorithm/PrimalDualErgodic.lean) | For `δ > L`, average **outputs 1 through N**, `N≥1`. `primalDual_average_le` bounds each comparison by `E(x₀−a,y₀−b)/(2N)`. For nonempty bounded domain subsets `X,Y`, `primalDual_restrictedSaddleGap_le` bounds the supremum by `((τ⁻¹+‖A‖) diam(X∪{x₀})² + (σ⁻¹+‖A‖) diam(Y∪{y₀})²)/(2N)`. | [PrimalDualErgodic](../OptimlibTest/PrimalDualErgodic.lean): with steps `(1/4,1)`, `[0,1]×{0}`, `N=7`, the last gap exceeds the restricted average bound `5/14`. The average’s full gap is infinite. |
| [Accelerated PDHG](../Optimlib/Algorithm/AcceleratedPDHG.lean) | Take `h=0`, `μ`-strongly convex `f`, `μ>0`, `z₀=x₀`. Compute `y⁺ = P(g*,σ,y+σAz)`, then `x⁺ = P(f,τ,x−τA*y⁺)`. Set `θ = 1/√(1+2μτ)`, `(τ⁺,σ⁺) = (θτ,σ/θ)`, `z⁺ = x⁺+θ(x⁺−x)`. For a saddle `(p,q)` and `τ₀σ₀‖A‖²<1`, `IsAcceleratedPDHGOrbit.energy_le` shows that `(σ/τ)(‖x−p‖²+‖z−x‖²)+‖y−q‖²+2σ⟪A(z−x),y−q⟫` is nonincreasing. `IsAcceleratedPDHGOrbit.norm_sub_sq_le` gives `‖xₖ−p‖² ≤ (‖x₀−p‖² + (τ₀/σ₀)‖y₀−q‖²) / (1+k(√(1+2μτ₀)−1))²` for `k≥0`. | [AcceleratedPDHG](../OptimlibTest/AcceleratedPDHG.lean): `τₖσₖ=3/4`, `xₖ²≤19/(1+k)²`, infinite first full gap. |

**ADMM alignment.** For fixed PDHG with `τσ‖A‖²≤1`, use penalty `σ`, unscaled
multiplier `u` for `Ax−z=0` and update `z⁺ = P(g,1/σ,Ax+u/σ)` first.
[LinearizedADMM.isPrimalDualOrbit_iff](../Optimlib/Algorithm/PrimalDualADMM.lean)
aligns `y = P(g*,σ,u+σAx) = u+σ(Ax−z⁺)` **from index zero**. The
proximal correction `τ⁻¹I−σA*A` gives `x⁺ = P(f,τ,x−τA*y)` and `u⁺ = y+σA(x⁺−x)`.
[PrimalDualADMM](../OptimlibTest/PrimalDualADMM.lean) checks two steps:
`u₀=2` cannot replace `y₀=1`.

Compare [O’Connor and Vandenberghe (2020)](https://doi.org/10.1007/s10107-018-1321-1).
`LinearizedADMM.exists_liftFactor` supplies `D*D = (τσ)⁻¹I−A*A`
via a [positive square root](../Optimlib/Analysis/OperatorSquareRoot.lean)
([OperatorPolar](../OptimlibTest/OperatorPolar.lean)).
Add zero-cost `w=Dx`. Ordinary ADMM updates `(z,w)` before `x`.
[LinearizedADMM.drPoint_eq_iterate](../Optimlib/Algorithm/LiftedADMM.lean)
identifies `(yₖ−σAxₖ,−σDxₖ)` with the lifted dual point at **step k+1**,
after `k` Douglas–Rachford iterations from step one.
[LiftedADMM](../OptimlibTest/LiftedADMM.lean) shows why starting earlier or
omitting nonzero `D` can fail.

**Step-size boundary.** For $h=0$, $\tau,\sigma>0$ and
$\tau\sigma\lVert A\rVert^2\le1$, [LinearizedADMM.lift_isSaddle_iff](../Optimlib/Algorithm/LiftedADMMConvergence.lean)
identifies lifted saddles with $((Ax,Dx),x,(y,0))$ for Fenchel saddles
$(x,y)$. The lifted maps are injective because the first is $-I$ and
$\lVert Ax\rVert^2+\lVert Dx\rVert^2=(\tau\sigma)^{-1}\lVert x\rVert^2$.
Given a Fenchel saddle, `LinearizedADMM.IsOrbit.tendsto` gives
$(X_n,Z_n,U_n)\to(x,Ax,y)$ and $P.\mathrm{dual}(X_n,U_n)\to y$ for
some Fenchel saddle $(x,y)$. With $Y_0=P.\mathrm{dual}(X_0,U_0)$,
`LinearizedADMM.tendsto_primalDualOrbit` gives convergence of PDHG
to a Fenchel saddle. This does not identify $U_n$ with $Y_n$ step by step.
The [boundary test](../OptimlibTest/LiftedADMM.lean) uses
$\tau=1/2$, $\sigma=2$, $A=I$, $D=0$: the factor itself need not be injective.

[FenchelCertificate](../Examples/FenchelCertificate.lean) checks a common full gap,
not common iterates, for dual gradient and PDHG on `‖x−b‖²/2+λ‖Ax‖₁`, `λ>0`.

## Proximal backtracking

Use [the composite model](convex-analysis.md#proximal-gradient-and-restart)
F = f+g, a minimizer p, any x₀, M₀ > 0 and β > 1.
[ProximalBacktracking](../Optimlib/Algorithm/ProximalBacktracking.lean)
tries M = Mₖβʲ in increasing order of j ≥ 0. Set z = prox of g at
y−∇f(y)/M with step 1/M. Accept the first trial satisfying

> f(z) ≤ f(y) + ⟪∇f(y),z−y⟫ + M‖z−y‖²/2.

Keep xₖ₊₁ = z and Mₖ₊₁ = M. This tests f, not g at y. For any feasible u,
`ProximalModelAccepts.step_le` gives
F(z)−F(u) ≤ M(‖y−u‖²−‖z−u‖²)/2.
[One axis of an anisotropic quadratic](../OptimlibTest/ProximalBacktracking.lean)
accepts M=1 although the global Lipschitz constant L is 4.

The algorithm does not read L. For the bound let M̄ = max(M₀,βL).
The accepted curvatures never decrease and are at most M̄.
`ProximalBacktracking.trials_le` bounds the total number of prox calls
for N updates by N+J, with J the least j such that M₀βʲ ≥ L.
If M₀ ≥ L, including L=0, the method uses the fixed step 1/M₀.
This adapts curvature, not the [restart interval](convex-analysis.md#restart).

- [ISTA](../Optimlib/Algorithm/BacktrackingISTA.lean) takes y=xₖ.
  Iterates converge to a minimizer. For N ≥ 1,
  `ProximalBacktracking.ista_gap_le_sum` bounds F(x_N)−F(p) by
  ‖x₀−p‖² divided by twice the sum of 1/Mᵢ for
  i=1,…,N, hence by M̄‖x₀−p‖²/(2N).
- [FISTA](../Optimlib/Algorithm/BacktrackingFISTA.lean) uses
  `acceleratedExtrapolate` with momentum (k−1)/(k+2) after the initial
  step, rather than the recursive momentum of Beck and Teboulle (2009).
  The potential starts at ‖x₀−p‖² and does not increase.
  `ProximalBacktracking.fista_gap_le` gives 2M_N‖x₀−p‖²/(N+1)² for N ≥ 1.
  For ε > 0 it suffices that N+1 ≥ √(2M̄‖x₀−p‖²/ε).
  [BacktrackingFISTA](../OptimlibTest/BacktrackingFISTA.lean) checks
  infeasible extrapolation and a nonmonotone objective.

In the [2×3 example](../Examples/MatrixCompletion.lean), observe only
entry (0,2), with value 3. Set λ=1 and start at zero. Both methods
reject curvatures 1/4 and 1/2, then accept 1.
The resulting rank-one matrix has entry 2 and satisfies the optimality
condition. The two error bounds specialize to 4/N and 16/(N+1)².

## Coordinate descent

Use F = f + ∑ᵢ gᵢ on m ≥ 1 nonoverlapping blocks. Start at a feasible x₀.
Use convex differentiable f with L-Lipschitz gradient, proper closed convex
gᵢ, a minimizer p, and a common step t > 0 with Lt ≤ 1. Write e(x)=F(x)−F(p).
[blockCoordinateStep](../Optimlib/Algorithm/BlockCoordinate.lean) changes
only xᵢ, to the prox of gᵢ at xᵢ−t∇ᵢf(x) with step t. It preserves feasibility
and decreases F by at least ‖x⁺−x‖²/(2t). A point is optimal if **all**
blocks are fixed. [One fixed block](../OptimlibTest/BlockCoordinate.lean)
does not suffice.

For [exact scalar Lasso minimization](../Optimlib/Algorithm/LassoCoordinate.lean),
use column aⱼ, residual r = Bw−b and λ>0. A zero column gives wⱼ⁺=0.
Otherwise `lassoCoordinateValue` thresholds wⱼ−⟪aⱼ,r⟫/‖aⱼ‖² at λ/‖aⱼ‖².
Add (wⱼ⁺−wⱼ)aⱼ to r. [Unequal column lengths](../OptimlibTest/LassoCoordinate.lean)
can rule out a single t that reproduces every exact step. The rates below
are for the common step, not this column-dependent choice.

### Sweeps versus random draws

- [Cyclic](../Optimlib/Algorithm/CyclicCoordinate.lean): each sweep uses
  a fixed permutation and the latest point, not simultaneous updates.
  For C = 1/t+√m L, `cyclicSweep_subgradient` bounds a subgradient norm
  at the end by C times the distance between the two endpoints.
  If distance to the solution set is at most R throughout the initial
  sublevel, `cyclicCoordinate_gap_le` bounds the error after k sweeps by
  max(e(x₀),4tC²R²)/(k+1). With [quadratic growth](convex-analysis.md#polyhedral-growth)
  α>0 on that sublevel, the factor per sweep is 1/(1+α/(4tC²)), without
  R. [CyclicCoordinate](../OptimlibTest/CyclicCoordinate.lean) tests a
  rank-deficient design and the effect of missing a block.
- [Randomized](../Optimlib/Algorithm/RandomizedCoordinate.lean): draw one
  block uniformly with replacement. Summing the
  [one-block model changes](../Optimlib/Algorithm/BlockCoordinateModel.lean)
  recovers the full model change. After N ≥ 1 draws, `randomizedCoordinate_gap_le`
  bounds the expected error by m(e(x₀)+‖x₀−p‖²/(2t))/N. With proximal PL
  coefficient μ on the initial sublevel and 0 < tμ ≤ 1, the bound becomes
  (1−tμ/m)ᴺe(x₀). For Lasso use `lasso_randomizedCoordinate_gap_le`.
  [BlockCoordinateModel](../OptimlibTest/BlockCoordinateModel.lean) checks
  the sum identity. [RandomizedCoordinate](../OptimlibTest/RandomizedCoordinate.lean)
  counts repeated draws: a single path may make no progress.

These are fixed-order and uniform common-step variants of the block
methods studied by Tseng (2001) and Nesterov (2012). One sweep takes
m block updates. A random draw is one update, not one sweep.

## Variance reduction

[FiniteSumModel](../Optimlib/Analysis/FiniteSumVariance.lean) uses the
mean F of n ≥ 1 convex functions with L-Lipschitz gradients gᵢ.
Only F must be μ-strongly convex, 0 < μ ≤ L. Let p minimize F and
e(x)=F(x)−F(p). There is no nonsmooth term or uniform gradient bound.
Sample uniformly with replacement. At each draw, x and the table a
must depend only on previous draws. [FiniteSampling](../Optimlib/Analysis/FiniteSampling.lean)
models this with `PrefixAdapted` and resampling on finite histories.

The estimate vᵢ=gᵢ(x)−aᵢ+mean(a) has conditional mean ∇F(x) and
conditional second moment at most 4L e(x)+2A, where
A=meanᵢ ‖aᵢ−gᵢ(p)‖². Individual gᵢ(p) need not vanish.
[FiniteSumVariance](../OptimlibTest/FiniteSumVariance.lean) gives an
example where writing the new entry **before** forming vᵢ changes
the expected estimate at p from 0 to 1/2.

### SVRG

[SVRG](../Optimlib/Algorithm/SVRG.lean) starts each epoch at its snapshot s
and uses aᵢ=gᵢ(s) for m ≥ 1 updates x⁺=x−ηvᵢ. The next snapshot is
the mean of the m **inputs**, not the final point or a randomly selected
iterate. This is an averaging variant of Johnson and Zhang (2013).
For η>0 and 2Lη<1 set ρ=(1/(μηm)+2Lη)/(1−2Lη).
[FiniteSumModel.svrgOrbit_le](../Optimlib/Algorithm/SVRGEpoch.lean) bounds
expected error after K epochs by ρᴷe(s₀). It gives a geometric decrease
only for ρ<1. Taking η=1/(8L) and m≥32L/μ gives ρ≤2/3. For m=1 the
snapshot does not change. See [SVRG tests](../OptimlibTest/SVRG.lean).
The counted run uses at most K(n+2m) component gradient evaluations:
one full mean per epoch and two queries per draw.

### SAGA

[SAGA](../Optimlib/Algorithm/SAGATable.lean) starts at x₀ with
aᵢ=gᵢ(x₀). Use the old table and mean to take x⁺=x−ηvᵢ, then store
gᵢ(x), not gᵢ(x⁺). Add (gᵢ(x)−aᵢ)/n to the old mean. The history costs
n+N component gradients for N draws. For this smooth version of Defazio,
Bach and Lacoste-Julien (2014), take 0<η≤1/(6L). Set
V=‖x−p‖²+4nη²A and ρ=1−min(μη,1/(2n)).
[SAGA.expected_distance](../Optimlib/Algorithm/SAGA.lean) bounds the
expected **squared** distance at N by ρᴺV₀. The expected objective error
is at most (L/2)ρᴺV₀. [SAGA tests](../OptimlibTest/SAGA.lean) check
repeated indices and why x=p alone does not force vᵢ=0.

For a bound Cρᵏ with 0<ρ<1 and target ε>0, zero steps suffice for C≤ε.
Otherwise take at least ⌈log(ε/C)/log ρ⌉ steps. Count **epochs** for
`svrgEpochCount` and **draws** for `SAGA.sufficientSteps`.

### What does one sample select?

[FiniteSumMethods](../Examples/FiniteSumMethods.lean) averages u²+v
and v²−v. From (1,1), with step 1/16, a sampled **component** gives
the same first SVRG or SAGA point as full gradient descent: (15/16,15/16).
A sampled **coordinate** changes just one entry. The example enumerates
all four two-draw histories, including repeated draws. For L=2 and μ=1,
the SVRG bound has factor 2/3 per 64-draw epoch and the SAGA bound
has factor 15/16 per draw. These factors use different work units.

## Frank-Wolfe methods

On a nonempty compact convex set `C` in a real Hilbert space, take convex `f`
differentiable at each point. Start at `x₀∈C`. Choose any minimizer `s`
of `⟪∇f(x),·⟫` over `C` (`exists_linearMinOracle`).
Following [Jaggi, *Revisiting Frank-Wolfe: Projection-Free Sparse Convex
Optimization* (2013)](https://proceedings.mlr.press/v28/jaggi13.html),
[frankWolfeGap_certificate](../Optimlib/Algorithm/FrankWolfe.lean) gives
`0 ≤ e(x) = f(x)−min_C f ≤ G(x) = ⟪∇f(x),x−s⟫`. Ties preserve
`G`; `frankWolfeGap_eq_zero_iff` characterizes optimality.

Use `x⁺ = x+γ(s−x)`, `γ = 2/(k+2)`. Require
`f(x+γ(s−x)) ≤ f(x)+γ⟪∇f(x),s−x⟫+γ²C_f/2` for all `x,s∈C`,
`γ∈[0,1]`, `C_f≥0`. An `L`-Lipschitz gradient allows
`C_f = L diam(C)²`. `IsFrankWolfeOrbit.objective_le` gives
`e(xₖ) ≤ 2C_f/(k+2)` for `k≥1`. For `N≥2`,
`IsFrankWolfeOrbit.exists_gap_le` gives `G(xₖ) ≤ 12C_f/N` for **some**
`⌊N/2⌋ ≤ k < N`. [FrankWolfe](../OptimlibTest/FrankWolfe.lean) checks simplex
ties, one-step linear minimization and a positive gap after zero.
Slope one on `ℝ` has no minimizer.

Compare [Lacoste-Julien and Jaggi, *On the Global Linear Convergence of
Frank-Wolfe Optimization Variants* (2015)](https://arxiv.org/abs/1511.05932).
Here Hoffman’s bound replaces pyramidal width. Names below are relative to
`Optimlib.FrankWolfe`. In finite dimension take the hull `C` of `m≥1` indexed
atoms. Require `μ`-strong convexity (`μ>0`) and `L`-Lipschitz gradient on `C`.
Take `B>0`, `B ≥ L diam(C)²`, `γ = min(γ_max,−⟪∇f(x),d⟫/B)`.
[IsSmoothModel.decrease](../Optimlib/Algorithm/FrankWolfeRate.lean) covers
extrapolation without assuming chord curvature there. For `eₖ=e(xₖ)`
and `N≥0`, the exponents count guaranteed contractions.

| Result | Conditions and bound | Replay |
| --- | --- | --- |
| [Weights](../Optimlib/Algorithm/FrankWolfeVariants.lean) | Start with probability weights `a`. Updates preserve feasibility and move the barycenter by `γd`. For the linearization, `s` minimizes over all atoms; `v` maximizes over active (positive-weight) atoms. | [FrankWolfeVariants](../OptimlibTest/FrankWolfeVariants.lean): ties, repeated atoms and excluded zero weights. |
| [Geometry](../Optimlib/Algorithm/FrankWolfeGeometry.lean) | `exists_weight_correction` represents minimizer `p` by `b` with `‖a−b‖₁ ≤ K‖x−p‖` for uniform `K>0`. `exists_geometric_bound` gives `⟪∇f(x),v−s⟫² ≥ 2μ_A e(x)` with `μ_A = 4μ/K²`. | [FrankWolfeGeometry](../OptimlibTest/FrankWolfeGeometry.lean): arbitrary representations fail at a diamond’s center. |
| [Away steps](../Optimlib/Algorithm/AwayStep.lean) | Choose greater descent: `s−x` (cap 1, wins ties) or `x−v` (cap `aᵥ/(1−aᵥ)`, disabled on singleton support). For support size `rₖ`, `D` capped away steps (drops) and `J` support increases, `IsAwayStepOrbit.drop_count_le` gives `D+r_N ≤ r₀+J`, `D+J ≤ N`. `IsAwayStepOrbit.linear_rate` gives `e_N ≤ (1−min(1/2,μ_A/(4B)))^⌊max(0,N+1−r₀)/2⌋ e₀`. | [AwayStep](../OptimlibTest/AwayStep.lean): full forward steps are not drops. Away step: `1/3` instead of `15/16`. |
| [Pairwise steps](../Optimlib/Algorithm/PairwiseFrankWolfe.lean) | Use `d = s−v`, cap `aᵥ`. Consecutive full transfers strictly decrease `f` while moving or merging the run’s starting masses. With `m^m` possible assignments, `IsPairwiseOrbit.transfer_count_lt` gives **fewer than** `m^m` consecutive transfers. `IsPairwiseOrbit.linear_rate` gives `e_N ≤ (1−min(1/2,μ_A/B))^⌊N/(m^m)⌋ e₀`. | [PairwiseFrankWolfe](../OptimlibTest/PairwiseFrankWolfe.lean): a swap preserves support size before a merge. |

[SimplexAlgorithms](../Examples/SimplexAlgorithms.lean) checks feasible first
steps from uniform weights for all three methods and projected gradient
on a simplex quadratic. At `(1/2,1/2,0)` the Frank-Wolfe gap and gradient
mapping both vanish.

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

For [polyhedral composite objectives](../Optimlib/Convex/PolyhedralGrowth.lean)
F(x) = h(Bx)+g(x), use a differentiable μ-strongly convex h (μ > 0),
proper polyhedral g and a minimizer p. For x in the domain, set
r = g(x)−g(p)+⟪∇h(Bp),B(x−p)⟫ ≥ 0. The solution set is exactly
Bx=Bp and r=0 in the domain. Describe g there by m affine rows.
Each residual's positive part is at most r, so the vector norm is at
most √m r. With the equality residual, Hoffman gives
dist(x,argmin F) ≤ K(‖B(x−p)‖+r). The objective error controls
μ‖B(x−p)‖²/2 + r. This yields [quadratic growth on each sublevel](convex-analysis.md#polyhedral-growth),
not a global linear error bound. [PolyhedralGrowth](../OptimlibTest/PolyhedralGrowth.lean)
tests redundant rows and lower-dimensional domains.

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

## Directional KKT sensitivity

For a finite-dimensional nonlinear program, fix a KKT triple with $C^2$
data, independent active constraint gradients (LICQ), and `StrongSOSC`.
[`LICQ.exists_directionalKKT_branch`](../Optimlib/Optimality/KKTDirectional.lean)
describes the locally unique Lipschitz KKT branch $S$ near this triple,
not a selection of global minimizers. For $d=(v,a,b)$ the limit of
$(S(td')-S(0))/t$ as $t\downarrow0$, $d'\to d$ is the unique primal-dual
response of a quadratic program. With $H$ the Lagrangian Hessian, minimize
$\langle Hu,u\rangle/2-\langle v,u\rangle$ subject to:

- $Dh\,u=b$ for equalities.
- $Dg_i\,u=a_i$ for positive multipliers. Their derivatives can have either sign.
- $Dg_i\,u\le a_i$ for active rows with zero multiplier. Their derivatives
  are nonnegative and complementary to these inequalities.

Inactive rows impose no constraint and have zero multiplier derivative.
Only curvature on differences of feasible directions is needed. The
[directional tests](../OptimlibTest/KKTDirectional.lean) include negative
normal curvature and loss of uniqueness with dependent rows. Compare
[Pacaud, \3.2](https://arxiv.org/pdf/2504.15851#page=10).

For a [parameterized residual](../Optimlib/Optimality/KKTChainRule.lean)
$G(\theta,z)$ on a complete parameter space, assume a strict derivative
at the base point. The right-hand side is $-D_\theta G\,d$. If the response in direction $d$ is $w$, then
the upper loss $\ell(\theta,S(\theta))$ has directional derivative
$D\ell(d,w)$. Under strict complementarity use the active-row system
$J=D_zG$, $B=D_\theta G$. The forward product solves $Jw=-Bd$.
For a covector $v$, solve $\lambda\circ J=v$; the reverse product is
$-\lambda\circ B$. Its evaluation on $d$ equals $v(w)$. Add the direct
parameter derivative of the loss. These are dual maps, so the product
space needs no extra inner product.

In [BilevelSensitivity](../Examples/BilevelSensitivity.lean), minimizing
$x^2$ subject to $x\le r$ gives response $(\min(r,0),\max(-2r,0))$.
At zero the directional response uses the same formula with $d$ in place
of $r$. It is not additive. The loss $r+2x$ has derivatives $3$ for
$r<0$ and $1$ for $r>0$. At zero its directional derivatives along $-1$
and $1$ are $-3$ and $1$, respectively.

```sh
lake --wfail build
lake env lean -DwarningAsError=true OptimlibTest/KKTDirectional.lean
lake env lean -DwarningAsError=true OptimlibTest/KKTChainRule.lean
lake env lean -DwarningAsError=true Examples/BilevelSensitivity.lean
```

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

## SDP feasibility margins

[Tang and Lim (2026)](https://arxiv.org/abs/2612.27844) ask two separate
questions. For real symmetric matrices $A_i$ of order $n\ge1$, let
$A(X)_i=\operatorname{tr}(A_iX)$ and $A^*x=\sum_i x_iA_i$. The
[paper example](../Examples/TangLim2026.lean) uses `rowMap` and
`adjoint_rowMap_apply` for equation (3).

- **Primal (P):** Is there an $X\succeq0$ with $A(X)=b$?
- **Dual (D):** Is there an $x$ with $A_0+A^*x\succeq0$? Use $y=-x$
  for the library's slack $A_0-A^*y$.

Both answers can be yes. If $b=0$ or $A_0\succeq0$, zero solves the
corresponding problem. Otherwise the [sign tests](../Optimlib/Cone/PositiveSemidefinite/Feasibility.lean)
use the [smallest eigenvalue](../Optimlib/Cone/PositiveSemidefinite/MinEigenvalue.lean)
and the **maximum coordinate norm**, not the Euclidean norm:

$$
f_P=\max_{\lVert x\rVert_\infty=1}
  \min\{\lambda_{\min}(A^*x),-b^\top x\},\qquad
f_D=\max_{t\ge0,\ \lVert(t,x)\rVert_\infty=1}
  \lambda_{\min}(tA_0+A^*x).
$$

| Margin | Negative | Positive |
| --- | --- | --- |
| `sdpPrimalMargin`, [§2.1, (4)](https://arxiv.org/pdf/2612.27844#page=2), at least one row | Feasible: $b$ is in the interior of the image of the PSD cone. The image need not be closed. | Infeasible: some $x$ satisfies $A^*x\succ0$ and $b^\top x<0$. |
| `sdpDualMargin`, [Appendix F.1, (135)](https://arxiv.org/pdf/2612.27844#page=27) | Infeasible. | Strictly feasible. If the maximizing scale is zero, positive definiteness persists at some $t>0$ before rescaling. |

**Zero gives no decision.** Repeating the same trace constraint twice
gives $f_P=0$ even with a positive definite solution. The
[weakly infeasible system](../OptimlibTest/WeaklyInfeasible.lean) also has
$f_P=0$. In the [dual tests](../OptimlibTest/SDPFeasibility.lean), the matrix
$\left(\begin{smallmatrix}0&z\\z&x-1\end{smallmatrix}\right)$ gives $f_D=0$
for every $z$. For $z=0$ take $x=1$. For $z=1$ the determinant is always
$-1$.

Given $|\hat f-f|\le\epsilon/2$, `sdpPrimalMargin_test` and
`sdpDualMargin_test` certify the sign only when $|\hat f|>\epsilon/2$.
Otherwise $|f|\le\epsilon$, including at equality. The example's
`dual_test` then uses the [exact coefficient criterion](../Optimlib/Cone/PositiveSemidefinite/Charpoly.lean):
$M\succeq0$ iff the coefficients of degrees $0$ through $n-1$ in
$\det(zI+M)$ are nonnegative. This is the characteristic polynomial of
$-M$. The test still requires **existence** of an $x$ satisfying those
inequalities.

### Smoothed running time

The [diagonal-shift guide](sdp/sdp-diagonal-shifts.md) bounds the cost of
deciding feasibility. The estimates count **slow decisions**, not wrong
answers. In the [worked example](../Examples/TangLim2026.lean),
`adaptive_primal` tests $-f_P$ and `adaptive_dual` tests $f_D$.
Both assume a correct exact decision when the probes are inconclusive.

- [`AdaptiveSign.run`](../Optimlib/Algorithm/AdaptiveSign.lean) doubles
  the requested precision from one bit up to, but not including,
  $B=(2n)^m$. The procedure does not use the noise level or the original
  input length. `run_correct` and `run_cost_bounds` check the decisions and
  the sum of the supplied costs, not the implementation of the probes.
- [`SymmetricGrid.primal_margin_small` and `dual_margin_small`](../Optimlib/Cone/PositiveSemidefinite/Grid.lean)
  prove small-value bounds from explicit inequalities on the data.
  They combine [a shift of one matrix](../Optimlib/Cone/PositiveSemidefinite/MarginShift.lean)
  with [a count of the remaining draws](../Optimlib/Analysis/DiagonalShift.lean).
  With $W=2^\ell$ the bound is $2mn/W$ for independent upper triangular
  entries (`perturb`) and $2m/W$ for one scalar times the identity per
  matrix (`perturbIdentity`). At zero tolerance, only $b\ne0$ or
  $A_0\not\succeq0$ is required for the corresponding bound.
- In the [partial-grid counterexample](../OptimlibTest/SDPPartialGrid.lean),
  only the diagonal of the first matrix is random. The other matrices keep
  their full grids. For $n=2k$ and $m=k^2+1$, the dual margin is zero with
  probability at least $W^{-2k}$, even after fixing the other draws.
  See [Counterexample 6](sdp/sdp-diagonal-shifts.md#when-one-matrix-has-only-diagonal-noise)
  for why the full-grid exponent cannot hold uniformly under this conditioning.
- `adaptive_primal_tail` and `adaptive_dual_tail` give the uniform tail
  and all integer moments for either model. `UniformCost.moment_le_two`
  gives the grid width sufficient for a polynomial moment bound.
  `grid_cost` is the fixed-precision estimate behind the paper's (9).
- `adaptive_grid` takes the paper's **stronger** small-value estimate
  as a hypothesis. The [weighted estimate](../Optimlib/Analysis/WeightedTail.lean)
  also covers dependent draws with a bounded second moment of their
  density relative to the uniform grid.

For dense rational inputs, use [`DenseSDP.primal_margin_small` and
`DenseSDP.dual_margin_small`](../Optimlib/Cone/PositiveSemidefinite/DenseMargin.lean)
at $16N$ bits. Use `dense_primal_cost` or `dense_dual_cost` in the
example for the associated cost bound. These results do not supply the
stronger probability estimate required by `dense_grid_moment`.

For a matrix witness near a fixed real subspace, use
[`primal_matrix_event_le` or `dual_matrix_event_le`](../Optimlib/Cone/PositiveSemidefinite/MatrixSubspace.lean).
For a rational subspace selected after sampling with height at most
$D$, where $1\le D<\sqrt{2}$, see `adaptive_matrix_primal` and `adaptive_matrix_dual`
in the [example](../Examples/TangLim2026.lean).
For a vector witness in a [fixed subspace](sdp/sdp-subspace-margins.md),
use [`primal_subspace_le` or `dual_subspace_le`](../Optimlib/Cone/PositiveSemidefinite/VectorSubspace.lean).
For a sparse witness with support chosen after sampling, use
[`primal_sparse_le` or `dual_sparse_le`](../Optimlib/Cone/PositiveSemidefinite/SparseMargin.lean).
For either witness type with a rational subspace chosen after sampling,
use [`exists_adaptive_height_bounds`](../Optimlib/Cone/PositiveSemidefinite/AdaptiveSubspace.lean)
for any real height limit $D\ge1$. The [public API tests](../OptimlibTest/AdaptiveSubspace.lean)
cover the four choices of witness and margin. For a joint rank and
height budget, use `adaptive_low_height` in the [example](../Examples/TangLim2026.lean).
See the [counting guide](rational-subspace-count.md) for the height count.

For the high-cost case, use
[`TranslationCount.high_cost`](../Optimlib/Cone/PositiveSemidefinite/TranslationProbability.lean).
At $W\ge n^{100000}$ it bounds the probability for each margin by
$W^{-0.001m/2}$. Both witnesses must be farther than $B^{-60}$ from
every rational subspace of cost below $0.001m$. See
[`both_margins`](../OptimlibTest/TranslationGeometry.lean) for the full assumptions.
For other tolerances, use `high_cost_expect_le` with a witness predicate,
a cross bound for each ordered pair of witnesses and `TranslationCount.Precision`.
To check the range left after excluding both events, see `remaining_range`
in the example. It does not bound the probability of this range.

For the [record-based precision schedule](sdp/sdp-record-precision.md), use
[`DenseSDP.primal_record` or `dual_record`](../Optimlib/Cone/PositiveSemidefinite/DenseRecord.lean)
at $O(N\log m)$ bits. These theorems give the normalized witnesses and
the alternative between high cost and a selected subspace, not a
probability bound. Use [`exists_record_low_le`](../Optimlib/Cone/PositiveSemidefinite/RecordLowHeight.lean)
for the low-height event. Use [`record_high_le`](../Optimlib/Cone/PositiveSemidefinite/RecordHighCost.lean)
for the high-cost event at the record precision.

Use [`record_labels`](../Optimlib/Cone/PositiveSemidefinite/RecordLabels.lean)
for the finite alphabet and the number of labels in a short interval.
For a common list of keys at fixed rank, use `exists_record_minor_cover`
as in [`record_table`](../OptimlibTest/MinorCatalogue.lean).
[`RecordLabels`](../OptimlibTest/RecordLabels.lean) checks uniqueness at
the last stage of both schedules. Use
[`record_fresh`](../Optimlib/Cone/PositiveSemidefinite/RecordFresh.lean)
for short intervals under a fresh uniform draw, and
[`Scheduled.exists_complement`](../Optimlib/Cone/PositiveSemidefinite/ComplementDirections.lean)
to select integer directions before the two auxiliary draws.
See the [short interval](../OptimlibTest/ShortInterval.lean) and
[grid comparison](../OptimlibTest/AuxiliaryGrid.lean) examples.
For the exponent loss from large fixed coefficients, see
[`rounded_record` and `rounded_small`](../OptimlibTest/PowerCharges.lean)
on the two schedules.

Use [`exists_record_factorization`](../Optimlib/Cone/PositiveSemidefinite/RecordFactorization.lean)
with positive definite stage matrices to obtain a common change of
basis on at least half the draws. Use `column_polynomials` to read the
degrees and variables of a column, and `exists_recovery` for common
measurements on affine spaces. See the
[public examples](../OptimlibTest/SharedMeasurements.lean).
For the full grid use [`exists_stage_factorization`](../Optimlib/Cone/PositiveSemidefinite/StageFactorization.lean).
It derives positive definiteness from the slack estimates for the
chosen pair. See [`StageMatrix`](../OptimlibTest/StageMatrix.lean)
for both margins and the variable count.
Use [`exists_record_pivots`](../Optimlib/Cone/PositiveSemidefinite/RecordPivots.lean)
with a matrix approximation and either record schedule. Use
[`Stage.fitted`](../Optimlib/Analysis/PairedPivot.lean) to correct the
retained columns and [`Stage.position_bounds`](../Optimlib/Analysis/PivotPositions.lean)
to bound the number of remaining positions. See
[`PairedPivot`](../OptimlibTest/PairedPivot.lean) for both schedules.

For the full-grid probability bound,
[`sufficientPrecision_of_estimates`](../Optimlib/Cone/PositiveSemidefinite/RecordProbability.lean)
requires the vector and matrix record probability estimates.
See [`RecordProbability`](../OptimlibTest/RecordProbability.lean) for
these assumptions and the precision comparisons. For [shared parameters](sdp/sdp-log-precision.md)
use [`RationalFamily.weighted_target_le_of_size`](../Optimlib/Analysis/RowLaw.lean).
For separate parameter blocks use [`block_target_le`](../Optimlib/Analysis/RowBlock.lean).
Both accept independent finite row laws and construct candidate lists.
Use [`table_count_of_polynomials`](../Optimlib/Analysis/PolynomialTable.lean)
to count label tables from restrictions to a fixed number of positions.
See the [public examples](../OptimlibTest/RowCompression.lean).
The [paired count](sdp/sdp-paired-count.md), the
[stable-cost bound](sdp/sdp-precision.md), and the
[coefficient budget](sdp/sdp-coefficient-budgets.md) still have unverified
steps. The unrestricted linear-precision bound remains open.
The machine bit bounds and the unrestricted $W^{-cm}$ estimate from Proposition 2
and Appendix F.2 are not formalized here. See the authors' separate
[Lean proof of Theorem 1](https://github.com/TTYmath/SDPFeasibility_Lean/blob/0c41fec78ee01ededc0bfe4387f330e11d06c3a5/SmoothedSDP/PaperTheorem.lean#L16)
for the full-grid result with $\ell\ge C\log_2 n$. Optimlib does not
import that project or provide an executable SDP solver.

```sh
lake --wfail build
lake env lean -DwarningAsError=true Examples/TangLim2026.lean
lake env lean -DwarningAsError=true OptimlibTest/AdaptiveSign.lean
lake env lean -DwarningAsError=true OptimlibTest/SDPGrid.lean
lake env lean -DwarningAsError=true OptimlibTest/SDPPartialGrid.lean
lake env lean -DwarningAsError=true OptimlibTest/RecordLabels.lean
lake env lean -DwarningAsError=true OptimlibTest/MinorCatalogue.lean
lake env lean -DwarningAsError=true OptimlibTest/PowerCharges.lean
lake env lean -DwarningAsError=true OptimlibTest/SharedMeasurements.lean
lake env lean -DwarningAsError=true OptimlibTest/StageMatrix.lean
lake env lean -DwarningAsError=true OptimlibTest/PairedPivot.lean
lake env lean -DwarningAsError=true OptimlibTest/ShortInterval.lean
lake env lean -DwarningAsError=true OptimlibTest/AuxiliaryGrid.lean
lake env lean -DwarningAsError=true OptimlibTest/RecordProbability.lean
lake env lean -DwarningAsError=true OptimlibTest/SDPFeasibility.lean
lake env lean -DwarningAsError=true OptimlibTest/WeaklyInfeasible.lean
```

## Homogeneous self-dual embedding

For $Ax=b$, $x\in K$, use the positive dual cone and slack $c-A^*y$.
The [embedding](../Optimlib/Problem/HomogeneousEmbedding.lean) adapts
[O’Donoghue et al.](https://web.stanford.edu/~boyd/papers/scs.html)
to this sign convention. Use the Euclidean product
$C=K\times Y\times\mathbb R_+$, with $u=(x,y,\tau)\in C$, and require

$$
Qu=(\tau c-A^*y,\ Ax-\tau b,\ \langle b,y\rangle-\langle c,x\rangle)
=(s,0,\kappa)\in C^*.
$$

Skew-adjointness gives $\langle x,s\rangle=\tau\kappa=0$.

1. If $\tau>0$, normalize **both** $x$ and $y$ by $\tau$. They are
   feasible with zero gap. Conversely any such pair embeds at $\tau=1$.
   After facial reduction the primal optimizer lifts, but the normalized
   multiplier must still satisfy the original dual slack test.
2. If $\kappa>0$, $\tau=0$ and at least one strict inequality holds.
   If $\langle b,y\rangle>0$, then $-y$ certifies primal infeasibility.
   If $\langle c,x\rangle<0$, then $x\in K$, $Ax=0$ certifies dual
   infeasibility. This ray proves primal unboundedness **only with a
   feasible base point**. [Both certificates](../OptimlibTest/HomogeneousEmbedding.lean)
   can hold at once.
3. If $\tau=\kappa=0$, these scalars alone give no decision. The zero
   point always qualifies, but the vectors can still certify infeasibility.
   Use [`zero_scalars_primal_certificate`](../OptimlibTest/HomogeneousEmbedding.lean)
   for an example with $K=\mathbb R_+$, $A=0$ and $b=c=x=y=1$.
   In the [weakly infeasible SDP](../OptimlibTest/WeaklyInfeasible.lean),
   $X\succeq0$, $X_{11}=0$, $X_{12}=1$ are inconsistent, but the matrices
   $((t,1),(1,1/t))$ approach the requested entries as $t\downarrow0$.
   There is no strict separator. With zero cost, even the nonzero ray
   $\mathrm{diag}(0,1)$ gives no decision.

[Two-phase simplex](../Optimlib/Algorithm/HomogeneousLP.lean) gives an
embedding solution with $\tau+\kappa>0$ for every LP, including dependent
equations. This is an existence result, not a guarantee about a particular
iteration. The [SOCP and SDP examples](../Examples/ConicEmbedding.lean)
check the normalized certificates against the cone-specific optimality
and projection formulas.

In finite dimension [homogeneous splitting](../Optimlib/Algorithm/HomogeneousSplitting.lean)
uses $J=\Pi_C$ first, then $R=(I+Q)^{-1}$. A fixed point $w$ gives
$u=Jw$ and $w=u-Qu$; conversely any embedding solution gives this fixed
point. The iterates and their projections converge. For any fixed point
$p$, $(k+1)\lVert R(2Jw_k-w_k)-Jw_k\rVert^2\le\lVert w_0-p\rVert^2$.
For polyhedral $K$, including the LP orthant, distance to the fixed-point
set decays geometrically. Neither this rate nor a small residual ensures
a decodable solution or a rate after division by $\tau$.

```sh
lake --wfail build
lake env lean -DwarningAsError=true OptimlibTest/HomogeneousEmbedding.lean
lake env lean -DwarningAsError=true OptimlibTest/HomogeneousSplitting.lean
lake env lean -DwarningAsError=true OptimlibTest/WeaklyInfeasible.lean
lake env lean -DwarningAsError=true Examples/ConicEmbedding.lean
```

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
