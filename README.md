# optimlib

A Lean 4 library for optimization theory built on Mathlib. It proves when
projection onto a closed convex cone characterizes a complementary pair.

## Build

Install [Elan](https://github.com/leanprover/elan#installation) and run these
commands from the repository root. The first command gets precompiled Mathlib
dependencies for `Optimlib`. Keep `lean-toolchain` and `lake-manifest.json` to
use the project's Lean version and dependency revisions.

```sh
lake exe cache get Optimlib
lake build
```

## Example

In the second-order cone (SOC), the boundary points `x = (1, 1)` and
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

## Paper index

The 2019 example defines the paper's notation outside the library. For the
same equivalence with the projection on the left, use the public SOC theorem above.

| Source | Lean result |
| --- | --- |
| [Chen, Ye, Zhang and Zhou (2019), pp. 2987–2988, equation (2)](https://math.ntnu.edu.tw/~jschen/Papers/CYZZ2019-SIOPT-2019.pdf#page=3) | [`Optimlib.ChenYeZhangZhou2019.mem_complementaritySet_iff`](Examples/ChenYeZhangZhou2019.lean) expresses membership in $\Omega$ as a projection identity. The total dimension is $m=n+1$, with `Fin n` indexing the vector coordinates. |
| [Nguyen, Alcantara, Hao and Chen (2025), §2.1, Proposition 2.1(c)](https://math.ntnu.edu.tw/~jschen/Papers/SPPA-SOCCP-JOGO-2025.pdf#page=4) | [`Optimlib.mem_secondOrderCone_iff_inner_nonneg`](Optimlib/Cone/SecondOrder/SelfDuality.lean) proves pointwise self-duality. `Optimlib.innerDual_secondOrderCone` gives the cone equality for complete spaces. |

These results do not cover the 2019 paper's directional derivatives or tangent
sets, or the 2025 paper's spectral decomposition or explicit projection formula.

## Verification

`lake build` builds the public entry point `Optimlib.lean`. Use `public import`
there to export modules from `Optimlib/`. Run the other checks separately:

```sh
lake test
lake env lean Examples/ChenYeZhangZhou2019.lean
lake build Wanted
```

- `OptimlibTest/Cone.lean` checks a non-self-dual cone, SOC boundary cases,
  the product norm and the zero-dimensional vector part.
- The tests and paper example use only `import Optimlib` and print the axiom
  dependencies of the theorems they check.
- `Wanted/` checks the statements of research goals, not their proofs.
  Neither the library nor the example imports these declarations.
