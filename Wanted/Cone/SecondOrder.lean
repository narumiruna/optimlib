/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-
The general projection criterion and SOC self-duality are independent prerequisites for
Chen–Ye–Zhang–Zhou (2019), equation (2). Keep the dependent declarations together:
❰…❱ refers to a private wanted declaration, not an implemented definition.
-/

open scoped RealInnerProductSpace

namespace Optimlib

section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The nearest point in a closed convex cone is unique. For existence, use
`exists_norm_eq_iInf_of_complete_convex` with `K.isClosed.isComplete`. -/
proof_wanted existsUnique_coneProjection [CompleteSpace H] (K : ProperCone ℝ H) (z : H) :
    ∃! p : H, p ∈ K ∧ ‖z - p‖ = ⨅ w : K, ‖z - (w : H)‖

variable [CompleteSpace H]

/-- The metric projection onto `K`, chosen from `existsUnique_coneProjection`. -/
def_wanted coneProjection (K : ProperCone ℝ H) (z : H) : H :=
  Classical.choose (ExistsUnique.exists (❰existsUnique_coneProjection❱ K z))

variable (K : ProperCone ℝ H)

/-- Projection is specified by distance minimization, independently of duality. -/
proof_wanted coneProjection_eq_iff (z p : H) :
    ❰coneProjection❱ K z = p ↔ p ∈ K ∧ ‖z - p‖ = ⨅ w : K, ‖z - (w : H)‖

/-- The variational characterization of the nearest point in `K`. -/
proof_wanted coneProjection_eq_iff_inner_le_zero (z p : H) :
    ❰coneProjection❱ K z = p ↔ p ∈ K ∧ ∀ w ∈ K, ⟪z - p, w - p⟫ ≤ 0

/-- Projection characterizes complementarity with the positive dual cone.
The second point belongs to the dual, not necessarily to `K`. -/
proof_wanted coneProjection_sub_eq_iff (x y : H) :
    ❰coneProjection❱ K (x - y) = x ↔
      x ∈ K ∧ y ∈ ProperCone.innerDual (K : Set H) ∧ ⟪x, y⟫ = 0

end Projection

section SecondOrderCone

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closedness of the norm epigraph in scalar-first coordinates. -/
proof_wanted isClosed_secondOrderCone :
    IsClosed {x : WithLp 2 (ℝ × E) | ‖x.snd‖ ≤ x.fst}

/-- Convexity of the norm epigraph in scalar-first coordinates. -/
proof_wanted convex_secondOrderCone :
    Convex ℝ {x : WithLp 2 (ℝ × E) | ‖x.snd‖ ≤ x.fst}

/-- The second-order (Lorentz) cone, bundled as a closed cone containing zero.
The ambient product uses the ℓ² norm, not the maximum norm. -/
def_wanted secondOrderCone : ProperCone ℝ (WithLp 2 (ℝ × E))

variable {E}

/-- The scalar coordinate bounds the norm of the vector coordinate. -/
proof_wanted mem_secondOrderCone (x : WithLp 2 (ℝ × E)) :
    x ∈ ❰secondOrderCone❱ E ↔ ‖x.snd‖ ≤ x.fst

end SecondOrderCone

section SelfDuality

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E] in
/-- The second-order cone is self-dual for the product inner product. -/
proof_wanted innerDual_secondOrderCone :
    ProperCone.innerDual (❰secondOrderCone❱ E : Set (WithLp 2 (ℝ × E))) = ❰secondOrderCone❱ E

/-- The pointwise form of self-duality, as in Nguyen, Alcantara, Hao and Chen (2025),
Proposition 2.1(c): https://math.ntnu.edu.tw/~jschen/Papers/SPPA-SOCCP-JOGO-2025.pdf#page=4 -/
proof_wanted mem_secondOrderCone_iff_inner_nonneg (x : WithLp 2 (ℝ × E)) :
    x ∈ ❰secondOrderCone❱ E ↔ ∀ y ∈ ❰secondOrderCone❱ E, 0 ≤ ⟪x, y⟫

end SelfDuality

section Complementarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Specialize `coneProjection_sub_eq_iff` using `innerDual_secondOrderCone`.
Neither membership nor orthogonality is assumed. -/
proof_wanted secondOrderCone_projection_sub_eq_iff (x y : WithLp 2 (ℝ × E)) :
    let K := ❰secondOrderCone❱ E
    ❰coneProjection❱ K (x - y) = x ↔ x ∈ K ∧ y ∈ K ∧ ⟪x, y⟫ = 0

end Complementarity

namespace ChenYeZhangZhou2019

-- The paper's ambient dimension is m = n + 1, including the scalar coordinate.
variable (n : ℕ)

local notation "V" => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))

/-- The SOC complementarity set Ω from p. 2987. -/
def_wanted complementaritySet : Set (V × V) :=
  let K := ❰secondOrderCone❱ (EuclideanSpace ℝ (Fin n))
  {p | p.1 ∈ K ∧ p.2 ∈ K ∧ ⟪p.1, p.2⟫ = 0}

/-- Chen, Ye, Zhang and Zhou (2019), *Exact formula for the second-order tangent set
of the second-order cone complementarity set*, p. 2988, equation (2).
https://math.ntnu.edu.tw/~jschen/Papers/CYZZ2019-SIOPT-2019.pdf#page=3 -/
proof_wanted mem_complementaritySet_iff (x y : V) :
    (x, y) ∈ ❰complementaritySet❱ n ↔
      ❰coneProjection❱ (❰secondOrderCone❱ (EuclideanSpace ℝ (Fin n))) (x - y) = x

end ChenYeZhangZhou2019

namespace Examples

/-- The whole line is not self-dual. Membership of both points in the primal cone
and orthogonality alone do not imply the projection identity. -/
proof_wanted projection_top_counterexample :
    let K : ProperCone ℝ ℝ := ⊤
    (0 : ℝ) ∈ K ∧ (1 : ℝ) ∈ K ∧ ⟪(0 : ℝ), (1 : ℝ)⟫ = 0 ∧
      (1 : ℝ) ∉ ProperCone.innerDual (K : Set ℝ) ∧ ❰coneProjection❱ K (0 - 1) = -1

/-- With no vector coordinates the SOC is the nonnegative ray. -/
proof_wanted mem_secondOrderCone_fin_zero (x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 0))) :
    x ∈ ❰secondOrderCone❱ (EuclideanSpace ℝ (Fin 0)) ↔ 0 ≤ x.fst

local notation "V" => WithLp 2 (ℝ × ℝ)

/-- The vertex belongs to the cone but a nonzero point on the vector axis does not. -/
proof_wanted secondOrderCone_vertex_and_exterior :
    (0 : V) ∈ ❰secondOrderCone❱ ℝ ∧ (WithLp.toLp 2 (0, 1) : V) ∉ ❰secondOrderCone❱ ℝ

/-- Two complementary boundary points. The squared norm distinguishes ℓ² from ℓ∞. -/
proof_wanted secondOrderCone_boundary_pair :
    let K := ❰secondOrderCone❱ ℝ
    let x : V := WithLp.toLp 2 (1, 1)
    let y : V := WithLp.toLp 2 (1, -1)
    ‖x‖ ^ 2 = 2 ∧ x ∈ K ∧ y ∈ K ∧ ⟪x, y⟫ = 0 ∧ ❰coneProjection❱ K (x - y) = x

/-- A nonzero point paired with itself is feasible but not complementary. -/
proof_wanted secondOrderCone_nonorthogonal_pair :
    let K := ❰secondOrderCone❱ ℝ
    let x : V := WithLp.toLp 2 (1, 0)
    x ∈ K ∧ ⟪x, x⟫ ≠ 0 ∧ ❰coneProjection❱ K (x - x) ≠ x

end Examples

end Optimlib
