/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Optimlib.Cone.Projection
public import Optimlib.Cone.SecondOrder.SelfDuality

@[expose] public section

open scoped RealInnerProductSpace

namespace Optimlib

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => WithLp 2 (ℝ × E)

/-- Reflection about the scalar axis, written `x̂` in the SOC tangent formulas. -/
def socReflect (x : V) : V := WithLp.toLp 2 (x.fst, -x.snd)

theorem socReflect_inner (x d : V) :
    ⟪socReflect x, d⟫ = x.fst * d.fst - ⟪x.snd, d.snd⟫ := by
  simp [socReflect, WithLp.prod_inner_apply, sub_eq_add_neg, mul_comm]

/-- The set of complementary pairs in one second-order cone. -/
def socComplementaritySet (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set (WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E)) :=
  {p | p.1 ∈ secondOrderCone E ∧ p.2 ∈ secondOrderCone E ∧ ⟪p.1, p.2⟫ = 0}

theorem mem_socComplementaritySet_swap (x y : V) :
    (y, x) ∈ socComplementaritySet E ↔ (x, y) ∈ socComplementaritySet E := by
  simp only [socComplementaritySet, Set.mem_ofPred_eq, real_inner_comm y x, and_left_comm]

local notation "Ω" => socComplementaritySet E
open NormedSpace

omit [InnerProductSpace ℝ E] in
/-- Negation commutes with reflection about the scalar axis. -/
theorem socReflect_neg (x : V) : socReflect (-x) = -socReflect x := rfl

/-- Every nonzero point in the cone has positive scalar coordinate. -/
theorem soc_pos_of_ne_zero {x : V} (hx : x ∈ secondOrderCone E) (hne : x ≠ 0) : 0 < x.fst := by
  have h := (mem_secondOrderCone x).mp hx
  by_contra! h'
  exact hne (WithLp.ofLp_injective 2 (Prod.ext
    (le_antisymm h' ((norm_nonneg _).trans h)) (norm_le_zero_iff.mp (h.trans h'))))

/-- Two complementary points with positive scalar coordinates lie on opposite boundary rays. -/
theorem socComplementarity_boundary {x y : V} (hxy : (x, y) ∈ Ω)
    (hx : 0 < x.fst) (hy : 0 < y.fst) :
    x.fst = ‖x.snd‖ ∧ y.fst = ‖y.snd‖ ∧ y = (y.fst / x.fst) • socReflect x := by
  have h₁ := (mem_secondOrderCone x).mp hxy.1
  have h₂ := (mem_secondOrderCone y).mp hxy.2.1
  have h : x.fst * y.fst + ⟪x.snd, y.snd⟫ = 0 := by
    simpa [WithLp.prod_inner_apply, mul_comm] using (show ⟪x, y⟫ = 0 from hxy.2.2)
  have hle : x.fst * y.fst ≤ ‖x.snd‖ * ‖y.snd‖ := by
    rw [eq_neg_of_add_eq_zero_left h]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have e₁ := le_antisymm (le_of_mul_le_mul_right
    (hle.trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))) hy) h₁
  have e₂ := le_antisymm (le_of_mul_le_mul_left
    (hle.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))) hx) h₂
  refine ⟨e₁, e₂, WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
  · exact (div_mul_cancel₀ y.fst hx.ne').symm
  · change y.snd = (y.fst / x.fst) • -x.snd
    rw [smul_neg, eq_neg_iff_add_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hy hx),
      real_inner_smul_right, real_inner_comm, eq_neg_of_add_eq_zero_right h, ← e₁, ← e₂]
    field_simp
    ring

theorem socComplementarity_normal {x y : V} (hxy : (x, y) ∈ Ω)
    (hx : 0 < x.fst) (hy : 0 < y.fst) : normalize y.snd = -normalize x.snd := by
  have e : y.snd = (y.fst / x.fst) • -x.snd :=
    congrArg WithLp.snd (socComplementarity_boundary hxy hx hy).2.2
  rw [e, normalize_smul_of_pos (div_pos hy hx), normalize_neg]

/-- Opposite boundary rays give the radial coordinate and direction of the difference. -/
theorem socComplementarity_sub_frame {x y : V} (hxy : (x, y) ∈ Ω)
    (hx : 0 < x.fst) (hy : 0 < y.fst) :
    ‖(x - y).snd‖ = x.fst + y.fst ∧ normalize (x - y).snd = normalize x.snd := by
  obtain ⟨hxb, hyb, _⟩ := socComplementarity_boundary hxy hx hy
  have hop := socComplementarity_normal hxy hx hy
  have hR := add_pos hx hy
  have hnx : ‖normalize x.snd‖ = 1 := norm_normalize (norm_ne_zero_iff.mp (hxb ▸ hx.ne'))
  have hz : (x - y).snd = (x.fst + y.fst) • normalize x.snd := by
    rw [WithLp.sub_snd, add_smul, ← sub_neg_eq_add, ← smul_neg, ← hop, hxb, hyb,
      norm_smul_normalize, norm_smul_normalize]
  rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hnx, mul_one,
    normalize_smul_of_pos hR, normalize_normalize]
  exact ⟨rfl, rfl⟩

variable [CompleteSpace E]

/-- Two points are complementary in the second-order cone exactly when the projection
of their difference is the first point. -/
theorem secondOrderCone_projection_sub_eq_iff (x y : WithLp 2 (ℝ × E)) :
    coneProjection (secondOrderCone E) (x - y) = x ↔
      x ∈ secondOrderCone E ∧ y ∈ secondOrderCone E ∧ ⟪x, y⟫ = 0 := by
  rw [coneProjection_sub_eq_iff, innerDual_secondOrderCone]

/-- Projection criterion for membership in the SOC complementarity set. -/
theorem mem_socComplementaritySet_iff (x y : V) :
    (x, y) ∈ socComplementaritySet E ↔ coneProjection (secondOrderCone E) (x - y) = x :=
  (secondOrderCone_projection_sub_eq_iff x y).symm

end

end Optimlib
