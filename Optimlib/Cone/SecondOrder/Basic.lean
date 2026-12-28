/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp

public section

namespace Optimlib

variable (E : Type*) [NormedAddCommGroup E]

/-- The norm epigraph is closed in scalar-first coordinates. -/
theorem isClosed_secondOrderCone :
    IsClosed {x : WithLp 2 (ℝ × E) | ‖x.snd‖ ≤ x.fst} :=
  isClosed_le (WithLp.continuous_snd 2 ℝ E).norm (WithLp.continuous_fst 2 ℝ E)

variable [NormedSpace ℝ E]

/-- The second-order (Lorentz) cone, with the ℓ² norm on the ambient product. -/
def secondOrderCone : ProperCone ℝ (WithLp 2 (ℝ × E)) where
  carrier := {x | ‖x.snd‖ ≤ x.fst}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (norm_add_le x.snd y.snd).trans (add_le_add hx hy)
  smul_mem' c x hx := by
    change ‖(c : ℝ) • x.snd‖ ≤ (c : ℝ) * x.fst
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg c.val_nonneg]
    exact mul_le_mul_of_nonneg_left hx c.val_nonneg
  isClosed' := isClosed_secondOrderCone E

/-- The norm epigraph is convex. -/
theorem convex_secondOrderCone :
    Convex ℝ {x : WithLp 2 (ℝ × E) | ‖x.snd‖ ≤ x.fst} :=
  (secondOrderCone E).convex

variable {E}

/-- The scalar coordinate bounds the norm of the vector coordinate. -/
@[simp] theorem mem_secondOrderCone (x : WithLp 2 (ℝ × E)) :
    x ∈ secondOrderCone E ↔ ‖x.snd‖ ≤ x.fst := Iff.rfl

end Optimlib
