/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.Biconjugate

import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # Closed convex conjugates and inverse subdifferentials

The epigraph is an intersection of closed half-spaces, even for an improper input.
In finite dimensions an affine minorant gives a finite conjugate value, and
Fenchel–Moreau reverses the subgradient relation.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal}

/-- Real heights strictly above the graph suffice, including when `f` takes infinite values. -/
theorem realEpigraph_fenchelConjugate (f : H → EReal) :
    realEpigraph (fenchelConjugate f) =
      ⋂ y : H, ⋂ r : ℝ, ⋂ (_ : f y < (r : EReal)), {p : H × ℝ | ⟪p.1, y⟫ - p.2 ≤ r} := by
  ext p
  simp only [mem_realEpigraph, fenchelConjugate_le_coe_iff, Set.mem_iInter,
    Set.mem_ofPred_eq, ← EReal.coe_le_coe_iff, EReal.le_of_forall_lt_iff_le]

/-- The conjugate has a convex epigraph without any assumptions on the input. -/
theorem convex_realEpigraph_fenchelConjugate (f : H → EReal) :
    Convex ℝ (realEpigraph (fenchelConjugate f)) := by
  rw [realEpigraph_fenchelConjugate]
  refine convex_iInter fun y => convex_iInter₂ fun r _ => convex_halfSpace_le ?_ r
  constructor
  · intro p q
    simp only [Prod.fst_add, Prod.snd_add, inner_add_left, add_sub_add_comm]
  · intro c p
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul, mul_sub]

/-- Every conjugate is lower semicontinuous. -/
theorem lowerSemicontinuous_fenchelConjugate (f : H → EReal) :
    LowerSemicontinuous (fenchelConjugate f) := by
  rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_fenchelConjugate]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le ((continuous_fst.inner continuous_const).sub continuous_snd) continuous_const

variable [FiniteDimensional ℝ H]

/-- An affine minorant witnesses properness of the conjugate. -/
theorem IsProperFunction.fenchelConjugate (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) :
    IsProperFunction (fenchelConjugate f) := by
  obtain ⟨r, _, hr⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr (hf.ne_bot 0))
  obtain ⟨u, b, _, hu⟩ := exists_affine_minorant_of_lt hf hc hl hr
  exact ⟨hf.fenchelConjugate_ne_bot, u,
    ne_top_of_le_ne_top (EReal.coe_ne_top b) (fenchelConjugate_le_coe_iff.mpr hu)⟩

/-- For a closed proper convex function, conjugation inverts the subgradient graph. -/
theorem mem_convexSubdiff_iff_mem_convexSubdiff_conjugate (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) (x u : H) :
    u ∈ convexSubdiff f x ↔ x ∈ convexSubdiff (fenchelConjugate f) u := by
  rw [← fenchelYoung_eq_iff hf, ← fenchelYoung_eq_iff (hf.fenchelConjugate hc hl),
    fenchelMoreau hf hc hl, real_inner_comm, add_comm]

end Optimlib
