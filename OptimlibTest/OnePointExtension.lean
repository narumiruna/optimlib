/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.OnePointExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Adding the first point does not require a witness in the old index type. -/
theorem empty_family (a b : Empty → H) (z : H) :
    ∃ r : H, ∀ i, ‖r - b i‖ ≤ ‖z - a i‖ :=
  exists_lipschitz_extension_point a b (fun i => nomatch i) z

/-- The first two constraints force the extension to be 4. The third has slack. -/
theorem three_points :
    let a : Fin 3 → ℝ := ![0, 3, 6]
    let b : Fin 3 → ℝ := ![5, 2, 3]
    {r : ℝ | ∀ i, ‖r - b i‖ ≤ ‖1 - a i‖} = {4} := by
  intro a b
  have hab : ∀ i j, ‖b i - b j‖ ≤ ‖a i - a j‖ := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [a, b, Real.norm_eq_abs]
  obtain ⟨r, hr⟩ := exists_lipschitz_extension_point a b hab 1
  have eq (s : ℝ) (hs : ∀ i, ‖s - b i‖ ≤ ‖1 - a i‖) : s = 4 := by
    have h₀ := hs 0
    have h₁ := hs 1
    norm_num [a, b, Real.norm_eq_abs, abs_le] at h₀ h₁
    linarith
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨eq r hr ▸ hr, eq⟩

/-- The reflection `x ↦ v - x` on the punctured space determines its missing value,
without a finite-dimensional assumption. -/
theorem punctured_reflection (v : H) :
    {r : H | ∀ x : H, x ≠ 0 → ‖r - (v - x)‖ ≤ ‖x‖} = {v} := by
  let a : {x : H // x ≠ 0} → H := Subtype.val
  let b := fun i => v - a i
  have hab : ∀ i j, ‖b i - b j‖ ≤ ‖a i - a j‖ := by
    intro i j
    simp only [b, sub_sub_sub_cancel_left, norm_sub_rev (a j), le_refl]
  obtain ⟨r, hr⟩ := exists_lipschitz_extension_point a b hab 0
  have hr' (x : H) (hx : x ≠ 0) : ‖r - (v - x)‖ ≤ ‖x‖ := by
    simpa [a, b] using hr ⟨x, hx⟩
  have eq (s : H) (hs : ∀ x : H, x ≠ 0 → ‖s - (v - x)‖ ≤ ‖x‖) : s = v := by
    by_contra h
    have hh := hs (s - v) (sub_ne_zero.mpr h)
    rw [show s - (v - (s - v)) = (2 : ℝ) • (s - v) by rw [two_smul]; abel,
      norm_smul, Real.norm_ofNat] at hh
    linarith [norm_pos_iff.mpr (sub_ne_zero.mpr h)]
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨eq r hr' ▸ hr', eq⟩

/-- Doubling the separation of the endpoints makes the two midpoint balls disjoint. -/
theorem expanding_pair :
    let a : Bool → ℝ := fun i => if i then 1 else -1
    let b := fun i => 2 * a i
    (¬ ∀ i j, ‖b i - b j‖ ≤ ‖a i - a j‖) ∧
      ¬ ∃ r : ℝ, ∀ i, ‖r - b i‖ ≤ ‖0 - a i‖ := by
  intro a b
  constructor
  · intro h
    have ht := h true false
    norm_num [a, b, Real.norm_eq_abs] at ht
  · rintro ⟨r, hr⟩
    have ht := hr true
    have hf := hr false
    norm_num [a, b, Real.norm_eq_abs, abs_le] at ht hf
    linarith

end Optimlib.Examples.OnePointExtension

#print axioms Optimlib.exists_lipschitz_extension_point
#print axioms Optimlib.Examples.OnePointExtension.empty_family
#print axioms Optimlib.Examples.OnePointExtension.three_points
#print axioms Optimlib.Examples.OnePointExtension.punctured_reflection
#print axioms Optimlib.Examples.OnePointExtension.expanding_pair
