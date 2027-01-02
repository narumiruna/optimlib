module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

set_option autoImplicit false

namespace Optimlib

open scoped RealInnerProductSpace

theorem exists_integral_shift {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : Submodule ℤ V) (y z : V) (hy : ∀ v ∈ L, ∃ i : ℤ, ⟪y, v⟫ = i)
    (hz : ∀ v ∈ L, ⟪y, v⟫ = 0 → ∃ i : ℤ, ⟪z, v⟫ = i) :
    ∃ t : ℝ, |t| ≤ 1 / 2 ∧ ∀ v ∈ L, ∃ i : ℤ, ⟪z + t • y, v⟫ = i := by
  let H := (L.toAddSubgroup.map (innerₗ V y).toAddMonoidHom).comap (Int.castAddHom ℝ)
  obtain ⟨k, hk⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp inferInstance
  have hmul (v : V) (hv : v ∈ L) : ∃ m : ℤ, ⟪y, v⟫ = m * (k : ℝ) := by
    obtain ⟨i, hi⟩ := hy v hv
    have hi' : i ∈ H := ⟨v, hv, hi⟩
    rw [← hk, AddSubgroup.mem_zmultiples_iff] at hi'
    obtain ⟨m, rfl⟩ := hi'
    exact ⟨m, by rw [hi, Int.zsmul_eq_mul, Int.cast_mul]⟩
  by_cases hk₀ : k = 0
  · refine ⟨0, by simp, fun v hv => ?_⟩
    obtain ⟨m, hm⟩ := hmul v hv
    simpa using hz v hv (by simp [hm, hk₀])
  have hkH : k ∈ H := hk ▸ AddSubgroup.mem_zmultiples k
  obtain ⟨u, hu, hku⟩ := hkH
  change ⟪y, u⟫ = (k : ℝ) at hku
  let t := ((round ⟪z, u⟫ : ℝ) - ⟪z, u⟫) / k
  have htu : ⟪z + t • y, u⟫ = round ⟪z, u⟫ := by
    rw [inner_add_left, real_inner_smul_left, hku, div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hk₀),
      add_sub_cancel]
  refine ⟨t, ?_, fun v hv => ?_⟩
  · have hk₁ : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk₀
    rw [abs_div, abs_sub_comm]
    exact (div_le_self (abs_nonneg _) hk₁).trans (abs_sub_round _)
  obtain ⟨m, hm⟩ := hmul v hv
  have hw : ⟪y, v - m • u⟫ = 0 := by
    rw [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, hku, hm, sub_self]
  obtain ⟨j, hj⟩ := hz _ (L.sub_mem hv (L.smul_mem m hu)) hw
  refine ⟨j + m * round ⟪z, u⟫, ?_⟩
  rw [Int.cast_add, Int.cast_mul, ← htu, ← inner_smul_right, Int.cast_smul_eq_zsmul,
    ← sub_eq_iff_eq_add, ← inner_sub_right, inner_add_left, real_inner_smul_left, hw, mul_zero,
    add_zero, hj]

end Optimlib
