module

public import Optimlib.Analysis.RowTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.AuxiliaryRows

open Finset
open scoped Classical BigOperators

variable {M L J : ℕ} {Ω Θ : Type}

def threshold {J : ℕ} (u : Fin (J + 1)) : ℝ := 2 + (u.val : ℝ) / J

def mesh (M L J : ℕ) (η : ℝ) (ρ : ℕ → ℝ) (F : ℕ → Θ → Fin M → Ω → ℝ) :
    RowTest (Fin M × Ω × Fin (J + 1)) Θ where
  upper i h θ z := i = 0 ∨ |F i θ z.1 z.2.1| ≤ (threshold z.2.2 + ↑(L - i : ℕ) * η) * ρ h
  lower i h θ z := (threshold z.2.2 - ↑(L - i : ℕ) * η) * ρ h ≤ |F i θ z.1 z.2.1|

theorem threshold_bounds (hJ : 0 < J) (u : Fin (J + 1)) :
    2 ≤ threshold u ∧ threshold u ≤ 3 := by
  have hu : (u.val : ℝ) / J ≤ 1 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hJ), one_mul]
    exact Nat.cast_le.mpr (Nat.le_of_lt_succ u.isLt)
  unfold threshold
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩

private theorem threshold_gap {u v : Fin (J + 1)} (huv : u < v) :
    threshold u + 1 / (J : ℝ) ≤ threshold v := by
  unfold threshold
  rw [add_assoc, ← add_div, ← Nat.cast_add_one]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr huv) (Nat.cast_nonneg _))

private theorem mesh_overlap (A B : Fin (J + 1) → Prop)
    (h : ∀ u v, u < v → A u → B v → False) :
    (𝔼 u, ((if A u then (1 : ℝ) else 0) + (if B u then 1 else 0))) ≤ 1 + 1 / ((J : ℝ) + 1) := by
  have hcard : #{u | A u ∧ B u} ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    exact le_antisymm (le_of_not_gt fun hvu => h v u hvu hv'.1 hu'.2)
      (le_of_not_gt fun huv => h u v huv hu'.1 hv'.2)
  calc
    _ ≤ 𝔼 u, ((1 : ℝ) + if A u ∧ B u then 1 else 0) := by
      refine expect_le_expect fun u _ => ?_
      by_cases ha : A u <;> by_cases hb : B u <;> simp [ha, hb]
    _ ≤ _ := by
      rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card, sum_boole,
        Fintype.card_fin, Nat.cast_add_one]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity))

variable [NeZero M] [Fintype Ω] [Nonempty Ω] {η : ℝ} {ρ p : ℕ → ℝ}
  {F : ℕ → Θ → Fin M → Ω → ℝ}

theorem mesh_valid (hJ : 0 < J) (hη : 0 ≤ η) (hsep : 2 * L * η < 1 / (J : ℝ))
    (hp : ∀ h ∈ Icc 1 L, 1 / ((J : ℝ) + 1) ≤ p h)
    (hρ : ∀ h ∈ Icc 1 L, 0 < ρ h) (hm : AntitoneOn ρ (Set.Icc 1 L))
    (hF : ∀ i ∈ Icc 2 L, ∀ θ j x, |F i θ j x - F (i - 1) θ j x| ≤ η * ρ (i - 1)) :
    (mesh M L J η ρ F).Valid L p := by
  have shift (i : ℕ) (hi : i ∈ Icc 1 L) :
      (↑(L - (i - 1) : ℕ) : ℝ) = ↑(L - i : ℕ) + 1 := by
    rw [← Nat.cast_add_one, Nat.cast_inj]
    rw [mem_Icc] at hi
    omega
  have change (i : ℕ) (hi : i ∈ Icc 1 L) (h : ℕ) (hh : h ∈ Icc 1 (i - 1))
      (θ : Θ) (j : Fin M) (x : Ω) : abs (|F i θ j x| - |F (i - 1) θ j x|) ≤ η * ρ h := by
    rw [mem_Icc] at hi hh
    have hle : ρ (i - 1) ≤ ρ h := hm ⟨hh.1, by omega⟩ ⟨by omega, by omega⟩ hh.2
    exact (abs_abs_sub_abs_le_abs_sub ..).trans
      ((hF i (mem_Icc.mpr ⟨by omega, hi.2⟩) θ j x).trans (mul_le_mul_of_nonneg_left hle hη))
  constructor
  · intro i hi h hh θ
    obtain ⟨hi₁, hiL⟩ := mem_Icc.mp hi
    have hhL := mem_Icc.mpr ⟨(mem_Icc.mp hh).1, (mem_Icc.mp hh).2.trans hiL⟩
    rw [RowTest.failure, sub_add_eq_add_sub, le_sub_iff_add_le, ← expect_add_distrib]
    refine le_trans ?_ (add_le_add le_rfl (hp h hhL))
    simp only [← univ_product_univ, expect_product]
    refine expect_le univ_nonempty fun j _ => expect_le univ_nonempty fun x _ => ?_
    apply mesh_overlap
    intro u v huv hu hv
    simp only [mesh] at hu hv
    have hle := le_of_mul_le_mul_right (hv.trans (hu.resolve_left (by omega))) (hρ h hhL)
    have hs := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le L i)) hη
    linarith only [threshold_gap huv, hs, hle, hsep]
  · rintro i hi h hh θ ⟨j, x, u⟩ hu
    by_cases hi₀ : i - 1 = 0
    · exact Or.inl hi₀
    have hiL := (mem_Icc.mp hi).2
    rw [mem_Icc] at hh
    have hk : min h (i - 1) ∈ Icc 1 (i - 1) := mem_Icc.mpr ⟨by omega, min_le_right ..⟩
    have hle : ρ h ≤ ρ (min h (i - 1)) := hm ⟨by omega, by omega⟩ ⟨hh.1, by omega⟩ (min_le_left ..)
    have ht : 0 ≤ threshold u := (by norm_num : (0 : ℝ) ≤ 2).trans (threshold_bounds hJ u).1
    simp only [mesh] at hu ⊢
    right
    rw [shift i hi]
    have hu' := (hu.resolve_left (by omega)).trans
      (mul_le_mul_of_nonneg_left hle (add_nonneg ht (by positivity)))
    linarith only [hu', (abs_sub_le_iff.mp (change i hi _ hk θ j x)).2]
  · intro i hi h hh θ
    unfold RowTest.failure
    refine sub_le_sub_left (expect_le_expect ?_) _
    rintro ⟨j, x, u⟩ _
    split
    · rename_i hl
      refine (ite_eq_left ?_).ge
      simp only [mesh] at hl ⊢
      rw [shift i hi]
      linarith only [hl, (abs_sub_le_iff.mp (change i hi h hh θ j x)).1]
    · split <;> simp

end Optimlib.AuxiliaryRows
