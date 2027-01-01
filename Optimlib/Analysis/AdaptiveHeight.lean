module

public import Optimlib.Analysis.HeightCount
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Finset Module
open scoped Classical BigOperators

variable {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [Fintype κ]
  {n m W k : ℕ} {η : ℝ}

def HasHeightBound (n m W k : ℕ) (event : Submodule ℝ (ι → ℝ) → Ω → Prop) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s < m → ∀ D : ℝ, 1 ≤ D →
    (𝔼 u, if ∃ E ∈ bounded ι s D, event E u then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ (k * m) * D ^ Fintype.card ι / (W : ℝ) ^ (m - s)

def LowHeightEvent (m W : ℕ) (η : ℝ) (event : Submodule ℝ (ι → ℝ) → Ω → Prop)
    (u : Ω) : Prop :=
  ∃ E, IsRational E ∧ 1 ≤ finrank ℝ E ∧ finrank ℝ E < m ∧
    (finrank ℝ E : ℝ) + Fintype.card ι * Real.logb W (height E) ≤ (1 - η) * m ∧ event E u

theorem exists_height_overhead :
    ∃ a : ℕ, ∀ {Ω ι : Type*} [Fintype Ω] [Fintype ι] {n m W k : ℕ},
      2 ≤ n → m ≤ Fintype.card ι → Fintype.card ι ≤ n ^ 2 →
      ∀ event : Submodule ℝ (ι → ℝ) → Ω → Prop,
      (∀ s : ℕ, 1 ≤ s → s < m → ∀ E : Submodule ℝ (ι → ℝ), finrank ℝ E = s →
        (𝔼 u, if event E u then (1 : ℝ) else 0) ≤
          (n : ℝ) ^ (k * m) / (W : ℝ) ^ (m - s)) →
      HasHeightBound n m W (a + k) event := by
  obtain ⟨C, hC, hcount⟩ := exists_height_count_bound
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨a + 2, ?_⟩
  intro Ω ι _ _ n m W k hn hmp hp event h s hs hsm D hD
  have hcard := hcount ι s hs (hsm.le.trans hmp) D hD
  rw [mul_right_comm] at hcard
  refine (expect_bounded_le_of_count event hn hp hsm.le (by positivity) hcard
    (fun E hE => h s hs hsm E hE.1)).trans ?_
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : C ≤ (n : ℝ) ^ (a * m) :=
    ha.le.trans ((pow_le_pow_left₀ (by norm_num) hn' a).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right a (by omega))))
  rw [Nat.add_assoc a, add_mul a, pow_add, mul_right_comm C]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity))
    (by positivity)

variable {event : Submodule ℝ (ι → ℝ) → Ω → Prop}
  {other : Submodule ℝ (κ → ℝ) → Ω → Prop}

private theorem expect_rank_le (h : HasHeightBound n m W k event)
    (hW : 1 < (W : ℝ)) (s : Fin m) :
    (𝔼 u, if ∃ E : Submodule ℝ (ι → ℝ), IsRational E ∧ 1 ≤ s.val ∧ finrank ℝ E = s.val ∧
      (s.val : ℝ) + Fintype.card ι * Real.logb W (height E) ≤ (1 - η) * m ∧ event E u
      then (1 : ℝ) else 0) ≤ (n : ℝ) ^ (k * m) / (W : ℝ) ^ (η * m) := by
  let p := Fintype.card ι
  let D := (W : ℝ) ^ (((1 - η) * m - s.val) / p)
  have hw : 0 < (W : ℝ) := by linarith
  by_cases hsp : 1 ≤ s.val ∧ s.val ≤ p ∧ 1 ≤ D
  · obtain ⟨hs, hsp, hD⟩ := hsp
    have hp : 0 < (p : ℝ) := by exact_mod_cast hs.trans hsp
    refine le_trans (expect_le_expect fun u _ => ?_) ((h _ hs s.isLt D hD).trans ?_)
    · split
      · rename_i hu
        obtain ⟨E, hE, _, he, hb, hu⟩ := hu
        have hd : height E ≤ D :=
          (Real.logb_le_iff_le_rpow hW (zero_lt_one.trans_le (one_le_height E))).mp
            ((le_div_iff₀ hp).mpr (by rw [mul_comm]; exact le_sub_iff_add_le'.mpr hb))
        exact le_of_eq (ite_eq_left ⟨E, ⟨he, hE, hd⟩, hu⟩).symm
      · split <;> simp
    · have hd : D ^ p = (W : ℝ) ^ (m - s.val) / (W : ℝ) ^ (η * m) := by
        rw [← Real.rpow_natCast (W : ℝ), Nat.cast_sub s.isLt.le, ← Real.rpow_sub hw,
          show (m : ℝ) - ↑s.val - η * m = (1 - η) * m - s.val by ring]
        unfold D
        rw [← Real.rpow_mul_natCast hw.le, div_mul_cancel₀ _ hp.ne']
      rw [show Fintype.card ι = p from rfl, hd]
      exact le_of_eq (by field_simp)
  · have hempty (E : Submodule ℝ (ι → ℝ)) (hs : 1 ≤ s.val) (he : finrank ℝ E = s.val)
        (hb : (s.val : ℝ) + Fintype.card ι * Real.logb W (height E) ≤ (1 - η) * m) : False := by
      have hp : s.val ≤ p := he ▸ E.finrank_le.trans_eq (finrank_pi ℝ)
      have hd : 0 ≤ (1 - η) * m - s.val := sub_nonneg.mpr <|
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
          (Real.logb_nonneg hW (one_le_height E)))).trans hb
      exact hsp ⟨hs, hp, Real.one_le_rpow hW.le (by positivity)⟩
    refine le_trans (b := 𝔼 _ : Ω, (0 : ℝ)) (expect_le_expect fun u _ => ?_) ?_
    · split
      · rename_i hu
        obtain ⟨E, _, hs, he, hb, _⟩ := hu
        exact (hempty E hs he hb).elim
      · exact le_rfl
    · simp; positivity

theorem HasHeightBound.expect_low_le (h : HasHeightBound n m W k event)
    (hn : 2 ≤ n) (hW : 2 ≤ W) (η : ℝ) :
    (𝔼 u, if LowHeightEvent m W η event u then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ ((k + 1) * m) / (W : ℝ) ^ (η * m) := by
  have hw : 1 < (W : ℝ) := by exact_mod_cast hW
  refine (expect_le_of_finite_cover _ _ ?_ (expect_rank_le (η := η) h hw)).trans ?_
  · rintro u ⟨E, hr, hs, hm, hc, he⟩
    exact ⟨⟨_, hm⟩, E, hr, hs, rfl, hc, he⟩
  · rw [Fintype.card_fin, ← mul_div_assoc, add_mul, one_mul, pow_add, mul_comm (m : ℝ)]
    have hm : (m : ℝ) ≤ (n : ℝ) ^ m := by
      exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn m)
    gcongr

theorem HasHeightBound.expect_either_le (h : HasHeightBound n m W k event)
    (h' : HasHeightBound n m W k other)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hW : 2 ≤ W) (η : ℝ) :
    (𝔼 u, if LowHeightEvent m W η event u ∨ LowHeightEvent m W η other u then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ ((k + 2) * m) / (W : ℝ) ^ (η * m) := by
  have hsum := add_le_add (h.expect_low_le hn hW η) (h'.expect_low_le hn hW η)
  rw [← expect_add_distrib] at hsum
  refine (expect_le_expect fun u _ => ?_).trans (hsum.trans ?_)
  · by_cases h₁ : LowHeightEvent m W η event u <;>
      by_cases h₂ : LowHeightEvent m W η other u <;> simp [h₁, h₂]
  · have hm' : 2 ≤ (n : ℝ) ^ m := by
      exact_mod_cast hn.trans (Nat.le_self_pow (Nat.ne_of_gt hm) n)
    rw [← two_mul, ← mul_div_assoc, show (k + 2) * m = m + (k + 1) * m by ring, pow_add]
    gcongr

theorem HasHeightBound.expect_either_le_of_width (h : HasHeightBound n m W k event)
    (h' : HasHeightBound n m W k other)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hW : 2 ≤ W) (hη : 0 < η)
    (hwidth : (n : ℝ) ^ (2 * ((k : ℝ) + 2) / η) ≤ W) :
    (𝔼 u, if LowHeightEvent m W η event u ∨ LowHeightEvent m W η other u then (1 : ℝ) else 0) ≤
      (W : ℝ) ^ (-(η * m / 2)) := by
  have hw : 0 < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  refine (h.expect_either_le h' hn hm hW η).trans ?_
  rw [div_le_iff₀ (by positivity), ← Real.rpow_add hw]
  have hh := Real.rpow_le_rpow (by positivity) hwidth (show 0 ≤ η * m / 2 by positivity)
  rw [← Real.rpow_mul (by positivity),
    show 2 * ((k : ℝ) + 2) / η * (η * m / 2) = ↑((k + 2) * m) by push_cast; field_simp,
    Real.rpow_natCast] at hh
  rwa [show -(η * m / 2) + η * (m : ℝ) = η * m / 2 by ring]

end Optimlib.RationalSubspace
