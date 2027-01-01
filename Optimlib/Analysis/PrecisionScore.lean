module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max

@[expose] public section

set_option autoImplicit false

open Finset Real

namespace Optimlib.PrecisionScore

noncomputable def score (F : ℕ → ℝ) (K p γ : ℝ) (s : ℕ) : ℝ :=
  F s ^ p * K ^ (γ * F s / K) / s

structure IsSelected (F : ℕ → ℝ) (T : ℕ) (K p γ C₂ : ℝ) (A : ℕ) : Prop where
  mem : A ∈ Ioc 0 T
  minimal : ∀ s ∈ Ioc 0 T, score F K p γ A ≤ score F K p γ s
  cost_pos : 0 < F A
  cost_le_terminal : F A ≤ F T
  cost_upper : F A ≤ K
  time_comparison : (T : ℝ) * (F A / K) ^ p * K ^ (-γ) ≤ A
  time_scale : C₂ * F A ^ p ≤ (T : ℝ) * (F A / K) ^ p * K ^ (-γ)
  time_lower : C₂ * F A ^ p ≤ A
  one_le_power : ∀ s ∈ Ioc 0 A, 1 ≤ (F A / F s) ^ p
  one_le_exp : ∀ s ∈ Ioc 0 A, 1 ≤ K ^ (γ * (F A - F s) / K)
  comparison : ∀ s ∈ Ioc 0 A,
    (F A / F s) ^ p * K ^ (γ * (F A - F s) / K) ≤ (A : ℝ) / s
  profile : ∀ s ∈ Ioc 0 A, F A * ((s : ℝ) / A) ^ (1 / p) ≤ F s
  log_profile : 0 < γ → ∀ s ∈ Ioc 0 A, F A - F s ≤ K / γ * logb K ((A : ℝ) / s)

variable {F : ℕ → ℝ} {T A s : ℕ} {K p γ C₂ : ℝ}

theorem score_zero (F : ℕ → ℝ) (K p : ℝ) (s : ℕ) : score F K p 0 s = F s ^ p / s := by
  simp [score]

theorem comparison_of_score_le (hK : 0 < K) (hA : 0 < A) (hs : 0 < s)
    (hβ : 0 < F A) (hF : 0 < F s) (h : score F K p γ A ≤ score F K p γ s) :
    (F A / F s) ^ p * K ^ (γ * (F A - F s) / K) ≤ (A : ℝ) / s := by
  unfold score at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  rw [div_rpow hβ.le hF.le, mul_sub, sub_div, rpow_sub hK, ← mul_div_mul_comm,
    div_le_div_iff₀ (by positivity) (by positivity), mul_comm (A : ℝ)]
  exact h

private theorem time_bounds (hK : 1 < K) (hp : 0 < p) (hγ : 0 ≤ γ) (hC : 0 < C₂)
    (hsize : C₂ * K ^ (p + γ) ≤ T) (hA : 0 < A) (hβ : 0 < F A) (hT : 0 < F T)
    (hFT : F T ≤ K) (hmin : score F K p γ A ≤ score F K p γ T) :
    C₂ * F A ^ p ≤ (T : ℝ) * (F A / K) ^ p * K ^ (-γ) ∧
      (T : ℝ) * (F A / K) ^ p * K ^ (-γ) ≤ A := by
  have hK₀ := zero_lt_one.trans hK
  have hT₀ : 0 < (T : ℝ) := lt_of_lt_of_le (by positivity) hsize
  have hexp : γ * F T / K ≤ γ := (div_le_iff₀ hK₀).mpr (mul_le_mul_of_nonneg_left hFT hγ)
  have hbound : F A ^ p / A ≤ K ^ (p + γ) / T := calc
    _ ≤ score F K p γ A := div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (one_le_rpow hK.le (by positivity))) (by positivity)
    _ ≤ score F K p γ T := hmin
    _ ≤ _ := by
      rw [rpow_add hK₀]
      exact div_le_div_of_nonneg_right (mul_le_mul (rpow_le_rpow hT.le hFT hp.le)
        (rpow_le_rpow_of_exponent_le hK.le hexp) (by positivity) (by positivity)) hT₀.le
  have heq : (T : ℝ) * (F A / K) ^ p * K ^ (-γ) = F A ^ p * T / K ^ (p + γ) := by
    rw [div_rpow hβ.le hK₀.le, rpow_neg hK₀.le, rpow_add hK₀, ← div_eq_mul_inv,
      ← mul_div_assoc, div_div, mul_comm (T : ℝ)]
  rw [heq, le_div_iff₀ (by positivity), mul_right_comm C₂, div_le_iff₀' (by positivity)]
  exact ⟨(mul_le_mul_of_nonneg_right hsize (by positivity)).trans_eq (mul_comm _ _),
    (div_le_div_iff₀ (by positivity) hT₀).mp hbound⟩

theorem selected_of_minimal (hK : 1 < K) (hp : 0 < p) (hγ : 0 ≤ γ) (hC : 0 < C₂)
    (hsize : C₂ * K ^ (p + γ) ≤ T) (hmono : MonotoneOn F (Set.Ioc 0 T))
    (hF : ∀ i ∈ Ioc 0 T, 0 < F i) (hFT : F T ≤ K) (hA : A ∈ Ioc 0 T)
    (hmin : ∀ s ∈ Ioc 0 T, score F K p γ A ≤ score F K p γ s) :
    IsSelected F T K p γ C₂ A := by
  have hK₀ := zero_lt_one.trans hK
  have hAT := mem_Ioc.mp hA
  have hA₀ : 0 < (A : ℝ) := Nat.cast_pos.mpr hAT.1
  have hT : T ∈ Ioc 0 T := mem_Ioc.mpr ⟨hAT.1.trans_le hAT.2, le_rfl⟩
  have hβ := hF A hA
  have hβT := hmono hAT (mem_Ioc.mp hT) hAT.2
  obtain ⟨hscale, htime⟩ := time_bounds hK hp hγ hC hsize hAT.1 hβ (hF T hT) hFT (hmin T hT)
  have hsub : Ioc 0 A ⊆ Ioc 0 T := Ioc_subset_Ioc_right hAT.2
  have hle (s) (hs : s ∈ Ioc 0 A) := hmono (mem_Ioc.mp (hsub hs)) hAT (mem_Ioc.mp hs).2
  have hpow (s) (hs : s ∈ Ioc 0 A) : 1 ≤ (F A / F s) ^ p :=
    one_le_rpow ((one_le_div (hF s (hsub hs))).mpr (hle s hs)) hp.le
  have hexp (s) (hs : s ∈ Ioc 0 A) : 1 ≤ K ^ (γ * (F A - F s) / K) :=
    one_le_rpow hK.le (div_nonneg (mul_nonneg hγ (sub_nonneg.mpr (hle s hs))) hK₀.le)
  have hcomp (s) (hs : s ∈ Ioc 0 A) := comparison_of_score_le hK₀ hAT.1 (mem_Ioc.mp hs).1
    hβ (hF s (hsub hs)) (hmin s (hsub hs))
  refine ⟨hA, hmin, hβ, hβT, hβT.trans hFT, htime, hscale, hscale.trans htime,
    hpow, hexp, hcomp, ?_, ?_⟩
  · intro s hs
    have hs₀ : 0 < (s : ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp hs).1
    have hFs := hF s (hsub hs)
    have h := (le_mul_of_one_le_right (zero_le_one.trans (hpow s hs)) (hexp s hs)).trans (hcomp s hs)
    rw [div_rpow hβ.le hFs.le, div_le_div_iff₀ (by positivity) hs₀] at h
    rw [← rpow_le_rpow_iff (by positivity) hFs.le hp, mul_rpow hβ.le (by positivity), one_div,
      rpow_inv_rpow (by positivity) hp.ne', ← mul_div_assoc, div_le_iff₀' hA₀]
    exact h
  · intro hγ₀ s hs
    have hs₀ : 0 < (s : ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp hs).1
    rw [div_mul_eq_mul_div, le_div_iff₀' hγ₀, ← div_le_iff₀' hK₀,
      le_logb_iff_rpow_le hK (by positivity)]
    exact (le_mul_of_one_le_left (zero_le_one.trans (hexp s hs)) (hpow s hs)).trans (hcomp s hs)

theorem exists_selected (hK : 1 < K) (hp : 0 < p) (hγ : 0 ≤ γ) (hC : 0 < C₂)
    (hsize : C₂ * K ^ (p + γ) ≤ T) (hmono : MonotoneOn F (Set.Ioc 0 T))
    (hF : ∀ i ∈ Ioc 0 T, 0 < F i) (hFT : F T ≤ K) :
    ∃ A, IsSelected F T K p γ C₂ A := by
  have hK₀ := zero_lt_one.trans hK
  have hT : 0 < T := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hsize)
  obtain ⟨A, hA, hmin⟩ := (Ioc 0 T).exists_min_image (score F K p γ)
    ⟨T, mem_Ioc.mpr ⟨hT, le_rfl⟩⟩
  exact ⟨A, selected_of_minimal hK hp hγ hC hsize hmono hF hFT hA hmin⟩

theorem exists_power_selected (hK : 1 < K) (hp : 0 < p) (hC : 0 < C₂)
    (hsize : C₂ * K ^ p ≤ T) (hmono : MonotoneOn F (Set.Ioc 0 T))
    (hF : ∀ i ∈ Ioc 0 T, 0 < F i) (hFT : F T ≤ K) :
    ∃ A ∈ Ioc 0 T, (∀ s ∈ Ioc 0 T, F A ^ p / A ≤ F s ^ p / s) ∧
      0 < F A ∧ F A ≤ F T ∧ F A ≤ K ∧ C₂ * F A ^ p ≤ A ∧
      (∀ s ∈ Ioc 0 A, (F A / F s) ^ p ≤ (A : ℝ) / s) ∧
      ∀ s ∈ Ioc 0 A, F A * ((s : ℝ) / A) ^ (1 / p) ≤ F s := by
  obtain ⟨A, h⟩ := exists_selected hK hp (le_refl 0) hC (by simpa using hsize) hmono hF hFT
  refine ⟨A, h.mem, ?_, h.cost_pos, h.cost_le_terminal, h.cost_upper, h.time_lower, ?_, h.profile⟩
  · simpa only [score_zero] using h.minimal
  · simpa using h.comparison

end Optimlib.PrecisionScore
