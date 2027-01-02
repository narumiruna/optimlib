module

public import Optimlib.Analysis.RowFit
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.AuxiliaryRows

open Finset Real
open scoped Classical BigOperators RealInnerProductSpace

variable {Ω Θ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M L m K : ℕ} {R W : ℝ} {p ρ : ℕ → ℝ} {d : ℕ → ℕ}
  {a : ℕ → Θ → Fin M → E} {z : Fin M → Ω → E}

def Domain (L : ℕ) (R : ℝ) (ρ : ℕ → ℝ) (a : ℕ → Θ → Fin M → E) (θ : Θ) : Prop :=
  ∀ j, (∑ i ∈ Icc 1 (L - 1), ‖a (i + 1) θ j - a i θ j‖ ^ 2 / ρ i ^ 2) ≤ (R ^ 12)⁻¹

def residual (L : ℕ) (R : ℝ) (ρ : ℕ → ℝ) (a : ℕ → Θ → Fin M → E) (z : Fin M → Ω → E)
    (i : ℕ) (θ : {θ // Domain L R ρ a θ}) (j : Fin M) (x : Ω) : ℝ :=
  ⟪a i θ.val j, z j x⟫

def Close (L : ℕ) (R : ℝ) (ρ : ℕ → ℝ) (a : ℕ → Θ → Fin M → E) (θ : Θ) (v : Fin M → E) : Prop :=
  ∀ i ∈ Icc 1 L, ∀ j, ‖a i θ j - v j‖ ≤ (R ^ 10)⁻¹ * ρ i

omit [InnerProductSpace ℝ E] in
theorem Close.domain {θ : Θ} {v : Fin M → E} (hc : Close L R ρ a θ v)
    (hR : 2 ≤ R) (hL : (L : ℝ) ≤ R) (hρ : ∀ h ∈ Icc 1 L, 0 < ρ h)
    (hmono : AntitoneOn ρ (Set.Icc 1 L)) : Domain L R ρ a θ := by
  have hR₀ := zero_lt_two.trans_le hR
  intro j
  refine (sum_le_card_nsmul _ _ (4 / R ^ 20) ?_).trans ?_
  swap
  · rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, ← mul_div_assoc,
      ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hc' : ((L - 1 : ℕ) : ℝ) ≤ R := (Nat.cast_le.mpr (Nat.sub_le L 1)).trans hL
    have h4 : (4 : ℝ) ≤ R ^ 7 := by
      exact le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 7) (pow_le_pow_left₀ zero_le_two hR _)
    have hh := mul_le_mul hc' h4 (by norm_num) hR₀.le
    exact (mul_le_mul_of_nonneg_right hh (pow_nonneg hR₀.le 12)).trans_eq (by ring)
  intro i hi
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hi
  have hi' : i ∈ Icc 1 L := mem_Icc.mpr (by omega)
  have hi'' : i + 1 ∈ Icc 1 L := mem_Icc.mpr (by omega)
  have hle := hmono (mem_Icc.mp hi') (mem_Icc.mp hi'') (Nat.le_succ _)
  have hnorm : ‖a (i+1) θ j - a i θ j‖ ≤ 2 * ((R ^ 10)⁻¹ * ρ i) := by
    rw [← sub_sub_sub_cancel_right (a (i+1) θ j) (a i θ j) (v j), two_mul]
    exact (norm_sub_le _ _).trans (add_le_add ((hc _ hi'' j).trans
      (mul_le_mul_of_nonneg_left hle (by positivity))) (hc _ hi' j))
  have hpos := hρ i hi'
  rw [div_le_iff₀ (by positivity)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by field_simp; ring)

private theorem error_le {s : ℝ} {x y w : E} (hR : 2 ≤ R) (hs : 0 ≤ s)
    (hw : ‖w‖ ≤ R) (he : ‖x - y‖ ≤ (R ^ 6)⁻¹ * s) :
    |⟪x, w⟫ - ⟪y, w⟫| ≤ (R ^ 5)⁻¹ * s := by
  have hR₀ := zero_lt_two.trans_le hR
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul he hw (norm_nonneg _) (by positivity)).trans_eq
    (by field_simp))

theorem residual_step (hW : 2 ≤ W) (hm : 1 ≤ m) (hR : W ^ m ≤ R)
    (hρ : ∀ h ∈ Icc 1 L, 0 < ρ h) (hz : ∀ j x, ‖z j x‖ ≤ R) (i : ℕ) (hi : i ∈ Icc 2 L)
    (θ : {θ // Domain L R ρ a θ}) (j : Fin M) (x : Ω) :
    |residual L R ρ a z i θ j x - residual L R ρ a z (i-1) θ j x| ≤ (W ^ (4*m))⁻¹ * ρ (i-1) := by
  have hW₁ := one_lt_two.trans_le hW
  have hR' := hW.trans ((le_self_pow₀ hW₁.le (Nat.ne_of_gt hm)).trans hR)
  have hR₀ := zero_lt_two.trans_le hR'
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
  have hpos := hρ (i-1) (mem_Icc.mpr (by omega))
  have hw : W ^ (4*m) ≤ R ^ 5 := by
    rw [Nat.mul_comm, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hR _).trans
      (pow_le_pow_right₀ (one_lt_two.trans_le hR').le (by decide))
  refine le_trans (error_le hR' hpos.le (hz j x) ?_) (mul_le_mul_of_nonneg_right
    (inv_anti₀ (by positivity) hw) hpos.le)
  have he := le_trans (single_le_sum (a := i-1) (fun _ _ => by positivity)
    (mem_Icc.mpr (by omega : 1 ≤ i - 1 ∧ i - 1 ≤ L - 1))) (θ.property j)
  rw [Nat.sub_add_cancel (by omega), div_le_iff₀ (by positivity)] at he
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, inv_pow, ← pow_mul]

variable [Fintype Ω]

def Target (L : ℕ) (R : ℝ) (p ρ : ℕ → ℝ) (a : ℕ → Θ → Fin M → E) (z : Fin M → Ω → E)
    (x : Fin M → Ω) : Prop :=
  ∃ θ v, Close L R ρ a θ v ∧ (∀ j, |⟪v j, z j (x j)⟫| ≤ ρ L / 4) ∧
    ∀ j h, h ∈ Icc 1 L → (𝔼 y, if |⟪v j, z j y⟫| ≤ 5 * ρ h then (1 : ℝ) else 0) ≤ p h

theorem Target.fits {x : Fin M → Ω} (ht : Target L R p ρ a z x) (hR : 2 ≤ R)
    (hL : 1 ≤ L) (hL' : (L : ℝ) ≤ R) (hρ : ∀ h ∈ Icc 1 L, 0 < ρ h)
    (hmono : AntitoneOn ρ (Set.Icc 1 L)) (hz : ∀ j y, ‖z j y‖ ≤ R) :
    Fits p ρ L (residual L R ρ a z) x := by
  obtain ⟨θ, v, hc, hs, hf⟩ := ht
  have hR₀ := zero_lt_two.trans_le hR
  have hR₁ := one_lt_two.trans_le hR
  have hlast : L ∈ Icc 1 L := mem_Icc.mpr ⟨hL, le_rfl⟩
  have hpos := hρ L hlast
  have he (j : Fin M) (y : Ω) : |⟪a L θ j, z j y⟫ - ⟪v j, z j y⟫| ≤ ρ L / 2 := by
    refine (error_le hR hpos.le (hz j y) ((hc L hlast j).trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
        (pow_le_pow_right₀ hR₁.le (by decide))) hpos.le))).trans ?_
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hpos.le zero_lt_two
      (hR.trans (le_self_pow₀ hR₁.le (by decide)))
  refine ⟨⟨θ, hc.domain hR hL' hρ hmono⟩, ?_, ?_⟩
  · intro j h hh
    refine le_trans (expect_le_expect fun y _ => ?_) (hf j h hh)
    split
    · rename_i hpass
      change |⟪a L θ j, z j y⟫| ≤ 4 * ρ h at hpass
      have hle := hmono (mem_Icc.mp hh) (mem_Icc.mp hlast) (mem_Icc.mp hh).2
      have hrev := (abs_sub_abs_le_abs_sub ⟪v j, z j y⟫ ⟪a L θ j, z j y⟫).trans
        (by rw [abs_sub_comm]; exact he j y : |⟪v j, z j y⟫ - ⟪a L θ j, z j y⟫| ≤ ρ L / 2)
      rw [ite_eq_left (by linarith only [hle, hrev, hpass, hpos] : |⟪v j, z j y⟫| ≤ 5 * ρ h)]
    · split <;> simp
  · intro j
    change |⟪a L θ j, z j (x j)⟫| ≤ ρ L
    linarith only [hs j, hpos, (abs_sub_abs_le_abs_sub _ _).trans (he j (x j))]

theorem target_le_of_cover [NeZero M] [Nonempty Ω] (hW : 2 ≤ W) (hm : 1 ≤ m) (hR : W ^ m ≤ R)
    (hL : 1 ≤ L) (hL' : (L : ℝ) ≤ W ^ m) (hK : 1 ≤ K) (hp : Schedule L p) (hmin : (W ^ m)⁻¹ ≤ p L)
    (hρ : ∀ h ∈ Icc 1 L, 0 < ρ h) (hmono : AntitoneOn ρ (Set.Icc 1 L)) (hz : ∀ j x, ‖z j x‖ ≤ R)
    (hc : (mesh M L ⌈1 / p L⌉₊ (W ^ (4 * m))⁻¹ ρ (residual L R ρ a z)).Covers M L K p d) :
    (𝔼 x, if Target L R p ρ a z x then (1 : ℝ) else 0) ≤
      K ^ L * exp (38 * M * L) * ∏ i ∈ Icc 1 L, (p i / p (i-1)) ^ (M - d i) := by
  refine le_trans (expect_le_expect fun x _ => ?_) (fit_le_of_cover hW hm hL hL' hK hp hmin
    hρ hmono (residual_step hW hm hR hρ hz) hc)
  split
  · rename_i h
    exact (ite_eq_left (h.fits (hW.trans ((le_self_pow₀ (one_lt_two.trans_le hW).le
      (Nat.ne_of_gt hm)).trans hR)) hL (hL'.trans hR) hρ hmono hz)).ge
  · split <;> simp

end Optimlib.AuxiliaryRows
