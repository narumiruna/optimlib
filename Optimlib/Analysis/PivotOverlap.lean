module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PairedPivot

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {R F q : ℝ}

local notation "Sq" => Matrix (Fin n) (Fin n) ℝ

private theorem entry_bound (X : Sq) (i j : Fin n) : |X i j| ≤ ‖X‖ :=
  (Matrix.norm_le_iff (norm_nonneg _)).mp (Matrix.norm_le_l2_opNorm X) i j

private theorem norm_transpose (X : Sq) : ‖Xᵀ‖ = ‖X‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

private theorem entry_three {a b c : ℝ} {X Y Z : Sq}
    (hx : ‖X‖ ≤ a) (hy : ‖Y‖ ≤ b) (hz : ‖Z‖ ≤ c) (i j : Fin n) :
    |(X * Y * Z) i j| ≤ a * b * c := by
  have ha := (norm_nonneg _).trans hx
  have hb := (norm_nonneg _).trans hy
  refine (entry_bound _ _ _).trans ((norm_mul_le _ _).trans ?_)
  exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ha)) hz
    (norm_nonneg _) (mul_nonneg ha hb)

variable {B S H Y L M : Matrix (Fin n) (Fin n) ℝ} {d p : Fin n → ℝ}

private theorem overlap_eq (hl : IsUnit L) (hm : IsUnit M)
    (hH : H = L * diagonal d * Lᵀ) (hB : M * diagonal p * Mᵀ = B)
    (j k : Fin n) :
    (Mᵀ * L) j k * (p j * d k) =
      ((M⁻¹ * (B - S) * L) j k * d k +
        (M⁻¹ * (B - S) * (Y - H) * L⁻¹ᵀ) j k) +
        (M⁻¹ * (S * Y) * L⁻¹ᵀ) j k + p j * (Mᵀ * (H - Y) * L⁻¹ᵀ) j k := by
  have hil := Matrix.nonsing_inv_mul L ((isUnit_iff_isUnit_det _).mp hl)
  have him := Matrix.nonsing_inv_mul M ((isUnit_iff_isUnit_det _).mp hm)
  have he : M⁻¹ * B = diagonal p * Mᵀ := by
    rw [← hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, him, one_mul]
  have he' : H * L⁻¹ᵀ = L * diagonal d := by
    rw [hH, Matrix.mul_assoc, ← transpose_mul, hil, transpose_one, mul_one]
  have eq : diagonal p * (Mᵀ * L) * diagonal d =
      (M⁻¹ * (B - S) * L * diagonal d + M⁻¹ * (B - S) * (Y - H) * L⁻¹ᵀ) +
      M⁻¹ * (S * Y) * L⁻¹ᵀ + diagonal p * (Mᵀ * (H - Y) * L⁻¹ᵀ) := by
    rw [← Matrix.mul_assoc _ Mᵀ, ← he, Matrix.mul_assoc _ L, ← he',
      Matrix.mul_assoc _ L, ← he', ← Matrix.mul_assoc (diagonal p) _ L⁻¹ᵀ, ← Matrix.mul_assoc _ _ (H - Y), ← he]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have e := congrArg (fun X : Sq => X j k) eq
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply] at e
  rwa [mul_left_comm _ (p j), ← mul_assoc]

theorem overlap_bound (hl : IsUnit L) (hm : IsUnit M)
    (hH : H = L * diagonal d * Lᵀ) (hB : M * diagonal p * Mᵀ = B)
    (hL : ‖L‖ ≤ R) (hLi : ‖L⁻¹‖ ≤ R) (hM : ‖M‖ ≤ R) (hMi : ‖M⁻¹‖ ≤ R)
    (hR : 4 ≤ R) (hF : 1 ≤ F)
    (hbs : ‖B - S‖ ≤ F * R ^ 6) (hsy : ‖S * Y‖ ≤ 2 * q) (hhy : ‖H - Y‖ ≤ R * q)
    (j k : Fin n) (hp : 0 < p j) (hd : 0 < d k) (hsmall : q * R ≤ d k) :
    |(Mᵀ * L) j k| * (p j * d k) ≤ R ^ 9 * F * d k + 2 * q * R ^ 2 + p j * R ^ 3 * q := by
  have hR₀ : 0 < R := by linarith only [hR]
  have hF₀ : 0 < F := zero_lt_one.trans_le hF
  have hlt : ‖L⁻¹ᵀ‖ ≤ R := (norm_transpose _).trans_le hLi
  have hmt : ‖Mᵀ‖ ≤ R := (norm_transpose _).trans_le hM
  have hml := entry_three hMi hbs hL j k
  have hmb := (norm_mul_le M⁻¹ (B - S)).trans (mul_le_mul hMi hbs (norm_nonneg _) hR₀.le)
  have hmh := entry_three hmb ((norm_sub_rev _ _).trans_le hhy) hlt j k
  have hms := entry_three hMi hsy hlt j k
  have hmy := entry_three hmt hhy hlt j k
  have hsum {a b c e : ℝ} :
      |a| + |b| ≤ R ^ 9 * F * d k → |c| ≤ 2 * q * R ^ 2 → |e| ≤ p j * R ^ 3 * q →
      |a + b + c + e| ≤ R ^ 9 * F * d k + 2 * q * R ^ 2 + p j * R ^ 3 * q :=
    fun h₁ h₂ h₃ => (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans h₁) h₂)) h₃)
  rw [← abs_of_pos (mul_pos hp hd), ← abs_mul, overlap_eq (S := S) (Y := Y) hl hm hH hB]
  refine hsum ?_ (hms.trans_eq (by ring)) ?_
  · rw [abs_mul, abs_of_pos hd]
    refine (add_le_add (mul_le_mul_of_nonneg_right hml hd.le) hmh).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ F * R ^ 8)
    have h₂ := mul_le_mul_of_nonneg_right (show 2 ≤ R by linarith only [hR])
      (by positivity : 0 ≤ F * R ^ 8 * d k)
    linarith only [h₁, h₂]
  rw [abs_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left hmy hp.le).trans_eq (by ring)

end Optimlib.PairedPivot
