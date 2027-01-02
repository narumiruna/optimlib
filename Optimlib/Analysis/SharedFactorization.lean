module

public import Optimlib.Analysis.RationalLDL
public import Optimlib.Analysis.SpectralMinor
import Optimlib.Analysis.InverseBound
import Optimlib.Analysis.PivotRatio

@[expose] public section

set_option autoImplicit false

namespace Optimlib.SharedMeasurements

open Matrix LeadingFactor Finset
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {B G : Matrix (Fin n) (Fin n) ℝ}
local notation "Sq" => Matrix (Fin n) (Fin n) ℝ

theorem MinorBounds.pivot_le (hn : 2 ≤ n) (hB : B.PosDef) (hg : IsUnit G)
    (h : MinorBounds hB.posSemidef G) (k : Fin n) :
    let t := spectrumDesc hB.posSemidef k
    ((n : ℝ) ^ (22 * n))⁻¹ * t ≤ pivot (Gᵀ * B * G) k ∧
      pivot (Gᵀ * B * G) k ≤ (n : ℝ) ^ (22 * n) * t := by
  have he := posDef_change hB hg
  have ht := spectrumDesc_nonneg hB.posSemidef
  intro t
  refine pivot_ratio hn k.isLt (ht k) (leading_pos he k.isLt.le) (leading_pos he k.isLt)
    (prod_nonneg fun _ _ => ht _) ?_ (h.leading _ _) ((le_abs_self _).trans (h.minor _ _ _ _))
    (h.leading _ _) ((le_abs_self _).trans (h.minor _ _ _ _))
  rw [Fin.prod_univ_castSucc]
  rfl

theorem MinorBounds.lower_le (hn : 2 ≤ n) (hB : B.PosDef) (hg : IsUnit G)
    (h : MinorBounds hB.posSemidef G) (i k : Fin n) :
    |lower (Gᵀ * B * G) i k| ≤ (n : ℝ) ^ (22 * n) :=
  column_ratio hn k.isLt (leading_pos (posDef_change hB hg) k.isLt) (h.leading _ _)
    (h.minor _ _ (insertLast k i) (Fin.castLE k.isLt))

theorem MinorBounds.factor_le (hn : 2 ≤ n) (hB : B.PosDef) (hg : IsUnit G)
    (h : MinorBounds hB.posSemidef G) (hG : ‖G‖ ≤ (n : ℝ) ^ 2)
    (hd : ((n : ℝ) ^ (8 * n))⁻¹ ≤ |G.det|) :
    ‖factor G B‖ ≤ (n : ℝ) ^ (40 * n ^ 2) ∧
    ‖(factor G B)⁻¹‖ ≤ (n : ℝ) ^ (40 * n ^ 2) := by
  have he := posDef_change hB hg
  have hl := h.lower_le hn hB hg
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ht : ‖Gᵀ‖ ≤ (n : ℝ) ^ 2 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    exact hG
  have ha : ∀ i k, |Gᵀ i k| ≤ (n : ℝ) ^ 2 :=
    (Matrix.norm_le_iff (sq_nonneg _)).mp ((Matrix.norm_le_l2_opNorm _).trans ht)
  unfold factor
  constructor
  · have hi := norm_inverse_le_of_det (d := 8 * n) hn ha (by rwa [det_transpose])
    refine (norm_mul_le _ _).trans ((mul_le_mul hi (norm_matrix_le_of_entries hn hl)
      (norm_nonneg _) (by positivity)).trans ?_)
    rw [← pow_add]
    exact pow_le_pow_right₀ hn₁ (by nlinarith)
  have ht' : IsUnit Gᵀ.det := by rwa [det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  have hi := norm_inverse_le_of_det (d := 0) hn hl (by rw [det_lower he]; simp)
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ ht']
  refine (norm_mul_le _ _).trans ((mul_le_mul hi ht (norm_nonneg _) (by positivity)).trans ?_)
  rw [← pow_add]
  exact pow_le_pow_right₀ hn₁ (by nlinarith)

structure IsFactorization (hB : B.PosDef) (G : Sq) (R : ℝ) : Prop where
  unit : IsUnit (factor G B)
  eq : factor G B * diagonal (pivot (Gᵀ * B * G)) * (factor G B)ᵀ = B
  norm : ‖factor G B‖ ≤ R
  inv : ‖(factor G B)⁻¹‖ ≤ R
  pos : ∀ k, 0 < pivot (Gᵀ * B * G) k
  bounds : ∀ k, R⁻¹ * spectrumDesc hB.posSemidef k ≤ pivot (Gᵀ * B * G) k ∧
    pivot (Gᵀ * B * G) k ≤ R * spectrumDesc hB.posSemidef k

theorem exists_factorization {Ω κ : Type*} [Fintype κ] (hn : 2 ≤ n)
    (S : Finset Ω) {A : Ω → κ → Sq} (hA : ∀ w k, (A w k).PosDef)
    (hsize : Fintype.card κ * (n + 1) + 1 ≤ n ^ 3) {R : ℝ} (hR : (n : ℝ) ^ (40 * n ^ 2) ≤ R) :
    ∃ (G : Sq) (T : Finset Ω), IsUnit G ∧ T ⊆ S ∧ S.card ≤ 2 * T.card ∧
      ∀ w ∈ T, ∀ k, IsFactorization (hA w k) G R := by
  obtain ⟨G, T, hg, hnG, hd, hT, ht, h⟩ :=
    exists_minor_bounds hn S (fun w k => (hA w k).posSemidef) hsize
  refine ⟨G, T, hg, hT, ht, fun w hw k => ?_⟩
  have he := posDef_change (hA w k) hg
  obtain ⟨ha, hb⟩ := (h w hw k).factor_le hn (hA w k) hg hnG hd
  refine ⟨?_, factor_eq (hA w k) hg, ha.trans hR, hb.trans hR, pivot_pos he, ?_⟩
  · have hu : IsUnit Gᵀ.det := by rwa [det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    rw [Matrix.isUnit_iff_isUnit_det, factor, det_mul, det_lower he, mul_one]
    exact Matrix.isUnit_nonsing_inv_det _ hu
  intro i
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hx := (pow_le_pow_right₀ hn₁ (show 22 * n ≤ 40 * n ^ 2 by nlinarith)).trans hR
  have hp := spectrumDesc_nonneg (hA w k).posSemidef i
  obtain ⟨hu, hv⟩ := (h w hw k).pivot_le hn (hA w k) hg i
  exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hx) hp).trans hu,
    hv.trans (mul_le_mul_of_nonneg_right hx hp)⟩

end Optimlib.SharedMeasurements
