module

public import Optimlib.Analysis.InverseBound
public import Mathlib.Analysis.Matrix.PosDef
import Optimlib.Analysis.OrderedPivot

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PairedPivot

open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {R : ℝ} {H : Matrix (Fin n) (Fin n) ℝ}

noncomputable def kept (d : Fin n → ℝ) (z : ℝ) : Finset (Fin n) := univ.filter fun i => z ≤ d i

structure Factors (H L : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) (d : Fin n → ℝ)
    (R : ℝ) : Prop where
  diag : ∀ i, L (σ i) i = 1
  zeros : ∀ i j, i < j → L (σ i) j = 0
  entry : ∀ i j, |L i j| ≤ 1
  pos : ∀ i, 0 < d i
  antitone : Antitone d
  eq : H = L * diagonal d * Lᵀ
  unit : IsUnit L
  norm : ‖L‖ ≤ R
  inv : ‖L⁻¹‖ ≤ R
  tail : ∀ z : ℝ, 0 < z →
    let E := H - ∑ k ∈ kept d z, d k • vecMulVec (L.col k) (L.col k)
    E.PosSemidef ∧ (∀ i j, |E i j| ≤ z) ∧
      (open scoped Matrix.Norms.Frobenius in ‖E‖) ≤ n * z

theorem exists_factors (hn : 2 ≤ n) (hR : (n : ℝ) ^ (40 * n ^ 2) ≤ R) (hH : H.PosDef) :
    ∃ σ L d, Factors H L σ d R := by
  obtain ⟨σ, L, d, hd, hu, hb, hp, ha, he, ht⟩ := SchurPivot.exists_ordered hH
  have hdet : (L.submatrix σ id).det = 1 := by
    rw [det_of_isLowerTriangular (L.submatrix σ id) fun i j hij => hu i j hij]
    simp [hd]
  rw [det_permute] at hdet
  have hs : |L.det| = 1 := by
    have h := congrArg abs hdet
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;> simpa [he] using h
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hw (i j) : |L i j| ≤ (n : ℝ) ^ 0 := by simpa using hb i j
  refine ⟨σ, L, d, hd, hu, hb, hp, ha, he, ?_, ?_, ?_, fun z hz => ?_⟩
  · exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp (by rw [hs]; norm_num)))
  · exact (norm_matrix_le_of_entries hn hw).trans ((pow_le_pow_right₀ hn' (by nlinarith)).trans hR)
  · have h := norm_inverse_le_of_det (d := 0) hn hw (by simp [hs])
    exact h.trans ((pow_le_pow_right₀ hn' (by nlinarith)).trans hR)
  · obtain ⟨hE, hEz⟩ := ht z hz
    refine ⟨hE, hEz, (Matrix.frobenius_norm_le_sqrt_card_mul_norm _).trans ?_⟩
    rw [Fintype.card_fin, Real.sqrt_mul_self (by positivity)]
    exact mul_le_mul_of_nonneg_left ((Matrix.norm_le_iff hz.le).mpr hEz) (by positivity)

theorem cutoff_nonempty {n : ℕ} {H L : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} {z : ℝ}
    (ht : (1 : ℝ) ≤ H.trace) (hz : 0 < z) (hn : (n : ℝ) * z < 1)
    (he : ∀ i j, |(H - ∑ k : Fin n with z ≤ d k, d k • vecMulVec (L.col k) (L.col k)) i j| ≤ z) :
    (Finset.univ.filter fun k => z ≤ d k).Nonempty := by
  have h : (∑ _ : Fin n, z) < ∑ i, H i i := by
    simpa [Matrix.trace] using hn.trans_le ht
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt h
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  apply hi.not_ge
  simpa [hempty, abs_of_pos (hz.trans hi)] using he i i

theorem Factors.first [NeZero n] {U : Matrix (Fin n) (Fin n) ℝ} {σ : Equiv.Perm (Fin n)}
    {d : Fin n → ℝ} (hf : Factors H U σ d R) (ht : 1 ≤ H.trace) :
    1 / (n : ℝ) ≤ d 0 := by
  have hn := NeZero.pos n
  by_contra! h
  obtain ⟨z, h₁, h₂⟩ := exists_between h
  have hz := (hf.pos _).trans h₁
  rw [lt_div_iff₀ (by positivity), mul_comm] at h₂
  obtain ⟨i, hi⟩ := cutoff_nonempty ht hz h₂ (hf.tail _ hz).2.1
  exact h₁.not_ge ((Finset.mem_filter.mp hi).2.trans (hf.antitone (Fin.zero_le i)))

end Optimlib.PairedPivot
