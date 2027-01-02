module

public import Optimlib.Analysis.MinorCatalogue
public import Optimlib.Analysis.LabelProbability

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Finset Real Module PenalizedMinimizer

variable {m e : ℕ} {W R K : ℝ}

private theorem room (he : e ∈ Ico 1 m) (hW : 1 < W) (hw : 4 * (m : ℝ) ≤ W ^ (0.001 : ℝ))
    (hK : K ≤ 0.001 * (m : ℝ)) (hR : W ^ m ≤ R) :
    (e : ℝ) ^ 2 * W ^ (2 * K) ≤ R / 2 := by
  obtain ⟨he₀, hem⟩ := mem_Ico.mp he
  have hm : 2 ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
  have he₁ : (e : ℝ) ≤ W ^ (0.001 : ℝ) := by
    linarith only [hw, hm, (Nat.cast_lt.mpr hem : (e : ℝ) < m)]
  have h₂ : 2 ≤ W ^ (0.001 : ℝ) := by linarith only [hm, hw]
  rw [le_div_iff₀' zero_lt_two]
  calc
    _ ≤ W ^ (0.001 : ℝ) * ((W ^ (0.001 : ℝ)) ^ (2 : ℕ) * W ^ (2 * K)) := by
      gcongr
    _ ≤ W ^ m := by
      rw [← rpow_mul_natCast (zero_le_one.trans hW.le), ← rpow_add (zero_lt_one.trans hW),
        ← rpow_add (zero_lt_one.trans hW), ← rpow_natCast W m, Nat.cast_ofNat]
      exact rpow_le_rpow_of_exponent_le hW.le (by linarith only [hm, hK])
    _ ≤ _ := hR

structure MinorCover (e : ℕ) (W R K : ℝ) (S : Finset (Matrix (Fin e) (Fin e) ℤ)) : Prop where
  bound : ∀ M ∈ S, ∀ q ∈ minorLabels M, ‖WithLp.toLp 2 (integerPoint q)‖ ≤ R / 2
  covers : ∀ {ι : Type*} [Fintype ι] {E : Submodule ℝ (ι → ℝ)}, IsRational E →
    finrank ℝ E = e → cost W E ≤ 2 * K →
      ∃ M ∈ S, ∃ (b : Basis (Fin e) ℤ (integerLattice E)) (p : Fin e → ι),
        LabelMinor E M b p ∧ logb W (minorLabels M).ncard ≤ cost W E - 0.029 * e

/-- Tang and Lim, arXiv:2612.27844, Lemma 9, (123)–(125). -/
theorem exists_minor_cover :
    ∃ C : ℝ, 0 < C ∧ ∀ {m e : ℕ} {W R K : ℝ}, e ∈ Ico 1 m → 1 < W →
      4 * (m : ℝ) ≤ W ^ (0.001 : ℝ) → 0 ≤ K → K ≤ 0.001 * (m : ℝ) → W ^ m ≤ R →
      ∃ S : Finset (Matrix (Fin e) (Fin e) ℤ),
        (S.card : ℝ) ≤ C * W ^ (4 * (e : ℝ) * K) ∧ MinorCover e W R K S := by
  obtain ⟨C, hC, hc⟩ := exists_minor_catalogue
  refine ⟨C, hC, ?_⟩
  intro m e W R K he hW hw hK hK' hR
  have hW' := zero_lt_one.trans hW
  have he₀ := (mem_Ico.mp he).1
  have he₁ : 1 ≤ (e : ℝ) := by exact_mod_cast he₀
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast he₀.trans (mem_Ico.mp he).2.le
  have h₃ : 3 ≤ W ^ (0.001 : ℝ) := by linarith only [hm, hw]
  obtain ⟨S, hS, hM, hcov⟩ := hc e he₀ (W ^ (2 * K)) (one_le_rpow hW.le (by positivity))
  refine ⟨S, hS.trans ?_, fun M h q hq => ?_, ?_⟩
  · rw [← rpow_mul_natCast hW'.le, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hW.le
      (by linarith only [mul_le_mul_of_nonneg_right he₁ hK])) hC.le
  · exact (minorLabels_norm (hM _ h) hq).trans (room he hW hw hK' hR)
  intro ι _ E hE hr hcost
  have hd : height E ≤ W ^ (2 * K) := by
    apply (logb_le_iff_le_rpow hW (zero_lt_one.trans_le (one_le_height E))).mp
    unfold cost at hcost
    linarith only [hcost, Nat.cast_nonneg (α := ℝ) (finrank ℝ E)]
  obtain ⟨M, hMS, b, p, hb⟩ := hcov E hE hr hd
  refine ⟨M, hMS, b, p, hb, ?_⟩
  rw [show minorLabels M = {q | IsLabel b p q} from Set.ext hb.mem]
  simpa only [hr] using logb_labels_le hE (by omega) b hW h₃ p (by rw [← hb.eq]; exact hb.det)

end Optimlib.RationalSubspace
