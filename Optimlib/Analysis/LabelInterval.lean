module

public import Optimlib.Analysis.ApproximationProfile
public import Optimlib.Analysis.IntegerSlab
public import Optimlib.Analysis.LabelForm
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Module Real PenalizedMinimizer ApproximationProfile

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] {E : Submodule ℝ (ι → ℝ)}
  {s : Finset α} {f : α → (ι → ℝ) →ₗ[ℝ] ℝ} {v : EuclideanSpace ℝ ι}
  {W R L c δ u : ℝ} {t : ℕ}

/-- Tang and Lim, arXiv:2612.27844, Appendix E, (125)–(129). -/
theorem IntegerSlab.card_le_of_one_lt (h : IntegerSlab E f s v L c δ)
    (hE : IsRational E) (hW : 1 < W) (hR : 0 < R) (hL : 1 ≤ L)
    (hsmall : 4 * L ≤ W ^ (0.005 : ℝ))
    (hδ : (4 * L) ^ finrank ℝ E * height E * δ ≤ (R ^ t)⁻¹) (hs : 1 < s.card) :
    (s.card : ℝ) ≤ W ^ (cost W E - F W R v t - 0.025) := by
  obtain ⟨U, hU, hle, hr, hcard, hdist⟩ := h.exists_subspace hL hE
  have hD := zero_lt_one.trans_le (one_le_height E)
  have hd := zero_lt_one.trans_le (one_le_height U)
  have hL' : 1 ≤ 4 * L := by linarith only [hL]
  obtain ⟨_, _, hx, _⟩ := h.fit
  have hδ₀ := (mul_nonneg (zero_le_one.trans hL) (norm_nonneg _)).trans hx
  have hfeas : U ∈ feasible R v t := by
    refine ⟨hU, (le_mul_of_one_le_right Metric.infDist_nonneg (one_le_height U)).trans
      (hdist.trans (le_trans ?_ hδ))⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hL' (Nat.sub_le _ _)) hD.le) hδ₀
  have hpos : 0 < (s.card : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hs
  have hlog := logb_le_logb_of_le hW (mul_pos hpos hd) hcard
  rw [logb_mul hpos.ne' hd.ne', logb_mul (by positivity) hD.ne', logb_pow,
    Nat.cast_sub (Submodule.finrank_mono hle)] at hlog
  have hr' : (finrank ℝ U : ℝ) + 1 ≤ finrank ℝ E := by exact_mod_cast hr hs
  have hb := mul_le_mul_of_nonneg_left ((logb_le_iff_le_rpow hW
    (zero_lt_one.trans_le hL')).mpr hsmall)
    (sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono hle) :
      (finrank ℝ U : ℝ) ≤ finrank ℝ E))
  have hf := F_le_cost hW hR hfeas
  apply (logb_le_iff_le_rpow hW hpos).mp
  unfold cost at hf ⊢
  linarith only [hlog, hb, hf, hr']

def LabelBound (b : Basis κ ℤ (integerLattice E)) (p : κ → ι) (θ : κ → ℝ)
    (W δ u : ℝ) : Prop :=
  ∀ (s : Finset (κ → ℤ)) (c : ℝ), (∀ q ∈ s, IsLabel b p q) →
    (∀ q ∈ s, |(∑ i, θ i * (q i : ℝ)) - c| ≤ δ) →
      (s.card : ℝ) ≤ W ^ (cost W E * (1 - u) + 0.001) ∧ (u = 1 → s.card ≤ 1)

theorem labelBound_of_cost (hE : IsRational E) (b : Basis κ ℤ (integerLattice E))
    (p : κ → ι) (θ : κ → ℝ) (hW : 1 < W) (hR : 0 < R) (he : 0 < finrank ℝ E)
    (hsmall : 4 * (finrank ℝ E : ℝ) ≤ W ^ (0.005 : ℝ))
    (hfit : (finrank ℝ E : ℝ) * ‖v - WithLp.toLp 2 (∑ i, θ i • integerPoint (b i).val)‖ ≤ δ)
    (hδ : (4 * (finrank ℝ E : ℝ)) ^ finrank ℝ E * height E * δ ≤ (R ^ t)⁻¹)
    (hu : u ≤ 1) (hcost : cost W E * u - 0.001 < F W R v t) :
    LabelBound b p θ W δ u := by
  intro s c hs hc
  have hb := cost_nonneg hW E
  rcases le_or_gt s.card 1 with h | h
  · exact ⟨(by exact_mod_cast h : (s.card : ℝ) ≤ 1).trans (one_le_rpow hW.le
      (add_nonneg (mul_nonneg hb (sub_nonneg.mpr hu)) (by norm_num))), fun _ => h⟩
  have hslab : IntegerSlab E (labelForm b p) s v (finrank ℝ E) c δ := by
    refine ⟨fun q hq => (hs q hq).integral, ?_, fun q hq q' hq' =>
      (hs q hq).eq_of_eqOn (hs q' hq'), _, ?_, hfit, ?_⟩
    · intro q hq x _
      rw [← hE.finrank_integerLattice, finrank_eq_card_basis b]
      exact (hs q hq).bound x
    · exact E.sum_mem fun i _ => E.smul_mem _ (mem_integerLattice.mp (b i).property)
    · intro q hq
      rw [(hs q hq).apply_sum]
      exact hc q hq
  have hcard := hslab.card_le_of_one_lt hE hW hR (by exact_mod_cast he) hsmall hδ h
  refine ⟨hcard.trans (rpow_le_rpow_of_exponent_le hW.le (by linarith only [hcost])), ?_⟩
  intro hu'
  have hlt := rpow_lt_one_of_one_lt_of_neg hW
    (show cost W E - F W R v t - 0.025 < 0 by rw [hu', mul_one] at hcost; linarith only [hcost])
  exact_mod_cast (hcard.trans_lt hlt).le

end Optimlib.RationalSubspace
