module

public import Optimlib.Analysis.PowerSchedule
public import Optimlib.Analysis.ProfileRecord
public import Optimlib.Analysis.RecordGrid
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib

open Module Real PenalizedMinimizer RationalSubspace

namespace RecordGrid

def fraction (δ : ℝ) (i : ℕ) : ℝ := (i : ℝ) / stages δ

def reverseExponent (δ β : ℝ) (i : ℕ) : ℝ :=
  if stages δ < i then 0 else β * (1 - fraction δ (i - 1)) + 0.04

theorem Bounds.payments {A e : ℕ} {B H β δ : ℝ} {F : ℕ → ℝ} (h : Bounds A e B H β δ F)
    (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ β) :
    PairedSavings.HasPayments (stages δ) β b (fraction δ) (reverseExponent δ β) := by
  have hL := h.stages_pos
  apply PairedSavings.hasPayments hL hb hb' (hb.trans hb')
  · simp [fraction]
  · exact div_self (by positivity)
  · exact fun _ _ _ _ hij => div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _)
  intro i hi
  rw [reverseExponent, ite_eq_right (not_lt.mpr hi), Nat.add_sub_cancel]
  exact add_le_add_right (by norm_num) _

end RecordGrid

namespace ProfileRecord

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {W R B H z p K : ℝ}
  {T A : ℕ} {F G : ℕ → ℝ} {v x : EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ κ}
  {E : Submodule ℝ (ι → ℝ)}

structure Scheduled (W R B H z p K : ℝ) (T A : ℕ) (F G : ℕ → ℝ)
    (v : EuclideanSpace ℝ ι) (E : Submodule ℝ (ι → ℝ)) : Prop
    extends IsRecord W R B H z p K T A F G v E where
  extension : ∀ U, IsRational U → E ≤ U → cost W E ≤ cost W U
  small : (finrank ℝ E : ℝ) < z / H → RecordGrid.Bounds A (finrank ℝ E) B H (cost W E)
    (RecordGrid.width (finrank ℝ E) H (cost W E)) F
  large : z / H ≤ (finrank ℝ E : ℝ) → ∃ L u, PowerGrid.Bounds A L p (cost W E) u F

theorem IsRecord.scheduled (h : IsRecord W R B H z p K T A F G v E)
    (hW : 1 < W) (hB : 1000000000000000 ≤ B) (hH : 2 ≤ H) (hp : 1 < p) (hp' : p ≤ 2)
    (hν : logb W (√2) ≤ 0.00001) : Scheduled W R B H z p K T A F G v E := by
  refine ⟨h, fun _ hU hle => cost_le_of_le hW h.choice.1.2 hU hle, ?_, ?_⟩
  · intro hsmall
    obtain ⟨β, rank, side, hsel, he, hb⟩ := h.selected
    simpa only [he, hb] using RecordGrid.of_selected hsel (by rwa [he]) hH hp.le hp' hν
      (by linarith only [hB])
  · intro _
    have he : 1 ≤ (finrank ℝ E : ℝ) := by exact_mod_cast h.rank_pos
    have hb : 0.03 ≤ cost W E := by linarith only [h.cost_lower, he]
    obtain ⟨L, u, hg⟩ := PowerGrid.exists_grid hp hb
    exact ⟨L, u, hg.bounds hB hp hp' hb h.time_lower hν h.profile⟩

def HighCost (W R K : ℝ) (T : ℕ) (v : EuclideanSpace ℝ ι) : Prop :=
  ∀ E, IsRational E → cost W E < K → (R ^ T)⁻¹ < distance v E

theorem highCost_iff (hW : 1 < W) (hR : 0 < R) :
    HighCost W R K T v ↔ K ≤ ApproximationProfile.F W R v T := by
  constructor
  · intro h
    obtain ⟨E, hE, he⟩ := ApproximationProfile.F_attained hW hR v T
    rw [he]
    exact le_of_not_gt fun hlt => (h E hE.1.1 hlt).not_ge hE.1.2
  · intro h E hE hc
    exact lt_of_not_ge fun hd => hc.not_ge
      (h.trans (ApproximationProfile.F_le_cost hW hR ⟨hE, hd⟩))

def Alternatives (W R B H z p K : ℝ) (T : ℕ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : Prop :=
  let F := jointF W R x y
  let G := jointG W R x y
  (HighCost W R K T x ∧ HighCost W R K T y) ∨
    (F T < K ∧ ∃ A, (∃ E, Scheduled W R B H z p K T A F G x E) ∨
      (∃ E, Scheduled W R B H z p K T A F G y E))

theorem alternatives (hW : 1 < W) (hR : 1 ≤ R) (hscale : W ^ (2 * K) ≤ R)
    (hK : 2 ≤ K) (hν : logb W (√2) ≤ 0.00001)
    (hzeroX : 2 * K < logb W (1 + R ^ 2 * ‖x‖ ^ 2) / 2)
    (hzeroY : 2 * K < logb W (1 + R ^ 2 * ‖y‖ ^ 2) / 2)
    (hB : 1000000000000000 ≤ B) (hH : 2 ≤ H) (hz : 0 < z) (hlog : log z ≤ H)
    (hp : 1 < p) (hp' : p ≤ 2) (hT : 2 * B * (2 * K) ^ p ≤ (T : ℝ)) :
    Alternatives W R B H z p K T x y := by
  rcases le_or_gt K (jointF W R x y T) with h | h
  · left
    rw [highCost_iff hW (zero_lt_one.trans_le hR), highCost_iff hW (zero_lt_one.trans_le hR)]
    exact le_min_iff.mp h
  obtain ⟨A, hA⟩ := exists_record hW hR hscale (by linarith only [hK])
    (by linarith only [hK, hν]) hzeroX hzeroY h (by linarith only [hB]) hH hz hlog hp.le hp' hT
  refine Or.inr ⟨h, A, ?_⟩
  rcases hA with ⟨E, hE⟩ | ⟨E, hE⟩
  · exact .inl ⟨E, hE.scheduled hW hB hH hp hp' hν⟩
  · exact .inr ⟨E, hE.scheduled hW hB hH hp hp' hν⟩

end ProfileRecord

end Optimlib
