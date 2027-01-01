module

public import Optimlib.Analysis.PenalizedMinimizer
public import Optimlib.Analysis.FiniteHeight
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.ApproximationProfile

open Module Real RationalSubspace PenalizedMinimizer

variable {ι : Type*} [Fintype ι]

local notation "Space" => Submodule ℝ (ι → ℝ)

def feasible (R : ℝ) (v : EuclideanSpace ℝ ι) (s : ℕ) : Set Space :=
  {E | IsRational E ∧ distance v E ≤ (R ^ s)⁻¹}

def F (W R : ℝ) (v : EuclideanSpace ℝ ι) (s : ℕ) : ℝ :=
  (optimalValue (cost W) (feasible R v s)).toReal

def G (W R : ℝ) (v : EuclideanSpace ℝ ι) (s : ℕ) : ℝ :=
  (optimalValue (value W R v s) {E | IsRational E}).toReal

variable {W R B K : ℝ} {v : EuclideanSpace ℝ ι} {s : ℕ} {E : Submodule ℝ (ι → ℝ)}

theorem cost_nonneg (hW : 1 < W) (E : Space) : 0 ≤ cost W E :=
  add_nonneg (logb_nonneg hW (one_le_height E)) (by positivity)

theorem cost_le_value (hW : 1 < W) (R : ℝ) (v : EuclideanSpace ℝ ι) (s : ℕ) (E : Space) :
    cost W E ≤ value W R v s E := by
  apply le_add_of_nonneg_right
  apply div_nonneg _ zero_le_two
  apply logb_nonneg hW
  rw [pow_mul']
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem finite_cost_le (hW : 1 < W) (B : ℝ) :
    {E : Space | IsRational E ∧ cost W E ≤ B}.Finite := by
  apply (finite_height_le (W ^ B)).subset
  rintro E ⟨hE, hcost⟩
  refine ⟨hE, (logb_le_iff_le_rpow hW (zero_lt_one.trans_le (one_le_height E))).mp ?_⟩
  exact (le_add_of_nonneg_right (by positivity)).trans hcost

private theorem finite_nonempty_minimizers {S : Set Space} {f : Space → ℝ} (hW : 1 < W)
    (hrat : ∀ E ∈ S, IsRational E) (hne : S.Nonempty) (hf : ∀ E, cost W E ≤ f E) :
    (minimizers f S).Finite ∧ (minimizers f S).Nonempty := by
  obtain ⟨U, hU⟩ := hne
  have hfin : {E ∈ S | f E ≤ f U}.Finite :=
    (finite_cost_le hW (f U)).subset fun E hE => ⟨hrat E hE.1, (hf E).trans hE.2⟩
  refine ⟨hfin.subset fun _ h => ⟨h.1, h.2 hU⟩, ?_⟩
  obtain ⟨V, hV, hmin⟩ := Set.exists_min_image _ f hfin ⟨U, hU, le_rfl⟩
  refine ⟨V, hV.1, isMinOn_iff.mpr fun E hE => ?_⟩
  rcases le_total (f E) (f U) with h | h
  · exact hmin E ⟨hE, h⟩
  · exact hV.2.trans h

theorem F_attained (hW : 1 < W) (hR : 0 < R) (v : EuclideanSpace ℝ ι) (s : ℕ) :
    ∃ E ∈ minimizers (cost W) (feasible R v s), F W R v s = cost W E := by
  have hne : (feasible R v s).Nonempty := by
    refine ⟨coordinate Finset.univ, isRational_coordinate _, ?_⟩
    have h : distance v (coordinate Finset.univ) = 0 := by
      apply Metric.infDist_zero_of_mem
      exact ⟨v.ofLp, fun i hi => (hi (Finset.mem_univ i)).elim, WithLp.toLp_ofLp _ _⟩
    rw [h]
    positivity
  obtain ⟨E, hE⟩ := (finite_nonempty_minimizers (S := feasible R v s) (f := cost W) hW
    (fun _ h => h.1) hne (fun _ => le_rfl)).2
  refine ⟨E, hE, ?_⟩
  rw [F, (mem_minimizers_iff_optimalValue.mp hE).2, EReal.toReal_coe]

theorem G_eq_of_mem_minimizers (hE : E ∈ minimizers (value W R v s) {U | IsRational U}) :
    G W R v s = value W R v s E := by
  rw [G, (mem_minimizers_iff_optimalValue.mp hE).2, EReal.toReal_coe]

theorem G_attained (hW : 1 < W) (R : ℝ) (v : EuclideanSpace ℝ ι) (s : ℕ) :
    ∃ E, IsChoice W R v s E ∧ G W R v s = value W R v s E := by
  obtain ⟨hfin, hne⟩ := finite_nonempty_minimizers (S := {E | IsRational E}) hW (fun _ h => h)
    ⟨coordinate ∅, isRational_coordinate _⟩ (cost_le_value hW R v s)
  obtain ⟨E, hE, hmin⟩ := Set.exists_min_image _ (fun E : Space => finrank ℝ E) hfin hne
  have hc : IsChoice W R v s E := ⟨hE, isMinOn_iff.mpr hmin⟩
  exact ⟨E, hc, G_eq_of_mem_minimizers hE⟩

theorem F_le_cost (hW : 1 < W) (hR : 0 < R) (hE : E ∈ feasible R v s) :
    F W R v s ≤ cost W E := by
  obtain ⟨U, hU, he⟩ := F_attained hW hR v s
  exact he.le.trans (hU.2 hE)

theorem G_le_value (hW : 1 < W) (R : ℝ) (v : EuclideanSpace ℝ ι) (s : ℕ)
    (hE : IsRational E) : G W R v s ≤ value W R v s E := by
  obtain ⟨U, hU, he⟩ := G_attained hW R v s
  exact he.le.trans (hU.1.2 hE)

theorem F_monotone (hW : 1 < W) (hR : 1 ≤ R) (v : EuclideanSpace ℝ ι) :
    Monotone (F W R v) := by
  intro s t hst
  have hR₀ := zero_lt_one.trans_le hR
  obtain ⟨E, hE, he⟩ := F_attained hW hR₀ v t
  rw [he]
  exact F_le_cost hW hR₀ ⟨hE.1.1, hE.1.2.trans
    (inv_anti₀ (pow_pos hR₀ s) (pow_le_pow_right₀ hR hst))⟩

theorem value_monotone (hW : 1 < W) (hR : 1 ≤ R) (v : EuclideanSpace ℝ ι) (E : Space) :
    Monotone (fun s => value W R v s E) := by
  intro s t hst
  have hR₀ := zero_lt_one.trans_le hR
  unfold value objective
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ zero_le_two
  apply logb_le_logb_of_le hW (by positivity)
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hR (Nat.mul_le_mul_left 2 hst)) (sq_nonneg _)) _

theorem G_monotone (hW : 1 < W) (hR : 1 ≤ R) (v : EuclideanSpace ℝ ι) :
    Monotone (G W R v) := by
  intro s t hst
  obtain ⟨E, hE, he⟩ := G_attained hW R v t
  rw [he]
  exact (G_le_value hW R v s hE.1.1).trans (value_monotone hW hR v E hst)

private theorem value_eq (W R : ℝ) (v : EuclideanSpace ℝ ι) (s : ℕ) (E : Space) :
    value W R v s E = cost W E + logb W (√(1 + (distance v E * R ^ s) ^ 2)) := by
  have h := logb_pow W (√(1 + (distance v E * R ^ s) ^ 2)) 2
  rw [sq_sqrt (by positivity), Nat.cast_ofNat] at h
  rw [value, objective, pow_mul', mul_comm ((R ^ s) ^ 2), ← mul_pow, h,
    mul_div_cancel_left₀ _ two_ne_zero]

theorem G_le_F_add (hW : 1 < W) (hR : 0 < R) (v : EuclideanSpace ℝ ι) (s : ℕ) :
    G W R v s ≤ F W R v s + logb W (√2) := by
  obtain ⟨E, hE, he⟩ := F_attained hW hR v s
  apply (G_le_value hW R v s hE.1.1).trans
  rw [he, value_eq]
  apply add_le_add_right
  apply logb_le_logb_of_le hW (by positivity)
  apply sqrt_le_sqrt
  have hd : distance v E * R ^ s ≤ 1 := by
    apply (le_mul_inv_iff₀ (pow_pos hR s)).mp
    rw [one_mul]
    exact hE.1.2
  have hd₀ : 0 ≤ distance v E := Metric.infDist_nonneg
  simpa only [one_pow, one_add_one_eq_two] using
    add_le_add_right (pow_le_pow_left₀ (by positivity) hd 2) (1 : ℝ)

theorem distance_le_of_value_le (hW : 1 < W) (hR : 0 < R) (h : value W R v s E ≤ B) :
    distance v E ≤ W ^ B * (R ^ s)⁻¹ := by
  rw [value_eq] at h
  apply (le_mul_inv_iff₀ (pow_pos hR s)).mpr
  have hd : 0 ≤ distance v E := Metric.infDist_nonneg
  refine le_trans ?_ ((logb_le_iff_le_rpow hW (by positivity)).mp
    ((le_add_of_nonneg_left (cost_nonneg hW E)).trans h))
  exact (le_sqrt (by positivity) (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)

theorem distance_bot (v : EuclideanSpace ℝ ι) : distance v ⊥ = ‖v‖ := by
  rw [distance, Submodule.bot_coe, Set.image_singleton, WithLp.toLp_zero,
    Metric.infDist_singleton, dist_zero_right]

theorem ne_bot_of_distance_le (hd : distance v E ≤ B) (hv : B < ‖v‖) : E ≠ ⊥ := by
  rintro rfl
  exact hv.not_ge ((distance_bot v).ge.trans hd)

theorem cost_lower (hW : 1 < W) (hne : E ≠ ⊥) : 0.03 ≤ cost W E := by
  have hrank : 1 ≤ finrank ℝ E :=
    Nat.one_le_iff_ne_zero.mpr fun h => hne (Submodule.finrank_eq_zero.mp h)
  apply le_trans _ (le_add_of_nonneg_left (logb_nonneg hW (one_le_height E)))
  simpa using mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrank : (↑(1 : ℕ) : ℝ) ≤ finrank ℝ E)
    (by positivity : (0 : ℝ) ≤ 0.03)

theorem F_lower (hW : 1 < W) (hR : 0 < R) (hv : (R ^ s)⁻¹ < ‖v‖) : 0.03 ≤ F W R v s := by
  obtain ⟨E, hE, he⟩ := F_attained hW hR v s
  rw [he]
  exact cost_lower hW (ne_bot_of_distance_le hE.1.2 hv)

theorem G_bounds (hW : 1 < W) (hR : 0 < R) (hG : G W R v s ≤ 2 * K)
    (hzero : 2 * K < logb W (1 + R ^ (2 * s) * ‖v‖ ^ 2) / 2) :
    0.03 ≤ G W R v s ∧ ∀ E ∈ minimizers (value W R v s) {U | IsRational U},
      E ≠ ⊥ ∧ distance v E ≤ W ^ (2 * K) * (R ^ s)⁻¹ := by
  have hne (E : Space) (hE : value W R v s E ≤ 2 * K) : E ≠ ⊥ := by
    rintro rfl
    rw [value, objective, distance_bot] at hE
    exact hzero.not_ge ((le_add_of_nonneg_left (cost_nonneg hW _)).trans hE)
  constructor
  · obtain ⟨E, _, he⟩ := G_attained hW R v s
    rw [he]
    exact (cost_lower hW (hne E (he.ge.trans hG))).trans (cost_le_value hW R v s E)
  · intro E hE
    have h := (G_eq_of_mem_minimizers hE).ge.trans hG
    exact ⟨hne E h, distance_le_of_value_le hW hR h⟩

end Optimlib.ApproximationProfile
