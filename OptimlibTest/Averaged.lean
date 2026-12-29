import Optimlib

/-!
# A strict average versus a reflection and a translation
-/

set_option autoImplicit false

open Filter Topology

namespace Optimlib.Examples.Averaged

noncomputable def relax (x : ℝ) : ℝ := x / 2 + 1

theorem relax_averaged : IsAveraged (1 / 2) relax := by
  refine ⟨by norm_num, by norm_num, fun _ => 2, ?_, fun x => ?_⟩
  · exact LipschitzWith.of_dist_le_mul fun x y => by simp
  · simp only [relax, smul_eq_mul]
    ring

theorem relax_error (x : ℝ) (k : ℕ) : relax^[k] x - 2 = (1 / 2) ^ k * (x - 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, relax]
    linarith

theorem relax_limit (x : ℝ) : Tendsto (fun k => relax^[k] x) atTop (𝓝 2) := by
  obtain ⟨q, hq, ht⟩ := relax_averaged.exists_tendsto_iterate (p := 2) (by norm_num [relax]) x
  have he : q = 2 := by unfold relax at hq; linarith
  rwa [he] at ht

theorem relax_last_step (x : ℝ) {k : ℕ} (hk : 0 < k) :
    k * ‖relax^[k] x - relax^[k-1] x‖ ^ 2 ≤ ‖x - 2‖ ^ 2 := by
  have h := relax_averaged.last_increment_sq_le (p := 2) (by norm_num [relax]) x hk
  convert h using 1
  ring

/-- A fixed point and nonexpansiveness alone do not suffice. -/
theorem reflection : LipschitzWith 1 (fun x : ℝ => -x) ∧ -(0 : ℝ) = 0 ∧
    ¬ ∃ p, Tendsto (fun n => (fun x : ℝ => -x)^[n] 1) atTop (𝓝 p) := by
  refine ⟨LipschitzWith.of_dist_le_mul fun x y => by simp, neg_zero, ?_⟩
  rintro ⟨p, hp⟩
  have hn : -p = p := by
    apply tendsto_nhds_unique hp.neg
    simpa only [Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr hp
  have he (n : ℕ) : ‖(fun x : ℝ => -x)^[n] 1‖ = 1 := by
    induction n with
    | zero => simp
    | succ n ih => rwa [Function.iterate_succ_apply', norm_neg]
  have hu : ‖p‖ = 1 := tendsto_nhds_unique hp.norm (by simpa only [he] using
    (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))))
  norm_num [show p = 0 by linarith] at hu

theorem translation : IsAveraged (1 / 2) (fun x : ℝ => x + 1) ∧
    ¬ ∃ p : ℝ, p + 1 = p := by
  refine ⟨⟨by norm_num, by norm_num, fun x => x + 2, ?_, ?_⟩, by simp⟩
  · exact LipschitzWith.of_dist_le_mul fun x y => by simp
  · intro x
    simp only [smul_eq_mul]
    ring

end Optimlib.Examples.Averaged

#print axioms Optimlib.IsFirmlyNonexpansive
#print axioms Optimlib.IsAveraged
#print axioms Optimlib.IsFirmlyNonexpansive.id_sub
#print axioms Optimlib.isFirmlyNonexpansive_iff_reflection
#print axioms Optimlib.isFirmlyNonexpansive_iff_isAveraged
#print axioms Optimlib.IsAveraged.lipschitz
#print axioms Optimlib.IsAveraged.decrease
#print axioms Optimlib.IsAveraged.fejer
#print axioms Optimlib.IsAveraged.sum_increment_sq_le
#print axioms Optimlib.IsAveraged.summable_increment_sq
#print axioms Optimlib.IsAveraged.last_increment_sq_le
#print axioms Optimlib.IsAveraged.tendsto_increment
#print axioms Optimlib.IsAveraged.exists_tendsto_iterate
#print axioms Optimlib.IsFirmlyNonexpansive.lipschitz
#print axioms Optimlib.Examples.Averaged.relax
#print axioms Optimlib.Examples.Averaged.relax_averaged
#print axioms Optimlib.Examples.Averaged.relax_error
#print axioms Optimlib.Examples.Averaged.relax_limit
#print axioms Optimlib.Examples.Averaged.relax_last_step
#print axioms Optimlib.Examples.Averaged.reflection
#print axioms Optimlib.Examples.Averaged.translation
