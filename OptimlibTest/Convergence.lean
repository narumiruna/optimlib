/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false
open Filter
open scoped Topology

namespace Optimlib.Examples

theorem telescope_zero_steps (e v : ℕ → ℝ) :
    ∑ i ∈ Finset.range 0, e i ≤ v 0 - v 0 :=
  sum_range_le_of_telescope fun _ hi => (Nat.not_lt_zero _ hi).elim

theorem reciprocal_zero_steps {e : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (he : ∀ i, 0 ≤ e i) :
    e 0 ≤ e 0 / (1 + (0 : ℕ) * c * e 0) :=
  le_div_of_reciprocal_step hc he 0 fun _ hi => (Nat.not_lt_zero _ hi).elim

theorem quadratic_zero_initial {e : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (he : ∀ i, 0 ≤ e i)
    (h0 : e 0 = 0) (hs : ∀ i, e (i + 1) ≤ e i - c * e i ^ 2) (k : ℕ) : e k = 0 := by
  apply le_antisymm _ (he k)
  simpa [h0] using le_div_of_reciprocal_step hc he k fun i _ =>
    le_reciprocal_step_of_quadratic_decrease hc (he i) (hs i)

theorem geometric_zero_ratio {e : ℕ → ℝ} (he : ∀ i, 0 ≤ e i)
    (h : ∀ i, e (i + 1) ≤ 0 * e i) {k : ℕ} (hk : 0 < k) : e k = 0 := by
  apply le_antisymm _ (he k)
  simpa [zero_pow hk.ne'] using le_geom (u := e) le_rfl k fun i _ => h i

theorem geometric_ratio_one :
    (∀ k : ℕ, (1 : ℝ) ≤ 1 ^ k * 1) ∧ ¬ Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
  exact ⟨fun _ => by simp, fun h => one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)⟩

theorem fejerMonotone_not_convergent :
    FejerMonotone (fun k => (-1 : ℝ) ^ k) {0} ∧
      ¬ ∃ p, Tendsto (fun k : ℕ => (-1 : ℝ) ^ k) atTop (𝓝 p) := by
  constructor
  · simp [FejerMonotone, Real.dist_eq]
  · rintro ⟨p, h⟩
    have hneg : p = -p := tendsto_nhds_unique_of_eventuallyEq
      ((tendsto_add_atTop_iff_nat 1).mpr h) h.neg (.of_forall fun k => by simp [pow_succ])
    have habs : |p| = 1 := tendsto_nhds_unique_of_eventuallyEq h.abs tendsto_const_nhds
      (.of_forall fun k => abs_neg_one_pow k)
    simp [show p = 0 by linarith] at habs

theorem geometric_gap {e : ℕ → ℝ} {q ε : ℝ} (hq : 0 < q) (hq' : q < 1)
    (he : ∀ i, 0 ≤ e i) (h0 : 0 < e 0) (hε : 0 < ε) (hs : ∀ i, e (i + 1) ≤ q * e i) :
    Tendsto e atTop (𝓝 0) ∧
      ∀ k : ℕ, Real.log (ε / e 0) / Real.log q ≤ k → e k ≤ ε := by
  have hbound (k : ℕ) := le_geom (u := e) hq.le k fun i _ => hs i
  exact ⟨tendsto_zero_of_le_geometric hq.le hq' he hbound, fun k =>
    le_epsilon_of_le_geometric hq hq' h0 hε (hbound k)⟩

theorem reciprocal_gap {e : ℕ → ℝ} {c ε : ℝ} (hc : 0 < c)
    (he : ∀ i, 0 ≤ e i) (hε : 0 < ε) (hs : ∀ i, e (i + 1) ≤ e i - c * e i ^ 2) :
    Tendsto e atTop (𝓝 0) ∧ ∀ k : ℕ, 0 < k → c⁻¹ / ε ≤ k → e k ≤ ε := by
  have hbound (k : ℕ) (hk : 0 < k) := le_inv_div_of_reciprocal_step hc he hk fun i _ =>
    le_reciprocal_step_of_quadratic_decrease hc.le (he i) (hs i)
  exact ⟨tendsto_zero_of_le_div he hbound, fun k hk =>
    le_epsilon_of_le_div hk hε (hbound k hk)⟩

theorem telescoping_gap {e v : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε) (hv : ∀ i, 0 ≤ v i)
    (he : ∀ i, 0 ≤ e i) (hm : Antitone e) (hstep : ∀ i, e (i + 1) ≤ v i - v (i + 1)) :
    Tendsto e atTop (𝓝 0) ∧ ∀ k : ℕ, 0 < k → v 0 / ε ≤ k → e k ≤ ε := by
  have hbound (k : ℕ) (hk : 0 < k) : e k ≤ v 0 / k := by
    simpa using le_div_of_telescope_of_antitone hk (hv k) hm fun i _ => hstep i
  exact ⟨tendsto_zero_of_le_div he hbound, fun k hk =>
    le_epsilon_of_le_div hk hε (hbound k hk)⟩

theorem telescoping_residual {e v : ℕ → ℝ} {ε b : ℝ} (hε : 0 < ε) (hv : ∀ i, b ≤ v i)
    (he : ∀ i, 0 ≤ e i) (hstep : ∀ i, e i ≤ v i - v (i + 1)) :
    Tendsto e atTop (𝓝 0) ∧ ∀ k : ℕ, 0 < k → (v 0 - b) / ε ≤ k → ∃ i < k, e i ≤ ε := by
  refine ⟨tendsto_zero_of_telescope hv he hstep, fun k hk hcount => ?_⟩
  obtain ⟨i, hi, h⟩ := exists_le_div_of_telescope hk (hv k) fun i _ => hstep i
  exact ⟨i, hi, le_epsilon_of_le_div hk hε h hcount⟩

theorem fejer_converges {X : Type*} [MetricSpace X] {x : ℕ → X} {S : Set X}
    {p : X} {φ : ℕ → ℕ} (hx : FejerMonotone x S) (hp : p ∈ S) (hφ : StrictMono φ)
    (h : Tendsto (x ∘ φ) atTop (𝓝 p)) : Tendsto x atTop (𝓝 p) :=
  hx.tendsto_of_subseq hp hφ h

theorem contraction_zero {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → X} (hf : ContractingWith 0 f) : ∃ p, ∀ x, f x = p := by
  obtain ⟨p, _, _, h⟩ := exists_unique_fixedPoint_of_contracting hf
  refine ⟨p, fun x => dist_le_zero.mp ?_⟩
  simpa using (h x).1 1

end Optimlib.Examples

#print axioms Optimlib.sum_range_le_of_telescope
#print axioms Optimlib.exists_le_div_of_telescope
#print axioms Optimlib.le_div_of_telescope_of_antitone
#print axioms Optimlib.tendsto_zero_of_telescope
#print axioms Optimlib.le_epsilon_of_le_div
#print axioms Optimlib.tendsto_zero_of_le_div
#print axioms Optimlib.le_epsilon_of_le_geometric
#print axioms Optimlib.tendsto_zero_of_le_geometric
#print axioms Optimlib.le_reciprocal_step_of_quadratic_decrease
#print axioms Optimlib.le_div_of_reciprocal_step
#print axioms Optimlib.le_inv_div_of_reciprocal_step
#print axioms Optimlib.FejerMonotone
#print axioms Optimlib.FejerMonotone.tendsto_of_subseq
#print axioms Optimlib.exists_unique_fixedPoint_of_contracting
#print axioms Optimlib.Examples.telescope_zero_steps
#print axioms Optimlib.Examples.reciprocal_zero_steps
#print axioms Optimlib.Examples.quadratic_zero_initial
#print axioms Optimlib.Examples.geometric_zero_ratio
#print axioms Optimlib.Examples.geometric_ratio_one
#print axioms Optimlib.Examples.fejerMonotone_not_convergent
#print axioms Optimlib.Examples.geometric_gap
#print axioms Optimlib.Examples.reciprocal_gap
#print axioms Optimlib.Examples.telescoping_gap
#print axioms Optimlib.Examples.telescoping_residual
#print axioms Optimlib.Examples.fejer_converges
#print axioms Optimlib.Examples.contraction_zero
