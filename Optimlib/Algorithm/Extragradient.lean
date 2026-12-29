/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Variational.NaturalResidual

/-!
# Extragradient for monotone variational inequalities

Both projections start from `x`. Only the field evaluation moves to the predictor.
The descent estimate needs a solution but no boundedness of the feasible set.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {C : Set H} {F : H → H} {t : ℝ} {L : ℝ≥0}

private theorem extragradient_estimate {x y z p : H} (ht : 0 < t)
    (h₁ : 0 ≤ ⟪y - (x - t • F x), z - y⟫)
    (h₂ : 0 ≤ ⟪z - (x - t • F y), p - z⟫)
    (hy : 0 ≤ ⟪F y, y - p⟫) (hl : ‖F x - F y‖ ≤ L * ‖x - y‖) :
    ‖z - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 - (1 - (t * L) ^ 2) * ‖x - y‖ ^ 2 := by
  have h : 2 * t * ⟪F x - F y, z - y⟫ ≤
      (t * L) ^ 2 * ‖x - y‖ ^ 2 + ‖z - y‖ ^ 2 := by
    have ha := (real_inner_le_norm (F x - F y) (z - y)).trans
      (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left ha ht.le,
      sq_nonneg (t * L * ‖x - y‖ - ‖z - y‖)]
  have h₃ := mul_nonneg ht.le hy
  simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right, real_inner_smul_right,
    real_inner_comm, real_inner_self_eq_norm_sq] at h₁ h₂ h₃ h ⊢
  linarith

variable [CompleteSpace H] (hne : C.Nonempty) (hcl : IsClosed C) (hc : Convex ℝ C)

noncomputable def extragradient (F : H → H) (t : ℝ) (x : H) : H :=
  metricProjection hne hcl hc (x - t • F (viStep hne hcl hc F t x))

theorem extragradient_mem (F : H → H) (t : ℝ) (x : H) (hx : x ∈ C) (k : ℕ) :
    (extragradient hne hcl hc F t)^[k] x ∈ C := by
  cases k with
  | zero => exact hx
  | succ k => rw [Function.iterate_succ_apply']; exact metricProjection_mem hne hcl hc _

theorem extragradient_decrease (hm : IsStronglyMonotoneOn C F 0) (hl : LipschitzOnWith L F C)
    (ht : 0 < t) {x p : H} (hx : x ∈ C) (hp : IsVISolution C F p) :
    ‖extragradient hne hcl hc F t x - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 -
      (1 - (t * L) ^ 2) * ‖naturalResidual hne hcl hc F t x‖ ^ 2 := by
  let y := viStep hne hcl hc F t x
  have hy : y ∈ C := metricProjection_mem hne hcl hc _
  refine extragradient_estimate ht (metricProjection_inner hne hcl hc _
    (metricProjection_mem hne hcl hc _)) (metricProjection_inner hne hcl hc _ hp.1) ?_ ?_
  · have h := hm y hy p hp.1
    rw [zero_mul, inner_sub_left] at h
    exact (hp.2 y hy).trans (sub_nonneg.mp h)
  · simpa only [dist_eq_norm] using hl.dist_le_mul _ hx _ hy

/-- Both the iterates and the predictor points converge to the same solution. -/
theorem extragradient_tendsto [FiniteDimensional ℝ H]
    (hm : IsStronglyMonotoneOn C F 0) (hl : LipschitzOnWith L F C)
    (ht : 0 < t) (hs : t * L < 1) {p : H} (hp : IsVISolution C F p) {x : H} (hx : x ∈ C) :
    let u := fun k => (extragradient hne hcl hc F t)^[k] x
    ∃ q, IsVISolution C F q ∧ Tendsto u atTop (𝓝 q) ∧
      Tendsto (fun k => viStep hne hcl hc F t (u k)) atTop (𝓝 q) := by
  intro u
  let R := naturalResidual hne hcl hc F t
  let c := 1 - (t * L) ^ 2
  have hc' : 0 < c := sub_pos.mpr (pow_lt_one₀ (by positivity) hs (by decide))
  have hu (k) : u k ∈ C := extragradient_mem hne hcl hc F t x hx k
  have hd (q : H) (hq : IsVISolution C F q) (k) :
      c * ‖R (u k)‖ ^ 2 ≤ ‖u k - q‖ ^ 2 - ‖u (k+1) - q‖ ^ 2 := by
    rw [le_sub_comm]
    dsimp only [u]
    rw [Function.iterate_succ_apply']
    exact extragradient_decrease hne hcl hc hm hl ht (hu k) hq
  have he (k) : 0 ≤ c * ‖R (u k)‖ ^ 2 := mul_nonneg hc'.le (sq_nonneg _)
  have hf : FejerMonotone u {q | IsVISolution C F q} := by
    intro q hq k
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp ((he k).trans (hd q hq k)))
  have hR : Tendsto (fun k => R (u k)) atTop (𝓝 0) := by
    have h := tendsto_zero_of_telescope (v := fun k => ‖u k - p‖ ^ 2)
      (fun k => sq_nonneg _) he (hd p hp)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [mul_div_cancel_left₀ _ hc'.ne', zero_div, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_zero] using (h.div_const c).sqrt
  have hb (k : ℕ) : u k ∈ Metric.closedBall p (dist x p) := by
    have hn : Antitone (fun k => dist (u k) p) := antitone_nat_of_succ_le (hf p hp)
    exact Metric.mem_closedBall.mpr (hn (Nat.zero_le k))
  obtain ⟨q, _, φ, hφ, hq⟩ := (isCompact_closedBall p (dist x p)).tendsto_subseq hb
  have hC := hcl.mem_of_tendsto hq (Eventually.of_forall fun n => hu (φ n))
  have hzero : R q = 0 := tendsto_nhds_unique
    ((continuousOn_naturalResidual hne hcl hc hl.continuousOn t).continuousWithinAt hC
      |>.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hq, Eventually.of_forall fun n => hu (φ n)⟩)) (hR.comp hφ.tendsto_atTop)
  have hv := (naturalResidual_eq_zero_iff hne hcl hc ht F q).mp hzero
  have huq := hf.tendsto_of_subseq hv hφ hq
  refine ⟨q, hv, huq, ?_⟩
  simpa only [R, naturalResidual, sub_sub_cancel, sub_zero] using huq.sub hR

end Optimlib
