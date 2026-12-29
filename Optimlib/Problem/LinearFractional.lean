/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Optimlib.Problem.Reformulation
import Mathlib.Tactic.Ring

/-!
# Linear-fractional programs

Scale a feasible point by the reciprocal of its positive denominator. The scaled
variable is free, not restricted to an orthant. A positive scale gives an exact
change of variables. Allowing scale zero preserves the infimum if the original
problem is feasible, but can introduce optimizers that cannot be recovered.

For finite row families in finite dimension the scaled problem is an affine LP.
The arguments only need a real vector space: limits are taken in the objective.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set Topology

namespace Optimlib

/-- Data for a ratio of affine functions with linear inequality and equality rows. -/
structure LinearFractional (E ι κ : Type*) [AddCommGroup E] [Module ℝ E] where
  G : ι → E →ₗ[ℝ] ℝ
  h : ι → ℝ
  A : κ → E →ₗ[ℝ] ℝ
  b : κ → ℝ
  c : E →ₗ[ℝ] ℝ
  d : ℝ
  e : E →ₗ[ℝ] ℝ
  f : ℝ

namespace LinearFractional

variable {E ι κ : Type*} [AddCommGroup E] [Module ℝ E] (P : LinearFractional E ι κ)

/-- The strict denominator constraint excludes division by zero. -/
def feasible : Set E :=
  {x | (∀ i, P.G i x ≤ P.h i) ∧ (∀ j, P.A j x = P.b j) ∧ 0 < P.e x + P.f}

noncomputable def objective (x : E) : ℝ := (P.c x + P.d) / (P.e x + P.f)

/-- The normalized constraints with a nonnegative scale. -/
def scaledFeasible : Set (E × ℝ) :=
  {p | (∀ i, P.G i p.1 ≤ P.h i * p.2) ∧ (∀ j, P.A j p.1 = P.b j * p.2) ∧
    P.e p.1 + P.f * p.2 = 1 ∧ 0 ≤ p.2}

/-- Only points with positive scale can be divided back to the original domain. -/
def positiveFeasible : Set (E × ℝ) := P.scaledFeasible ∩ {p | 0 < p.2}

/-- The scaled objective is linear, hence affine. -/
noncomputable def scaledObjective : E × ℝ →ₗ[ℝ] ℝ :=
  P.c.comp (LinearMap.fst ℝ E ℝ) + P.d • LinearMap.snd ℝ E ℝ

theorem scaledObjective_apply (p : E × ℝ) :
    P.scaledObjective p = P.c p.1 + P.d * p.2 := rfl

theorem convex_scaledFeasible : Convex ℝ P.scaledFeasible := by
  intro p hp q hq a b ha hb hab
  simp only [scaledFeasible, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, map_add, map_smul, smul_eq_mul]
  refine ⟨fun i => ?_, fun j => ?_, ?_,
    add_nonneg (mul_nonneg ha hp.2.2.2) (mul_nonneg hb hq.2.2.2)⟩
  · refine (add_le_add (mul_le_mul_of_nonneg_left (hp.1 i) ha)
      (mul_le_mul_of_nonneg_left (hq.1 i) hb)).trans_eq ?_
    ring
  · rw [hp.2.1 j, hq.2.1 j]
    ring
  · calc
      _ = a * (P.e p.1 + P.f * p.2) + b * (P.e q.1 + P.f * q.2) := by ring
      _ = 1 := by rw [hp.2.2.1, hq.2.2.1, mul_one, mul_one, hab]

/-- Normalize the denominator to one. -/
noncomputable def lift (x : E) : E × ℝ :=
  ((P.e x + P.f)⁻¹ • x, (P.e x + P.f)⁻¹)

/-- Divide by the scale. Recovery theorems require a strictly positive scale. -/
noncomputable def recover (p : E × ℝ) : E := p.2⁻¹ • p.1

variable {x : E} {p : E × ℝ}

theorem lift_mem_positiveFeasible (hx : x ∈ P.feasible) : P.lift x ∈ P.positiveFeasible := by
  have hz := inv_pos.mpr hx.2.2
  refine ⟨⟨fun i => ?_, fun j => ?_, ?_, hz.le⟩, hz⟩
  · rw [lift, map_smul, smul_eq_mul, mul_comm (P.h i)]
    exact mul_le_mul_of_nonneg_left (hx.1 i) hz.le
  · rw [lift, map_smul, smul_eq_mul, hx.2.1 j, mul_comm]
  · rw [lift, map_smul, smul_eq_mul, mul_comm P.f, ← mul_add, inv_mul_cancel₀ hx.2.2.ne']

theorem recover_lift (hx : x ∈ P.feasible) : recover (P.lift x) = x :=
  inv_smul_smul₀ (inv_ne_zero hx.2.2.ne') x

theorem scaledObjective_lift (x : E) : P.scaledObjective (P.lift x) = P.objective x := by
  simp only [scaledObjective_apply, lift, objective, map_smul, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem denominator_recover (hp : p ∈ P.positiveFeasible) :
    P.e (recover p) + P.f = p.2⁻¹ := by
  rw [recover, map_smul, smul_eq_mul]
  calc
    _ = p.2⁻¹ * (P.e p.1 + P.f * p.2) := by
      rw [mul_add, mul_comm P.f, inv_mul_cancel_left₀ hp.2.ne']
    _ = _ := by rw [hp.1.2.2.1, mul_one]

theorem recover_mem_feasible (hp : p ∈ P.positiveFeasible) : recover p ∈ P.feasible := by
  refine ⟨fun i => ?_, fun j => ?_, ?_⟩
  · rw [recover, map_smul, smul_eq_mul, inv_mul_le_iff₀ hp.2, mul_comm]
    exact hp.1.1 i
  · rw [recover, map_smul, smul_eq_mul, hp.1.2.1 j, mul_comm (P.b j),
      inv_mul_cancel_left₀ hp.2.ne']
  · rw [P.denominator_recover hp]
    exact inv_pos.mpr hp.2

theorem lift_recover (hp : p ∈ P.positiveFeasible) : P.lift (recover p) = p := by
  rw [lift, P.denominator_recover hp, inv_inv, recover, smul_inv_smul₀ hp.2.ne']

theorem objective_recover (hp : p ∈ P.positiveFeasible) :
    P.objective (recover p) = P.scaledObjective p := by
  rw [← P.scaledObjective_lift, P.lift_recover hp]

theorem recover_image : recover '' P.positiveFeasible = P.feasible := by
  have hinv : InvOn P.lift recover P.positiveFeasible P.feasible :=
    ⟨fun _ => P.lift_recover, fun _ => P.recover_lift⟩
  exact (hinv.bijOn (fun _ => P.recover_mem_feasible) (fun _ => P.lift_mem_positiveFeasible)).image_eq

theorem positiveFeasible_nonempty_iff : P.positiveFeasible.Nonempty ↔ P.feasible.Nonempty := by
  rw [← P.recover_image, image_nonempty]

theorem values_positiveFeasible :
    P.scaledObjective '' P.positiveFeasible = P.objective '' P.feasible :=
  values_eq_of_image_eq P.recover_image fun _ hp => (P.objective_recover hp).symm

theorem optimalValue_positiveFeasible :
    optimalValue P.scaledObjective P.positiveFeasible = optimalValue P.objective P.feasible :=
  optimalValue_eq_of_image_eq P.recover_image fun _ hp => (P.objective_recover hp).symm

theorem mem_minimizers_positiveFeasible_iff :
    p ∈ minimizers P.scaledObjective P.positiveFeasible ↔
      p ∈ P.positiveFeasible ∧ recover p ∈ minimizers P.objective P.feasible :=
  mem_minimizers_iff_of_image_eq P.recover_image fun _ hp => (P.objective_recover hp).symm

/-- Approach any scaled point, including one with scale zero, from positive scales.
Only the objective needs a limit; no topology on `E` is necessary. -/
theorem scaledObjective_segment {q : E × ℝ} (hp : p ∈ P.scaledFeasible)
    (hq : q ∈ P.positiveFeasible) :
    (∀ᶠ t : ℝ in 𝓝[>] 0, (1 - t) • p + t • q ∈ P.positiveFeasible) ∧
      Tendsto (fun t : ℝ => P.scaledObjective ((1 - t) • p + t • q))
        (𝓝[>] 0) (𝓝 (P.scaledObjective p)) := by
  constructor
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have ht' := sub_nonneg.mpr ht.2.le
    exact ⟨P.convex_scaledFeasible hp hq.1 ht' ht.1.le (sub_add_cancel _ _),
      add_pos_of_nonneg_of_pos (mul_nonneg ht' hp.2.2.2) (mul_pos ht.1 hq.2)⟩
  · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [map_add, map_smul, smul_eq_mul, sub_zero, one_mul, zero_mul, add_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const (P.scaledObjective p) |>.add
        (ht.mul_const (P.scaledObjective q))

/-- Passing a lower bound through the segment limit also handles infimum `⊥`. -/
theorem optimalValue_scaledFeasible_eq_positive (h : P.feasible.Nonempty) :
    optimalValue P.scaledObjective P.scaledFeasible =
      optimalValue P.scaledObjective P.positiveFeasible := by
  obtain ⟨q, hq⟩ := P.positiveFeasible_nonempty_iff.mpr h
  refine le_antisymm (le_optimalValue_iff.mpr fun _ hp => optimalValue_le _ hp.1) ?_
  refine le_optimalValue_iff.mpr fun p hp => ?_
  obtain ⟨hmem, hlim⟩ := P.scaledObjective_segment hp hq
  exact ge_of_tendsto (EReal.tendsto_coe.mpr hlim) (hmem.mono fun _ ht => optimalValue_le _ ht)

/-- With a feasible original problem, allowing scale zero preserves the infimum. -/
theorem optimalValue_scaledFeasible (h : P.feasible.Nonempty) :
    optimalValue P.scaledObjective P.scaledFeasible = optimalValue P.objective P.feasible :=
  (P.optimalValue_scaledFeasible_eq_positive h).trans P.optimalValue_positiveFeasible

/-- At positive scale the LP minimizers correspond to the original minimizers. -/
theorem mem_minimizers_scaledFeasible_iff (hz : 0 < p.2) :
    p ∈ minimizers P.scaledObjective P.scaledFeasible ↔
      p ∈ P.scaledFeasible ∧ recover p ∈ minimizers P.objective P.feasible := by
  rw [mem_minimizers_iff_optimalValue]
  refine and_congr_right fun hp => ?_
  have hrec := P.recover_mem_feasible (p := p) ⟨hp, hz⟩
  rw [P.optimalValue_scaledFeasible ⟨_, hrec⟩, mem_minimizers_iff_optimalValue,
    and_iff_right hrec, P.objective_recover ⟨hp, hz⟩]

theorem lift_mem_minimizers (hx : x ∈ minimizers P.objective P.feasible) :
    P.lift x ∈ minimizers P.scaledObjective P.scaledFeasible := by
  have hp := P.lift_mem_positiveFeasible hx.1
  rw [P.mem_minimizers_scaledFeasible_iff hp.2, P.recover_lift hx.1]
  exact ⟨hp.1, hx⟩

/-- An LP optimizer with scale zero alone does not witness original attainment. -/
theorem minimizers_nonempty_iff :
    (minimizers P.objective P.feasible).Nonempty ↔
      ∃ p ∈ minimizers P.scaledObjective P.scaledFeasible, 0 < p.2 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, P.lift_mem_minimizers hx, (P.lift_mem_positiveFeasible hx.1).2⟩
  · rintro ⟨p, hp, hz⟩
    exact ⟨_, ((P.mem_minimizers_scaledFeasible_iff hz).mp hp).2⟩

end LinearFractional
end Optimlib
