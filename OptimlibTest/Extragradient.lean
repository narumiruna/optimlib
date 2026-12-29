/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Extragradient on a skew field and at the critical step
-/

set_option autoImplicit false

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib.Examples.Extragradient

local notation "E" => WithLp 2 (ℝ × ℝ)

noncomputable def rot (x : E) : E := WithLp.toLp 2 (-x.snd, x.fst)

private theorem monotone : IsStronglyMonotoneOn univ rot 0 := by
  intro x _ y _
  simp [rot, WithLp.prod_inner_apply]
  linarith

private theorem lip : LipschitzOnWith 1 rot univ := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x _ y _
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [rot, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  linarith

noncomputable def step := extragradient univ_nonempty isClosed_univ convex_univ rot (1 / 2)

theorem rotation (x : E) : ‖step x‖ ^ 2 = 13 / 16 * ‖x‖ ^ 2 ∧
    ‖viStep univ_nonempty isClosed_univ convex_univ rot (1 / 2) x‖ ^ 2 = 5 / 4 * ‖x‖ ^ 2 := by
  simp only [step, extragradient, viStep, metricProjection_of_mem _ _ _ (mem_univ _)]
  simp [rot, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  constructor <;> ring

theorem limit (x : E) : Tendsto (fun k => step^[k] x) atTop (𝓝 0) := by
  have hp : IsVISolution univ rot 0 := ⟨mem_univ _, fun y _ => by simp [rot, WithLp.prod_inner_apply]⟩
  obtain ⟨q, hq, ht, _⟩ := extragradient_tendsto univ_nonempty isClosed_univ convex_univ
    monotone lip (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) hp (mem_univ x)
  have h := hq.2 (q - rot q) (mem_univ _)
  rw [sub_right_comm, sub_self, zero_sub, inner_neg_right, real_inner_self_eq_norm_sq] at h
  have he : rot q = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (rot q)])
  have hq0 : q = 0 := by
    have hz := congrArg WithLp.fst he
    have hw := congrArg WithLp.snd he
    simp [rot] at hz hw
    exact WithLp.ofLp_injective 2 (Prod.ext hw hz)
  rwa [hq0] at ht

theorem critical :
    let T := extragradient univ_nonempty isClosed_univ convex_univ (id : ℝ → ℝ) 1
    (∀ n : ℕ, T^[n] 1 = 1) ∧ ¬ IsVISolution univ (id : ℝ → ℝ) 1 := by
  intro T
  refine ⟨?_, fun h => ?_⟩
  · have h : T 1 = 1 := by
      simp [T, extragradient, viStep, metricProjection_of_mem _ _ _ (mem_univ _)]
    exact fun n => (show Function.IsFixedPt T 1 from h).iterate n
  · have := h.2 0 (mem_univ _)
    norm_num [Real.inner_apply] at this

end Optimlib.Examples.Extragradient

#print axioms Optimlib.extragradient
#print axioms Optimlib.extragradient_mem
#print axioms Optimlib.extragradient_decrease
#print axioms Optimlib.extragradient_tendsto
#print axioms Optimlib.Examples.Extragradient.rot
#print axioms Optimlib.Examples.Extragradient.step
#print axioms Optimlib.Examples.Extragradient.rotation
#print axioms Optimlib.Examples.Extragradient.limit
#print axioms Optimlib.Examples.Extragradient.critical
