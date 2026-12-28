/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.RegularCoderivative

/-!
# Limiting coderivative of the second-order cone projection at the vertex

The six regular regimes give a finite union of closed sets of pairs of covectors.
Projecting out the unit direction and the weight preserves closedness by compactness.
Conversely each pair is realized along a ray, or by approaching a mixed weight
from the open interval. No unit vector is needed when the cone is a ray.
-/

@[expose] public section

set_option autoImplicit false

open Filter NormedSpace
open scoped RealInnerProductSpace Topology

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X : Type*} [TopologicalSpace X]

local notation "V" => WithLp 2 (ℝ × E)

private theorem isClosed_exists_mem {Y : Type*} [TopologicalSpace Y] {s : Set Y}
    (hs : IsCompact s) {p : X → Y → Prop} (hp : IsClosed {z : X × Y | p z.1 z.2}) :
    IsClosed {x | ∃ y ∈ s, p x y} := by
  let := isCompact_iff_compactSpace.mp hs
  have hi : IsClosed {z : X × s | p z.1 z.2} :=
    hp.preimage (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  simpa [Set.image, Prod.exists, Subtype.exists] using isClosedMap_fst_of_compactSpace _ hi

/-- The scalar coordinate of a frame element recovers the ray coefficient. -/
private theorem isClosed_frame_test {d c y : X → V}
    (hd : Continuous d) (hc : Continuous c) (hy : Continuous y)
    (hf : ∀ x, (c x).fst = 1 / 2) :
    IsClosed {x | (∃ a : ℝ, 0 ≤ a ∧ d x = a • c x) ∧ 0 ≤ ⟪y x, c x⟫} := by
  have he (x : X) : (∃ a : ℝ, 0 ≤ a ∧ d x = a • c x) ↔
      0 ≤ 2 * (d x).fst ∧ d x = (2 * (d x).fst) • c x := by
    constructor
    · rintro ⟨a, ha, h⟩
      have heq : 2 * (d x).fst = a := by
        rw [h, WithLp.smul_fst, hf, smul_eq_mul]
        ring
      rw [heq]
      exact ⟨ha, h⟩
    · exact fun ⟨ha, h⟩ => ⟨_, ha, h⟩
  simp only [he, Set.ofPred_and]
  exact ((isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_eq hd (by fun_prop))).inter (isClosed_le continuous_const (hy.inner hc))

variable [FiniteDimensional ℝ E]

private def vertexCases (u v : V) : Prop :=
  u = v ∨ u = 0 ∨
    (u ∈ secondOrderCone E ∧ v - u ∈ secondOrderCone E) ∨
    ∃ w : E, ‖w‖ = 1 ∧
      ((∃ t ∈ Set.Icc (0 : ℝ) 1, u = socProjectionMixedDeriv w t v) ∨
       ((∃ a : ℝ, 0 ≤ a ∧ v - u = a • socFrameMin w) ∧ 0 ≤ ⟪u, socFrameMin w⟫) ∨
       ((∃ a : ℝ, 0 ≤ a ∧ u = a • socFrameMax w) ∧ 0 ≤ ⟪v - u, socFrameMax w⟫))

private theorem isClosed_vertexCases :
    IsClosed {p : V × V | vertexCases p.1 p.2} := by
  unfold vertexCases
  simp only [Set.ofPred_or, Set.ofPred_and]
  refine (isClosed_eq continuous_fst continuous_snd).union
    ((isClosed_eq continuous_fst continuous_const).union (IsClosed.union ?_ ?_))
  · exact ((secondOrderCone E).isClosed.preimage continuous_fst).inter
      ((secondOrderCone E).isClosed.preimage (continuous_snd.sub continuous_fst))
  · have hs : IsCompact {w : E | ‖w‖ = 1} := by
      simpa [Metric.sphere] using isCompact_sphere (0 : E) 1
    apply isClosed_exists_mem hs
    rw [Set.ofPred_or, Set.ofPred_or]
    refine IsClosed.union ?_ (IsClosed.union ?_ ?_)
    · apply isClosed_exists_mem isCompact_Icc
      apply isClosed_eq
      · fun_prop
      · unfold socProjectionMixedDeriv socFrameMax
        fun_prop
    · refine isClosed_frame_test (by fun_prop) ?_ (by fun_prop) (by simp [socFrameMin])
      unfold socFrameMin
      fun_prop
    · refine isClosed_frame_test (by fun_prop) ?_ (by fun_prop) (by simp [socFrameMax])
      unfold socFrameMax
      fun_prop

private theorem vertexCases_of_regular {z u v : V}
    (h : u ∈ socProjectionRegularCoderivative z v) : vertexCases u v := by
  unfold vertexCases
  by_cases hp : ‖z.snd‖ < z.fst
  · exact Or.inl ((mem_socProjectionRegularCoderivative_interior hp u v).mp h)
  right
  by_cases hn : z.fst < -‖z.snd‖
  · exact Or.inl ((mem_socProjectionRegularCoderivative_neg_interior hn u v).mp h)
  right
  by_cases hz : z.snd = 0
  · have hf : z.fst = 0 := by
      rw [hz, norm_zero] at hp hn
      linarith
    have he : z = 0 := WithLp.ofLp_injective 2 (Prod.ext hf hz)
    subst z
    exact Or.inl ((mem_socProjectionRegularCoderivative_zero u v).mp h)
  refine Or.inr ⟨normalize z.snd, norm_normalize hz, ?_⟩
  have hr := norm_pos_iff.mpr hz
  rcases (le_of_not_gt hp).eq_or_lt with he | hu
  · exact Or.inr (Or.inl ((mem_socProjectionRegularCoderivative_boundary he
      (by linarith) u v).mp h))
  rcases (le_of_not_gt hn).eq_or_lt with he | hl
  · exact Or.inr (Or.inr ((mem_socProjectionRegularCoderivative_neg_boundary he.symm
      (by linarith) u v).mp h))
  refine Or.inl ⟨_, ⟨?_, ?_⟩, (mem_socProjectionRegularCoderivative_middle hl hu u v).mp h⟩
  · exact div_nonneg (by linarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    linarith

private theorem limiting_zero_of_ray (z : V) {u v : V}
    (h : ∀ r : ℝ, 0 < r → u ∈ socProjectionRegularCoderivative (r • z) v) :
    u ∈ socProjectionLimitingCoderivative 0 v := by
  obtain ⟨r, -, hr, hr0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  rw [mem_socProjectionLimitingCoderivative_iff]
  refine ⟨fun n => r n • z, fun _ => u, fun _ => v, ?_, tendsto_const_nhds,
    tendsto_const_nhds, fun n => h _ (hr n)⟩
  simpa using hr0.smul_const z

/-- Approach even the endpoint weights through inputs with opposite spectral signs. -/
private theorem limiting_zero_mixed {w : E} (hw : ‖w‖ = 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : V) :
    socProjectionMixedDeriv w t v ∈ socProjectionLimitingCoderivative 0 v := by
  rw [← closure_Ioo zero_ne_one, mem_closure_iff_seq_limit] at ht
  obtain ⟨s, hs, hst⟩ := ht
  obtain ⟨r, -, hr, hr0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let z (n : ℕ) : V := r n • WithLp.toLp 2 (2 * s n - 1, w)
  rw [mem_socProjectionLimitingCoderivative_iff]
  refine ⟨z, fun n => socProjectionMixedDeriv w (s n) v, fun _ => v, ?_, ?_,
    tendsto_const_nhds, ?_⟩
  · have hc : Continuous fun a : ℝ => WithLp.toLp 2 (2 * a - 1, w) := by fun_prop
    simpa only [z, Function.comp_apply, zero_smul] using hr0.smul ((hc.tendsto t).comp hst)
  · have hc : Continuous fun a : ℝ => socProjectionMixedDeriv w a v := by
      unfold socProjectionMixedDeriv
      fun_prop
    exact (hc.tendsto t).comp hst
  · intro n
    have hf : (z n).fst = r n * (2 * s n - 1) := rfl
    have hn : ‖(z n).snd‖ = r n := by
      change ‖r n • w‖ = r n
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr n), hw, mul_one]
    have hw' : normalize (z n).snd = w :=
      (normalize_smul_of_pos (hr n) w).trans (normalize_eq_self_of_norm_eq_one hw)
    have hl : -‖(z n).snd‖ < (z n).fst := by
      rw [hn, hf]
      nlinarith [mul_pos (hr n) (hs n).1]
    have hu : (z n).fst < ‖(z n).snd‖ := by
      rw [hn, hf]
      nlinarith [mul_lt_mul_of_pos_left (hs n).2 (hr n)]
    rw [mem_socProjectionRegularCoderivative_middle hl hu, hw', hf, hn]
    apply congrArg fun t => socProjectionMixedDeriv w t v
    rw [eq_div_iff (mul_pos zero_lt_two (hr n)).ne']
    ring

/-- Outrata and Sun (2008), Theorem 4, with the two segments written as the
ray conditions of (2.10). This is an exact union, not its convex hull.
The first, second and mixed cases give the limiting Jacobians applied to `v`. -/
theorem mem_socProjectionLimitingCoderivative_zero (u v : V) :
    u ∈ socProjectionLimitingCoderivative 0 v ↔
      u = v ∨ u = 0 ∨
        (u ∈ secondOrderCone E ∧ v - u ∈ secondOrderCone E) ∨
        ∃ w : E, ‖w‖ = 1 ∧
          ((∃ t ∈ Set.Icc (0 : ℝ) 1, u = socProjectionMixedDeriv w t v) ∨
           ((∃ a : ℝ, 0 ≤ a ∧ v - u = a • socFrameMin w) ∧ 0 ≤ ⟪u, socFrameMin w⟫) ∨
           ((∃ a : ℝ, 0 ≤ a ∧ u = a • socFrameMax w) ∧ 0 ≤ ⟪v - u, socFrameMax w⟫)) := by
  constructor
  · rw [mem_socProjectionLimitingCoderivative_iff]
    rintro ⟨a, b, c, -, hb, hc, h⟩
    exact isClosed_vertexCases.mem_of_tendsto (hb.prodMk_nhds hc)
      (Eventually.of_forall fun n => vertexCases_of_regular (h n))
  · rintro (rfl | rfl | h | ⟨w, hw, (⟨t, ht, rfl⟩ | h | h)⟩)
    · apply limiting_zero_of_ray (WithLp.toLp 2 (1, (0 : E)))
      intro r hr
      rw [mem_socProjectionRegularCoderivative_interior]
      simp [hr]
    · apply limiting_zero_of_ray (WithLp.toLp 2 (-1, (0 : E)))
      intro r hr
      rw [mem_socProjectionRegularCoderivative_neg_interior]
      simp [hr]
    · apply limiting_zero_of_ray (0 : V)
      intro r _
      rwa [smul_zero, mem_socProjectionRegularCoderivative_zero]
    · exact limiting_zero_mixed hw ht v
    · apply limiting_zero_of_ray (WithLp.toLp 2 (1, w))
      intro r hr
      rw [mem_socProjectionRegularCoderivative_boundary]
      · rwa [WithLp.smul_snd, WithLp.toLp_snd, normalize_smul_of_pos hr,
          normalize_eq_self_of_norm_eq_one hw]
      · simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hw]
      · simp [hr]
    · apply limiting_zero_of_ray (WithLp.toLp 2 (-1, w))
      intro r hr
      rw [mem_socProjectionRegularCoderivative_neg_boundary]
      · rwa [WithLp.smul_snd, WithLp.toLp_snd, normalize_smul_of_pos hr,
          normalize_eq_self_of_norm_eq_one hw]
      · simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hw]
      · simp [hr]

end Optimlib
