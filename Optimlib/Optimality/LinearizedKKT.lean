module

public import Optimlib.Variational.ConvexNormal
public import Optimlib.Algorithm.EqualityConstrainedNewton
import Optimlib.Variational.StrongVI

@[expose] public section

set_option autoImplicit false

open Metric Set
open scoped NNReal RealInnerProductSpace

namespace Optimlib

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {A : E →L[ℝ] F} {H : E →L[ℝ] E} {C : Set F} {D : Set E}

private theorem uniform_curvature {L : Submodule ℝ E}
    (hp : ∀ d ∈ L, d ≠ 0 → 0 < ⟪H d, d⟫) :
    ∃ m : ℝ, 0 < m ∧ ∀ d ∈ L, m * ‖d‖ ^ 2 ≤ ⟪H d, d⟫ := by
  by_cases hne : (sphere (0 : E) 1 ∩ (L : Set E)).Nonempty
  · have hc : Continuous (fun d => ⟪H d, d⟫) := H.continuous.inner continuous_id
    obtain ⟨u, hu, hm⟩ := ((isCompact_sphere _ _).inter_right
      L.isClosed_of_finiteDimensional).exists_isMinOn hne hc.continuousOn
    refine ⟨_, hp u hu.2 (ne_zero_of_mem_sphere one_ne_zero ⟨u, hu.1⟩), fun d hd => ?_⟩
    by_cases hz : d = 0
    · simp [hz]
    have h := isMinOn_iff.mp hm (‖d‖⁻¹ • d)
      ⟨mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hz), L.smul_mem _ hd⟩
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv, ← sq,
      le_inv_mul_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz)), mul_comm] at h
    exact h
  · refine ⟨1, one_pos, fun d hd => ?_⟩
    by_cases hz : d = 0
    · simp [hz]
    exact (hne ⟨_, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hz),
      L.smul_mem _ hd⟩).elim

private theorem linear_vi_selector (hne : D.Nonempty) (hc : Convex ℝ D) (hcl : IsClosed D)
    {L : Submodule ℝ E} (hsub : ∀ x ∈ D, ∀ y ∈ D, x - y ∈ L)
    (hp : ∀ d ∈ L, d ≠ 0 → 0 < ⟪H d, d⟫) :
    ∃ S : E → E, ∃ K, LipschitzWith K S ∧
      ∀ a y, IsVISolution D (fun v => H v - a) y ↔ y = S a := by
  obtain ⟨m, hm, hbound⟩ := uniform_curvature hp
  have hsol (a : E) : ∃! y, IsVISolution D (fun v => H v - a) y := by
    refine existsUnique_viSolution_of_stronglyMonotone hne hcl hc ?_
      (H.lipschitzWith.sub (LipschitzWith.const a)).lipschitzOnWith hm
    intro x hx y hy
    rw [sub_sub_sub_cancel_right, ← map_sub]
    exact hbound _ (hsub x hx y hy)
  let S := fun a => (hsol a).choose
  have hs (a : E) : IsVISolution D (fun v => H v - a) (S a) := (hsol a).choose_spec.left
  refine ⟨S, ⟨m⁻¹, by positivity⟩, LipschitzWith.of_dist_le_mul ?_, fun a y =>
    ⟨fun h => (hsol a).unique h (hs a), fun h => h.symm ▸ hs a⟩⟩
  intro a b
  rw [dist_eq_norm, dist_eq_norm]
  change ‖S a - S b‖ ≤ m⁻¹ * ‖a - b‖
  by_cases he : S a = S b
  · rw [he, sub_self, norm_zero]; positivity
  have ha := (hs a).2 _ (hs b).1
  have hb := (hs b).2 _ (hs a).1
  rw [← neg_sub (S a), inner_neg_right] at ha
  have hu := hbound _ (hsub _ (hs a).1 _ (hs b).1)
  have hle : ⟪a - b, S a - S b⟫ ≤ ‖a - b‖ * ‖S a - S b‖ :=
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_inner_le_norm _ _)
  rw [le_inv_mul_iff₀ hm]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr he))
  rw [map_sub, inner_sub_left] at hu
  rw [inner_sub_left] at ha hb hle
  linarith only [ha, hb, hu, hle]

def LinearizedKKT (A : E →L[ℝ] F) (H : E →L[ℝ] E) (C : Set F) (r z : E × F) : Prop :=
  H z.1 + A.adjoint z.2 = r.1 ∧ z.2 ∈ regularNormalConeAt C (A z.1 - r.2)

private theorem linearizedKKT_iff_vi (hc : Convex ℝ C) {R : F →L[ℝ] E}
    (hR : ∀ b, A (R b) = b) (r z : E × F) :
    LinearizedKKT A H C r z ↔
      IsVISolution (A ⁻¹' C) (fun v => H v - (r.1 - H (R r.2))) (z.1 - R r.2) ∧
        z.2 = R.adjoint (r.1 - H z.1) := by
  have he : H (z.1 - R r.2) - (r.1 - H (R r.2)) = -(r.1 - H z.1) := by
    rw [map_sub, sub_sub_sub_cancel_right, neg_sub]
  have hz : A (z.1 - R r.2) = A z.1 - r.2 := by rw [map_sub, hR]
  rw [LinearizedKKT, mem_regularNormalConeAt_iff_of_convex hc, IsVISolution,
    Set.mem_preimage, he, hz]
  constructor
  · rintro ⟨hs, hy, hn⟩
    have hw : r.1 - H z.1 = A.adjoint z.2 := by rw [← hs, add_sub_cancel_left]
    rw [hw]
    refine ⟨⟨hy, fun y h => ?_⟩, ?_⟩
    · rw [inner_neg_left, neg_nonneg, A.adjoint_inner_left, map_sub, hz]
      exact hn _ h
    · apply ext_inner_right ℝ
      intro b
      rw [R.adjoint_inner_left, A.adjoint_inner_left, hR]
  · rintro ⟨⟨hy, hv⟩, hw⟩
    have hdir (v : E) (h : A z.1 - r.2 + A v ∈ C) : ⟪r.1 - H z.1, v⟫ ≤ 0 := by
      have hvi := hv (z.1 - R r.2 + v) (by rw [Set.mem_preimage, map_add, hz]; exact h)
      rwa [add_sub_cancel_left, inner_neg_left, neg_nonneg] at hvi
    have hker (v : E) (h : A v = 0) : ⟪r.1 - H z.1, v⟫ = 0 := by
      refine le_antisymm (hdir _ (by rwa [h, add_zero])) ?_
      simpa using hdir (-v) (by rwa [map_neg, h, neg_zero, add_zero])
    rw [hw]
    refine ⟨?_, hy, fun b hb => ?_⟩
    · apply ext_inner_right ℝ
      intro v
      rw [inner_add_left, A.adjoint_inner_left, R.adjoint_inner_left]
      have h := hker (v - R (A v)) (by rw [map_sub, hR, sub_self])
      rw [inner_sub_right, inner_sub_left] at h
      linarith
    · rw [R.adjoint_inner_left]
      exact hdir _ (by rwa [hR, add_sub_cancel])

theorem exists_lipschitz_linearizedKKT (hs : Function.Surjective A)
    (hc : Convex ℝ C) (hcl : IsClosed C) (h0 : (0 : F) ∈ C)
    {L : Submodule ℝ F} (hL : C ⊆ (L : Set F))
    (hp : ∀ d, A d ∈ L → d ≠ 0 → 0 < ⟪H d, d⟫) :
    ∃ S : E × F → E × F, ∃ K, LipschitzWith K S ∧
      ∀ r z, LinearizedKKT A H C r z ↔ z = S r := by
  obtain ⟨R, hr⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hR (b : F) : A (R b) = b := DFunLike.congr_fun hr b
  obtain ⟨T, K, ht, he⟩ := linear_vi_selector (D := A ⁻¹' C) (L := L.comap A.toLinearMap)
    ⟨0, by simpa using h0⟩ (hc.linear_preimage A.toLinearMap) (hcl.preimage A.continuous)
    (fun x hx y hy => (L.comap A.toLinearMap).sub_mem (hL hx) (hL hy)) hp
  let U := fun r : E × F => T (r.1 - H (R r.2)) + R r.2
  have hR' : LipschitzWith _ (fun r : E × F => R r.2) := R.lipschitzWith.comp LipschitzWith.prod_snd
  have hu : LipschitzWith _ U := (ht.comp
    (LipschitzWith.prod_fst.sub (H.lipschitzWith.comp hR'))).add hR'
  refine ⟨fun r => (U r, R.adjoint (r.1 - H (U r))), _, hu.prodMk
    (R.adjoint.lipschitzWith.comp (LipschitzWith.prod_fst.sub (H.lipschitzWith.comp hu))), fun r z => ?_⟩
  rw [linearizedKKT_iff_vi hc hR, he, sub_eq_iff_eq_add, Prod.ext_iff]
  exact and_congr_right fun hz => by dsimp [U] at *; rw [hz]

end Optimlib
