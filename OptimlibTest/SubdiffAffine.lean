import Optimlib

set_option autoImplicit false

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Optimlib.Examples.SubdiffAffine

theorem shifted_square :
    let f (x : ℝ) : EReal := ↑(x ^ 2)
    8 ∈ convexSubdiff (fun y => ((2 : ℝ) : EReal) * f (y + 3) +
      (↑(⟪(-4 : ℝ), y⟫ + 5) : EReal)) 0 := by
  intro f
  rw [convexSubdiff_add_affine, convexSubdiff_const_mul (by norm_num : (0 : ℝ) < 2),
    convexSubdiff_translate, zero_add]
  refine mem_add.mpr ⟨12, mem_smul_set.mpr ⟨6, ?_, by norm_num⟩, -4, mem_singleton_self _, by norm_num⟩
  apply mem_convexSubdiff_coe_iff.mpr
  intro y
  simp only [Real.inner_apply]
  nlinarith [sq_nonneg (y - 3)]

theorem zero_multiplier_fails :
    let f := convexIndicator ({0} : Set ℝ)
    0 ∈ convexSubdiff (fun y => ((0 : ℝ) : EReal) * f y) 1 ∧
      (0 : ℝ) • convexSubdiff f 1 = ∅ := by
  intro f
  have h : convexSubdiff f 1 = ∅ := by
    ext; simp [f, mem_convexSubdiff_convexIndicator_iff]
  simp [h, mem_convexSubdiff]

theorem reflected_ray_endpoint :
    let A := (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let g := convexIndicator (Ici (0 : ℝ))
    2 ∈ convexSubdiff (fun y => g (A y + 2)) 1 ∧
      (-2) ∉ convexSubdiff (fun y => g (A y + 2)) 1 := by
  intro A g
  have hm : A 1 + 2 = 0 := by norm_num [A]
  have hri : A 0 + 2 ∈ intrinsicInterior ℝ (effectiveDomain g) := by
    apply interior_subset_intrinsicInterior
    norm_num [g, interior_Ici]
  have hs := convexSubdiff_comp_affine_of_ri A 2
    (isProperFunction_convexIndicator_iff.mpr (nonempty_Ici (a := (0 : ℝ))))
    (convex_realEpigraph_convexIndicator (convex_Ici _))
    (x := 1) (by simp [hm]) ⟨0, hri⟩
  rw [hs, hm]
  have ha (u : ℝ) : A.adjoint u = -2 * u := by simp [A]
  constructor
  · refine ⟨-1, mem_convexSubdiff_convexIndicator_iff.mpr ⟨by simp, ?_⟩, by norm_num [ha]⟩
    intro y hy
    simpa [Real.inner_apply] using hy
  · rintro ⟨u, hu, he⟩
    have h := (mem_convexSubdiff_convexIndicator_iff.mp hu).2 1 (by simp)
    simp at h
    rw [ha] at he
    linarith

theorem boundary_optimality :
    let f (x : ℝ) : EReal := ↑x
    IsMinOn f (Ici 0) 0 ∧ 0 ∈ convexSubdiff f 0 + regularNormalConeAt (Ici 0) 0 ∧
      0 ∉ convexSubdiff f 0 ∧ -(gradient (id : ℝ → ℝ) 0) ∈ regularNormalConeAt (Ici 0) 0 := by
  intro f
  have hc : Convex ℝ (Ici (0 : ℝ)) := convex_Ici _
  have hmin : IsMinOn id (Ici (0 : ℝ)) 0 := fun _ hy => hy
  have hp : IsProperFunction f := isProperFunction_coe id
  have hf : Convex ℝ (realEpigraph f) := convex_realEpigraph_coe_iff.mpr (convexOn_id convex_univ)
  have hri : (1 : ℝ) ∈ intrinsicInterior ℝ (Ici 0) := by
    apply interior_subset_intrinsicInterior
    simp
  have hzero := (isMinOn_iff_zero_mem_convexSubdiff_add_regularNormalConeAt_of_ri hp hf hc
    (x := 0) (by simp) (EReal.coe_ne_top _) ⟨1, hri, interior_subset_intrinsicInterior
      (by simp [f, effectiveDomain])⟩).mp (fun _ hy => EReal.coe_le_coe hy)
  refine ⟨isMinOn_of_zero_mem_convexSubdiff_add_regularNormalConeAt hc hzero, hzero, ?_,
    (isMinOn_iff_neg_gradient_mem_regularNormalConeAt (convexOn_id hc) (by simp)
      differentiableAt_id).mp hmin⟩
  intro h
  have : (0 : ℝ) ≤ -1 := EReal.coe_le_coe_iff.mp (by
    simpa only [f, inner_zero_left, EReal.coe_zero, add_zero] using h.2.2 (-1))
  norm_num at this

noncomputable def jump (x : ℝ) : EReal := if x < 0 then ⊤ else if x = 0 then 1 else 0

private theorem jump_proper : IsProperFunction jump := by
  refine ⟨fun x => ?_, 0, by simp [mem_effectiveDomain, jump, ← EReal.coe_one]⟩
  unfold jump
  split_ifs <;> simp [← EReal.coe_one]

private theorem jump_convex : Convex ℝ (realEpigraph jump) := by
  have hd : effectiveDomain jump = Ici 0 := by
    ext x
    by_cases hx : x = 0 <;> simp [mem_effectiveDomain, jump, hx, ← EReal.coe_one]
  rw [convex_realEpigraph_iff_on_domain jump_proper, hd, convexOn_iff_pairwise_pos]
  refine ⟨convex_Ici _, fun x hx y hy hxy a b ha hb _ => ?_⟩
  have hpos : 0 < a * x + b * y := by
    rcases (show 0 ≤ x from hx).eq_or_lt with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hx)
        (mul_pos hb (lt_of_le_of_ne hy (by rwa [h])))
    · exact add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb.le hy)
  have hn (z : ℝ) (hz : 0 ≤ z) : 0 ≤ (jump z).toReal := by
    by_cases he : z = 0 <;> simp [jump, hz.not_gt, he]
  rw [smul_eq_mul, smul_eq_mul, show jump (a * x + b * y) = 0 by simp [jump, hpos.not_gt, hpos.ne'],
    EReal.toReal_zero]
  exact add_nonneg (mul_nonneg ha.le (hn x hx)) (mul_nonneg hb.le (hn y hy))

private theorem jump_no_slope : convexSubdiff jump 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro u hu
  have ht : Tendsto (fun t : ℝ => 1 + u * t) (𝓝[>] 0) (𝓝 (1 + u * 0)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousWithinAt
  have : 1 + u * 0 ≤ 0 := by
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h : 0 < y := hy
    have hs := hu.2.2 y
    rw [show jump 0 = 1 by simp [jump], show jump y = 0 by simp [jump, h.not_gt, h.ne'],
      sub_zero, Real.inner_apply, ← EReal.coe_one, ← EReal.coe_add, EReal.coe_nonpos] at hs
    exact hs
  norm_num at this

theorem unqualified_chain_and_optimality :
    let A : ℝ →L[ℝ] ℝ := 0
    IsProperFunction jump ∧ Convex ℝ (realEpigraph jump) ∧ (0 : ℝ) ∈ effectiveDomain jump ∧
      (0 : ℝ) ∉ intrinsicInterior ℝ (effectiveDomain jump) ∧
      A.adjoint '' convexSubdiff jump (A 0 + 0) ⊂ convexSubdiff (fun y => jump (A y + 0)) 0 ∧
      IsMinOn jump {0} 0 ∧ 0 ∉ convexSubdiff jump 0 + regularNormalConeAt {0} 0 := by
  intro A
  have hx : (0 : ℝ) ∈ effectiveDomain jump := by simp [mem_effectiveDomain, jump, ← EReal.coe_one]
  have hstrict : A.adjoint '' convexSubdiff jump (A 0 + 0) ⊂
      convexSubdiff (fun y => jump (A y + 0)) 0 := by
    refine ⟨adjoint_image_convexSubdiff_subset_comp_affine A 0 jump 0, fun hs => ?_⟩
    have h := hs (show 0 ∈ convexSubdiff (fun y => jump (A y + 0)) 0 by
      simp [A, mem_convexSubdiff, jump, ← EReal.coe_one])
    simp [jump_no_slope] at h
  refine ⟨jump_proper, jump_convex, hx, fun hi => ?_, hstrict, by simp [isMinOn_iff],
    by simp [jump_no_slope]⟩
  exact hstrict.ne (convexSubdiff_comp_affine_of_ri A 0 jump_proper jump_convex
    (by simpa using hx) ⟨0, by simpa using hi⟩).symm

end Optimlib.Examples.SubdiffAffine

#print axioms Optimlib.convexSubdiff_const_mul
#print axioms Optimlib.convexSubdiff_translate
#print axioms Optimlib.convexSubdiff_add_affine
#print axioms Optimlib.adjoint_image_convexSubdiff_subset_comp_affine
#print axioms Optimlib.convexSubdiff_comp_affine_of_ri
#print axioms Optimlib.isMinOn_of_zero_mem_convexSubdiff_add_regularNormalConeAt
#print axioms Optimlib.isMinOn_iff_zero_mem_convexSubdiff_add_regularNormalConeAt_of_ri
#print axioms Optimlib.Examples.SubdiffAffine.shifted_square
#print axioms Optimlib.Examples.SubdiffAffine.zero_multiplier_fails
#print axioms Optimlib.Examples.SubdiffAffine.reflected_ray_endpoint
#print axioms Optimlib.Examples.SubdiffAffine.boundary_optimality
#print axioms Optimlib.Examples.SubdiffAffine.unqualified_chain_and_optimality
