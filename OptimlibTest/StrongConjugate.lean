import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.StrongConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {t : ℝ}

theorem scaled_square_gradient (ht : 0 < t) (u : H) :
    let f : H → EReal := fun x => ↑(t / 2 * ‖x‖ ^ 2 : ℝ)
    gradient (fun v => (fenchelConjugate f v).toReal) u = t⁻¹ • u := by
  intro f
  have hf : IsProperFunction f := isProperFunction_coe _
  have hl : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp (show Continuous (fun x : H => t / 2 * ‖x‖ ^ 2) by
      fun_prop)).lowerSemicontinuous
  have hs : IsStronglyConvex f t := by
    rw [isStronglyConvex_coe_iff, strongConvexOn_iff_convex]
    simpa only [sub_self] using (convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := H)))
  symm
  rw [← hs.isMaxOn_iff_eq_gradient_fenchelConjugate hf hl ht,
    isMaxOn_inner_sub_iff_mem_convexSubdiff hf, mem_convexSubdiff_coe_iff]
  intro y
  have h := mul_nonneg ht.le (sq_nonneg ‖t⁻¹ • u - y‖)
  rw [norm_sub_sq_real] at h
  have he : ⟪u, y - t⁻¹ • u⟫ = t * ⟪t⁻¹ • u, y - t⁻¹ • u⟫ := by
    rw [← real_inner_smul_left, smul_inv_smul₀ ht.ne']
  rw [he, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith only [h]

theorem constrained_square {C : Set H} (hne : C.Nonempty) (hcl : IsClosed C) (hc : Convex ℝ C)
    (ht : 0 < t) :
    let f := fun x => convexIndicator C x + ↑(t / 2 * ‖x‖ ^ 2 : ℝ)
    let g := fun u => (fenchelConjugate f u).toReal
    Differentiable ℝ g ∧ LipschitzWith (t⁻¹).toNNReal (gradient g) ∧
      ∀ u, gradient g u ∈ minimizers (halfSquaredDist (t⁻¹ • u)) C := by
  intro f g
  have hf : IsProperFunction f := by
    obtain ⟨z, hz⟩ := hne
    refine ⟨fun x => ?_, z, ?_⟩
    · by_cases hx : x ∈ C <;> simp [f, hx, -EReal.coe_mul]
    · simp [mem_effectiveDomain, f, hz, -EReal.coe_mul]
  have hs : IsStronglyConvex f t := by
    simpa only [IsStronglyConvex, f, EReal.add_sub_cancel_right] using
      convex_realEpigraph_convexIndicator hc
  have hl : LowerSemicontinuous f := by
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph]
    have he : realEpigraph f = Prod.fst ⁻¹' C ∩ {p : H × ℝ | t / 2 * ‖p.1‖ ^ 2 ≤ p.2} := by
      ext p
      by_cases hp : p.1 ∈ C <;> simp [mem_realEpigraph, f, hp, -EReal.coe_mul]
    rw [he]
    exact (hcl.preimage continuous_fst).inter (isClosed_le (by fun_prop) continuous_snd)
  obtain ⟨_, hd, hL⟩ := (isStronglyConvex_iff_fenchelConjugate_smooth hf
    (hs.convex_realEpigraph hf ht.le) hl ht).mp hs
  refine ⟨hd, hL, fun u => ?_⟩
  let p := gradient g u
  have hp := (hs.isMaxOn_iff_eq_gradient_fenchelConjugate hf hl ht u p).mpr rfl
  have hu := (isMaxOn_inner_sub_iff_mem_convexSubdiff hf u p).mp hp
  have hpc : p ∈ C := by
    by_contra h
    exact hu.1 (by simp only [f, convexIndicator_of_notMem h, EReal.top_add_coe])
  refine mem_minimizers_iff.mpr ⟨hpc, isMinOn_iff.mpr fun y hy => ?_⟩
  have h := hu.2.2 y
  simp only [f, convexIndicator_of_mem hpc, convexIndicator_of_mem hy, zero_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_right] at h
  change halfSquaredDist (t⁻¹ • u) p ≤ halfSquaredDist (t⁻¹ • u) y
  rw [halfSquaredDist, halfSquaredDist, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm u p, real_inner_comm u y]
  apply le_of_mul_le_mul_left _ ht
  field_simp
  linarith

theorem closed_ray_boundary (ht : 0 < t) {u : ℝ} (hu : u ≤ 0) :
    let f := fun x : ℝ => convexIndicator (Ici 0) x + ↑(t / 2 * ‖x‖ ^ 2 : ℝ)
    gradient (fun v => (fenchelConjugate f v).toReal) u = 0 := by
  intro f
  have hc := convex_Ici (𝕜 := ℝ) (0 : ℝ)
  apply (existsUnique_nearestPoint nonempty_Ici isClosed_Ici hc (t⁻¹ • u)).unique
    ((constrained_square nonempty_Ici isClosed_Ici hc ht).2.2 u)
  refine (mem_minimizers_halfSquaredDist_iff hc _ _).mpr ⟨self_mem_Ici, fun y hy => ?_⟩
  rw [Real.inner_apply, sub_zero, zero_sub, smul_eq_mul]
  exact mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht).le hu)) hy

theorem moreauEnvelope_conjugate_strong {f : H → EReal} (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) (ht : 0 < t) :
    IsStronglyConvex (fenchelConjugate (moreauEnvelopeValue f t)) t := by
  have he : moreauEnvelopeValue f t = fun x => (moreauEnvelope f t x : EReal) :=
    funext fun x => (coe_moreauEnvelope hf hc hl ht x).symm
  rw [he]
  let g := fun x => (moreauEnvelope f t x : EReal)
  have hg : IsProperFunction g := isProperFunction_coe _
  have hgc : Convex ℝ (realEpigraph g) :=
    convex_realEpigraph_coe_iff.mpr (convexOn_moreauEnvelope hf hc hl ht)
  have hd : Differentiable ℝ (moreauEnvelope f t) :=
    fun x => (hasGradientAt_moreauEnvelope hf hc hl ht x).differentiableAt
  have hgl : LowerSemicontinuous g :=
    (continuous_coe_real_ereal.comp hd.continuous).lowerSemicontinuous
  apply (isStronglyConvex_iff_fenchelConjugate_smooth (hg.fenchelConjugate hgc hgl)
    (convex_realEpigraph_fenchelConjugate g) (lowerSemicontinuous_fenchelConjugate g) ht).mpr
  rw [fenchelMoreau hg hgc hgl]
  simp only [g, effectiveDomain_coe, EReal.toReal_coe]
  exact ⟨trivial, hd, lipschitzWith_gradient_moreauEnvelope hf hc hl ht⟩

theorem zero_modulus_not_finite :
    let f := fun _ : ℝ => (0 : EReal)
    IsStronglyConvex f 0 ∧ ¬ IsStronglyConvex f 1 ∧ fenchelConjugate f 1 = ⊤ := by
  intro f
  have hf : IsProperFunction f := ⟨by simp [f], 0, by simp [mem_effectiveDomain, f]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [isStronglyConvex_iff_strongConvexOn hf, strongConvexOn_zero]
    have he : effectiveDomain f = univ := by ext; simp [mem_effectiveDomain, f]
    rw [he]
    exact convexOn_const _ convex_univ
  · intro hs
    have hu : (0 : ℝ) ∈ convexSubdiff f 0 := by simp [mem_convexSubdiff, f]
    have h := hs.quadratic_support hf hu (y := 1) (by simp [mem_effectiveDomain, f])
    norm_num [f] at h
  · rw [EReal.eq_top_iff_forall_lt]
    intro r
    refine lt_of_lt_of_le ?_ (inner_sub_le_fenchelConjugate f (r + 1) 1)
    simp [f, -EReal.coe_add]

end Optimlib.Examples.StrongConjugate

#print axioms Optimlib.IsStronglyConvex
#print axioms Optimlib.isStronglyConvex_iff_strongConvexOn
#print axioms Optimlib.isStronglyConvex_coe_iff
#print axioms Optimlib.IsStronglyConvex.convex_realEpigraph
#print axioms Optimlib.IsStronglyConvex.quadratic_support
#print axioms Optimlib.IsStronglyConvex.exists_mem_convexSubdiff
#print axioms Optimlib.isStronglyConvex_iff_quadratic_support
#print axioms Optimlib.isStronglyConvex_iff_convexSubdiff_strongMonotone
#print axioms Optimlib.isMaxOn_inner_sub_iff_mem_convexSubdiff
#print axioms Optimlib.isStronglyConvex_iff_fenchelConjugate_smooth
#print axioms Optimlib.IsStronglyConvex.isMaxOn_iff_eq_gradient_fenchelConjugate
#print axioms Optimlib.Examples.StrongConjugate.scaled_square_gradient
#print axioms Optimlib.Examples.StrongConjugate.constrained_square
#print axioms Optimlib.Examples.StrongConjugate.closed_ray_boundary
#print axioms Optimlib.Examples.StrongConjugate.moreauEnvelope_conjugate_strong
#print axioms Optimlib.Examples.StrongConjugate.zero_modulus_not_finite
