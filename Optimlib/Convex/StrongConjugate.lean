module

public import Optimlib.Convex.ConjugateClosed
public import Optimlib.Convex.Differentiability
public import Optimlib.Convex.Smoothness
public import Optimlib.Convex.StrongSubdiff

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Set

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → EReal} {μ : ℝ}

theorem isMaxOn_inner_sub_iff_mem_convexSubdiff (hf : IsProperFunction f) (u x : H) :
    IsMaxOn (fun y => (⟪u, y⟫ : EReal) - f y) univ x ↔ u ∈ convexSubdiff f x := by
  rw [isMaxOn_univ_iff, ← iSup_le_iff]
  change fenchelConjugate f u ≤ _ ↔ _
  by_cases hx : f x = ⊤
  · simp [hx, mem_convexSubdiff, hf.fenchelConjugate_ne_bot]
  rw [← fenchelYoung_eq_iff hf, le_antisymm_iff, and_iff_right (fenchelYoung hf x u),
    EReal.le_sub_iff_add_le (.inl (hf.ne_bot x)) (.inl hx), add_comm]

variable [FiniteDimensional ℝ H]

private theorem mem_subdiff_iff_gradient_eq (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f)
    (hdom : effectiveDomain (fenchelConjugate f) = univ)
    (hd : Differentiable ℝ (fun u => (fenchelConjugate f u).toReal)) (u x : H) :
    u ∈ convexSubdiff f x ↔ x = gradient (fun v => (fenchelConjugate f v).toReal) u := by
  have he := (hasGradientAt_iff_convexSubdiff_eq_singleton (hf.fenchelConjugate hc hl)
    (convex_realEpigraph_fenchelConjugate f) (x := u) (by simp [hdom])).mp (hd u).hasGradientAt
  rw [mem_convexSubdiff_iff_mem_convexSubdiff_conjugate hf hc hl, he, mem_singleton_iff]

theorem isStronglyConvex_iff_fenchelConjugate_smooth (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) (hμ : 0 < μ) :
    IsStronglyConvex f μ ↔ effectiveDomain (fenchelConjugate f) = univ ∧
      Differentiable ℝ (fun u => (fenchelConjugate f u).toReal) ∧
      LipschitzWith (μ⁻¹).toNNReal (gradient (fun u => (fenchelConjugate f u).toReal)) := by
  have hfc := hf.fenchelConjugate hc hl
  have hcc := convex_realEpigraph_fenchelConjugate f
  have hgrad (hdom : effectiveDomain (fenchelConjugate f) = univ)
      (hd : Differentiable ℝ (fun u => (fenchelConjugate f u).toReal)) :
      LipschitzWith (μ⁻¹).toNNReal (gradient (fun u => (fenchelConjugate f u).toReal)) ↔
        IsStronglyConvex f μ := by
    have hconv := (convex_realEpigraph_iff_on_domain hfc).mp hcc
    rw [hdom] at hconv
    rw [lipschitzWith_gradient_iff_cocoercive hconv hd (Real.toNNReal_pos.mpr (inv_pos.mpr hμ)),
      isStronglyConvex_iff_convexSubdiff_strongMonotone hf hc hl hμ.le]
    simp only [Real.coe_toNNReal _ (inv_pos.mpr hμ).le, le_inv_mul_iff₀ hμ,
      mem_subdiff_iff_gradient_eq hf hc hl hdom hd]
    constructor
    · rintro h _ _ u v rfl rfl
      rw [real_inner_comm]
      exact h u v
    · intro h u v
      rw [real_inner_comm]
      exact h _ _ u v rfl rfl
  refine ⟨fun hs => ?_, fun ⟨hdom, hd, hL⟩ => (hgrad hdom hd).mp hL⟩
  have he (u : H) : (convexSubdiff (fenchelConjugate f) u).Nonempty := by
    obtain ⟨x, hx⟩ := hs.exists_mem_convexSubdiff hf hl hμ u
    exact ⟨x, (mem_convexSubdiff_iff_mem_convexSubdiff_conjugate hf hc hl x u).mp hx⟩
  have hdom : effectiveDomain (fenchelConjugate f) = univ := by
    exact eq_univ_of_forall fun u => (he u).choose_spec.1
  have hm := (isStronglyConvex_iff_convexSubdiff_strongMonotone hf hc hl hμ.le).mp hs
  have hd : Differentiable ℝ (fun u => (fenchelConjugate f u).toReal) := by
    intro u
    obtain ⟨x, hx⟩ := he u
    apply (differentiableAt_iff_convexSubdiff_eq_singleton hfc hcc (by simp [hdom])).mpr
    refine ⟨x, eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => ?_⟩⟩
    have h := hm y x u u ((mem_convexSubdiff_iff_mem_convexSubdiff_conjugate hf hc hl y u).mpr hy)
      ((mem_convexSubdiff_iff_mem_convexSubdiff_conjugate hf hc hl x u).mpr hx)
    rw [sub_self, inner_zero_left] at h
    by_contra hne
    exact (mul_pos hμ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))).not_ge h
  exact ⟨hdom, hd, (hgrad hdom hd).mpr hs⟩

theorem IsStronglyConvex.isMaxOn_iff_eq_gradient_fenchelConjugate (hs : IsStronglyConvex f μ)
    (hf : IsProperFunction f) (hl : LowerSemicontinuous f) (hμ : 0 < μ) (u x : H) :
    IsMaxOn (fun y => (⟪u, y⟫ : EReal) - f y) univ x ↔
      x = gradient (fun v => (fenchelConjugate f v).toReal) u := by
  have hc := hs.convex_realEpigraph hf hμ.le
  obtain ⟨hdom, hd, _⟩ := (isStronglyConvex_iff_fenchelConjugate_smooth hf hc hl hμ).mp hs
  exact (isMaxOn_inner_sub_iff_mem_convexSubdiff hf u x).trans
    (mem_subdiff_iff_gradient_eq hf hc hl hdom hd u x)

end Optimlib
