import Optimlib

set_option autoImplicit false

open Function Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.NesterovSmoothing

private theorem singleton_data {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (u : K) : IsSmoothingData (convexIndicator {u}) (fun _ => 0) 1 0 := by
  refine ⟨by simp, convex_realEpigraph_convexIndicator (convex_singleton u), ?_,
    by simp, continuousOn_const, ?_, one_pos, by simp⟩
  · rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
    exact isClosed_singleton.prod isClosed_Ici
  · rw [effectiveDomain_convexIndicator, strongConvexOn_iff_convex]
    refine (convexOn_const (0 - 1 / 2 * ‖u‖ ^ 2 : ℝ) (convex_singleton u)).congr ?_
    rintro x (rfl : x = u)
    rfl

theorem zero_map_singleton (x : ℝ) :
    let ψ := convexIndicator {(2 : ℝ)}
    let φ := regularizedPenalty ψ (fun _ => 0) 1
    let A : ℝ →L[ℝ] ℝ := 0
    conjugateObjective φ A x = conjugateObjective ψ A x ∧
      conjugateObjective ψ A x = 0 ∧ LipschitzWith 0 (gradient (conjugateObjective φ A)) := by
  intro ψ φ A
  have h := singleton_data (2 : ℝ)
  obtain ⟨hl, hu⟩ := h.sandwich A one_pos x
  refine ⟨le_antisymm hl (by simpa using hu), ?_, ?_⟩
  · simp [conjugateObjective, ψ, A, fenchelConjugate_convexIndicator, supportFunction]
  · have hs := h.isStronglyConvex_regularizedPenalty one_pos
    simpa [A] using hs.lipschitzWith_gradient_conjugateObjective (h.proper_regularizedPenalty 1)
      (h.lowerSemicontinuous_regularizedPenalty 1) (mul_pos one_pos h.pos) A

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem nonsymmetric_adjoint (x : Plane) :
    let u : Plane := !₂[1, 0]
    let v : Plane := !₂[0, 1]
    let A := InnerProductSpace.rankOne ℝ u v
    let φ := regularizedPenalty (convexIndicator {u}) (fun _ => 0) 1
    gradient (fun z => (fenchelConjugate φ z).toReal) (A x) = u ∧
      gradient (conjugateObjective φ A) x = v ∧ gradient (conjugateObjective φ A) x ≠ A u := by
  intro u v A φ
  have h := singleton_data u
  have hp := h.proper_regularizedPenalty 1
  have hl := h.lowerSemicontinuous_regularizedPenalty 1
  have hs := h.isStronglyConvex_regularizedPenalty one_pos
  have hμ := mul_pos one_pos h.pos
  have hu : gradient (fun z => (fenchelConjugate φ z).toReal) (A x) = u := by
    symm
    rw [← hs.isMaxOn_iff_eq_gradient_fenchelConjugate hp hl hμ, isMaxOn_univ_iff]
    intro y
    by_cases hy : y = u
    · rw [hy]
    simp [regularizedPenalty, hy]
  have hg : gradient (conjugateObjective φ A) x = v := by
    rw [(hs.hasGradientAt_conjugateObjective hp hl hμ A x).gradient, hu]
    have hu' : ⟪u, u⟫ = 1 := by
      rw [PiLp.inner_apply]
      norm_num [u, Fin.sum_univ_two, Real.inner_apply]
    rw [InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply, hu', one_smul]
  refine ⟨hu, hg, ?_⟩
  rw [hg]
  intro he
  have := congrArg (fun z : Plane => z 1) he
  norm_num [A, InnerProductSpace.rankOne_apply, u, v] at this

theorem unbounded_smoothing_error (M : ℝ) :
    let d : ℝ → ℝ := fun u => u ^ 2 / 2
    let ψ := fun u => (d u : EReal)
    let A := ContinuousLinearMap.id ℝ ℝ
    ∃ x, M < |x| ∧
      M < conjugateObjective ψ A x - conjugateObjective (regularizedPenalty ψ d 1) A x := by
  intro d ψ A
  have hψ : ψ = fun u => ↑(‖u‖ ^ 2 / 2 : ℝ) := by simp [ψ, d, Real.norm_eq_abs]
  have hφ : regularizedPenalty ψ d 1 = fun u => ↑(‖u‖ ^ 2 : ℝ) := by
    funext u
    simp only [regularizedPenalty, ψ, d, one_mul, ← EReal.coe_add, Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  refine ⟨2 * (|M| + 1), ?_, ?_⟩
  · linarith [le_abs_self M, le_abs_self (2 * (|M| + 1)), abs_nonneg M]
  unfold conjugateObjective
  rw [hφ, hψ, fenchelConjugate_normSq, fenchelConjugate_halfNormSq]
  simp only [EReal.toReal_coe, A, ContinuousLinearMap.id_apply, Real.norm_eq_abs, sq_abs]
  nlinarith [le_abs_self M, abs_nonneg M, sq_nonneg |M|]

private abbrev Interval := ↥(Icc (0 : ℝ) 1)

private theorem interval_data : IsSmoothingData (convexIndicator (Icc (0 : ℝ) 1))
    (fun u => u ^ 2 / 2) 1 (1 / 2) := by
  refine ⟨by simp, convex_realEpigraph_convexIndicator (convex_Icc _ _), ?_,
    by rw [effectiveDomain_convexIndicator]; exact isCompact_Icc, by fun_prop, ?_, one_pos, ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
    exact isClosed_Icc.prod isClosed_Ici
  · rw [effectiveDomain_convexIndicator, strongConvexOn_iff_convex]
    simpa [Real.norm_eq_abs, div_eq_inv_mul] using
      convexOn_const (0 : ℝ) (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1)
  · rw [effectiveDomain_convexIndicator]
    rintro u ⟨hu, hu'⟩
    exact ⟨by positivity, by nlinarith⟩

theorem danskin_cross_check (x : ℝ) :
    let φ := regularizedPenalty (convexIndicator (Icc (0 : ℝ) 1)) (fun u => u ^ 2 / 2) 1
    let A := ContinuousLinearMap.id ℝ ℝ
    let F := conjugateObjective φ A
    let f := fun (a : Interval) (y : ℝ) => a.val * y - a.val ^ 2 / 2
    F = (fun y => ⨆ a, f a y) ∧
      ∃! a : Interval, IsMaxOn (fun u => (⟪x, u⟫ : EReal) - φ u) univ a.val ∧
        HasGradientAt (fun y => ⨆ b, f b y) a.val x ∧ HasGradientAt F a.val x := by
  intro φ A F f
  let : Nonempty Interval := ⟨⟨0, by norm_num⟩⟩
  have h := interval_data
  have hp := h.proper_regularizedPenalty 1
  have hl := h.lowerSemicontinuous_regularizedPenalty 1
  have hs := h.isStronglyConvex_regularizedPenalty one_pos
  have hμ := mul_pos one_pos h.pos
  have hf : Continuous (uncurry f) := by unfold uncurry f; fun_prop
  have he (y : ℝ) (a : Interval) : (⟪y, a.val⟫ : EReal) - φ a.val = ↑(f a y) := by
    simp only [φ, f, regularizedPenalty, Real.inner_apply, convexIndicator_of_mem a.property,
      zero_add, one_mul, EReal.coe_sub, mul_comm y]
  have hsup (y : ℝ) : fenchelConjugate φ y = ↑(⨆ a, f a y) := by
    have hb := (isCompact_range (hf.uncurry_right y)).bddAbove
    refine le_antisymm (iSup_le fun u => ?_) ?_
    · by_cases hu : u ∈ Icc (0 : ℝ) 1
      · exact (he y ⟨u, hu⟩).le.trans (EReal.coe_le_coe (le_ciSup hb _))
      simp only [φ, regularizedPenalty, convexIndicator_of_notMem hu, EReal.top_add_coe,
        EReal.sub_top, bot_le]
    obtain ⟨a, ha⟩ := exists_eq_ciSup_of_compact (hf.uncurry_right y)
    rw [← ha, ← he]
    exact inner_sub_le_fenchelConjugate _ _ _
  refine ⟨by funext y; exact congrArg EReal.toReal (hsup y) |>.trans (EReal.toReal_coe _), ?_⟩
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_compact (hf.uncurry_right x)
  have hmax (b : Interval) (hb : f b x = ⨆ c, f c x) :
      IsMaxOn (fun u => (⟪x, u⟫ : EReal) - φ u) univ b.val := by
    rw [isMaxOn_univ_iff, ← iSup_le_iff, he, hb, ← hsup]
    exact le_rfl
  have hiff := hs.isMaxOn_iff_eq_gradient_fenchelConjugate hp hl hμ x
  have hu (b : Interval) (hb : IsMaxOn (fun u => (⟪x, u⟫ : EReal) - φ u) univ b.val) : b = a :=
    Subtype.ext (((hiff _).mp hb).trans ((hiff _).mp (hmax a ha)).symm)
  refine ⟨a, ⟨hmax a ha, ?_, ?_⟩, fun b hb => hu b hb.1⟩
  · let g := fun (b : Interval) (_ : ℝ) => b.val
    have hc (b : Interval) : ConvexOn ℝ univ (f b) := by
      simpa only [f, sub_eq_add_neg] using!
        ((LinearMap.mul ℝ ℝ b.val).convexOn convex_univ).add_const (-(b.val ^ 2 / 2))
    have hd (b : Interval) (y : ℝ) : HasGradientAt (f b) (g b y) y := by
      simpa [f, g] using
        (((hasDerivAt_id' y).const_mul b.val).sub_const (b.val ^ 2 / 2)).hasGradientAt
    exact hasGradientAt_ciSup_of_unique hc hd hf (continuous_subtypeVal.comp continuous_fst)
      (a := a) (fun b hb => hu b (hmax b hb))
  · rw [(hiff _).mp (hmax a ha)]
    simpa only [A, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using!
      hs.hasGradientAt_conjugateObjective hp hl hμ A x

end Optimlib.Examples.NesterovSmoothing

#print axioms Optimlib.regularizedPenalty
#print axioms Optimlib.effectiveDomain_regularizedPenalty
#print axioms Optimlib.conjugateObjective
#print axioms Optimlib.convexOn_conjugateObjective
#print axioms Optimlib.IsStronglyConvex.hasGradientAt_conjugateObjective
#print axioms Optimlib.IsStronglyConvex.lipschitzWith_gradient_conjugateObjective
#print axioms Optimlib.IsSmoothingData
#print axioms Optimlib.IsSmoothingData.proper_regularizedPenalty
#print axioms Optimlib.IsSmoothingData.lowerSemicontinuous_regularizedPenalty
#print axioms Optimlib.IsSmoothingData.isStronglyConvex_regularizedPenalty
#print axioms Optimlib.IsSmoothingData.domain_regularizedConjugate
#print axioms Optimlib.IsSmoothingData.hasGradientAt_of_eq
#print axioms Optimlib.IsSmoothingData.domain_conjugate
#print axioms Optimlib.IsSmoothingData.sandwich
#print axioms Optimlib.Examples.NesterovSmoothing.zero_map_singleton
#print axioms Optimlib.Examples.NesterovSmoothing.nonsymmetric_adjoint
#print axioms Optimlib.Examples.NesterovSmoothing.unbounded_smoothing_error
#print axioms Optimlib.Examples.NesterovSmoothing.danskin_cross_check
