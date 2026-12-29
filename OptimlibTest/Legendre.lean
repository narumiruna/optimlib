import Optimlib

set_option autoImplicit false

open Filter Set Topology

namespace Optimlib.Examples.Legendre

theorem quadratic (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (x : H) :
    let f := fun y : H => (↑(‖y‖ ^ 2 / 2 : ℝ) : EReal)
    IsLegendre f ∧ gradient (fun u => (fenchelConjugate f u).toReal) x = x ∧
      ContinuousOn (gradient (fun u => (fenchelConjugate f u).toReal)) univ := by
  intro f
  refine ⟨isLegendre_halfNormSq H, ?_, ?_⟩
  · simp only [f, fenchelConjugate_halfNormSq, EReal.toReal_coe, gradient_halfNormSq]
  · simpa only [f, fenchelConjugate_halfNormSq, effectiveDomain_coe, interior_univ] using
      (isLegendre_halfNormSq H).fenchelConjugate.continuousOn_gradient

private noncomputable def expDual := fenchelConjugate (fun x : ℝ => (Real.exp x : EReal))

private theorem expDual_domain : effectiveDomain expDual = Ici 0 := by
  ext y
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · simp [mem_effectiveDomain, expDual, fenchelConjugate_exp_of_neg hy, hy.not_ge]
  · simp [mem_effectiveDomain, expDual, fenchelConjugate_exp_zero]
  · rw [mem_effectiveDomain, expDual, fenchelConjugate_exp_of_pos hy]
    exact iff_of_true (EReal.coe_ne_top _) hy.le

theorem exp_image : range (gradient Real.exp) = interior (effectiveDomain expDual) ∧
    interior (effectiveDomain expDual) = Ioi 0 := by
  have hi : interior (effectiveDomain expDual) = Ioi 0 := by rw [expDual_domain, interior_Ici]
  refine ⟨?_, hi⟩
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    simpa only [EReal.toReal_coe, expDual] using
      isLegendre_exp.gradient_mem_interior (x := x) (by simp)
  · intro hu
    refine ⟨gradient (fun v => (expDual v).toReal) u, ?_⟩
    simpa only [EReal.toReal_coe, expDual] using isLegendre_exp.gradient_gradient_conjugate hu

theorem exp_inverse {u : ℝ} (hu : 0 < u) :
    gradient (fun v => (expDual v).toReal) u = Real.log u := by
  have h := isLegendre_exp.gradient_conjugate_gradient (x := Real.log u) (by simp)
  simpa only [expDual, EReal.toReal_coe, (Real.hasDerivAt_exp _).hasGradientAt'.gradient,
    Real.exp_log hu] using h

theorem exp_zero_excluded : expDual 0 = 0 ∧ 0 ∉ range (gradient Real.exp) ∧
    convexSubdiff expDual 0 = ∅ := by
  refine ⟨fenchelConjugate_exp_zero, by simp [exp_image.1, exp_image.2], ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  have h : (0 : ℝ) ∈ interior (effectiveDomain expDual) :=
    isLegendre_exp.fenchelConjugate.mem_interior_of_mem_convexSubdiff hv
  simp [exp_image.2] at h

theorem expDual_steep (z : ℕ → ℝ) (hz : ∀ n, 0 < z n) (ht : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => ‖Real.log (z n)‖) atTop atTop := by
  have h : (0 : ℝ) ∈ frontier (effectiveDomain expDual) := by simp [expDual_domain]
  have hm (n : ℕ) : z n ∈ interior (effectiveDomain expDual) := by
    rw [exp_image.2]
    exact hz n
  have hs := isLegendre_exp.fenchelConjugate.smooth.tendsto_norm_gradient h z hm ht
  exact hs.congr' (Eventually.of_forall fun n => congrArg norm (exp_inverse (hz n)))

theorem negLog_legendre : IsLegendre negLog := by
  have hp : IsProperFunction negLog := by
    refine ⟨fun x => ?_, by simp⟩
    by_cases hx : 0 < x <;> simp [negLog, hx]
  have hs : StrictConvexOn ℝ (effectiveDomain negLog) (fun y => (negLog y).toReal) := by
    rw [effectiveDomain_negLog]
    apply strictConcaveOn_log_Ioi.neg.congr
    intro y hy
    simp [negLog, show 0 < y from hy]
  have hc := (convex_realEpigraph_iff_on_domain hp).mpr hs.convexOn
  have hl : LowerSemicontinuous negLog := by
    have he : realEpigraph negLog = {p : ℝ × ℝ | Real.exp (-p.2) ≤ p.1} := by
      ext ⟨x, t⟩
      by_cases hx : 0 < x
      · simp only [mem_realEpigraph, negLog, ite_eq_left hx, EReal.coe_le_coe_iff, mem_ofPred]
        rw [← Real.le_log_iff_exp_le hx, neg_le]
      · have h := lt_of_le_of_lt (not_lt.mp hx) (Real.exp_pos (-t))
        simp [mem_realEpigraph, negLog, hx, h.not_ge]
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph, he]
    exact isClosed_le (Real.continuous_exp.comp continuous_snd.neg) continuous_fst
  refine ⟨hp, hc, hl, (isEssentiallySmooth_iff_subsingleton hp hc hl).mpr ?_, ?_⟩
  · intro x u hu v hv
    have hx : 0 < x := by simpa using (show x ∈ effectiveDomain negLog from hu.1)
    have hi : x ∈ interior (effectiveDomain negLog) := by simp [isOpen_Ioi.interior_eq, hx]
    have hd : DifferentiableAt ℝ (fun y => (negLog y).toReal) x := by
      apply (Real.differentiableAt_log hx.ne').neg.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi 0 from hx)] with y hy
      simp [negLog, show 0 < y from hy]
    obtain ⟨w, hw⟩ := (differentiableAt_iff_convexSubdiff_eq_singleton hp hc hi).mp hd
    rw [hw] at hu hv
    exact subsingleton_singleton hu hv
  · exact fun _ hsub hconv => hs.subset (fun _ hx => (hsub hx).choose_spec.1) hconv

theorem negLog_boundary (z : ℕ → ℝ) (hz : ∀ n, 0 < z n) (ht : Tendsto z atTop (𝓝 0)) :
    negLog 0 = ⊤ ∧ convexSubdiff negLog 0 = ∅ ∧
    Tendsto (fun n => ‖gradient (fun y => (negLog y).toReal) (z n)‖) atTop atTop := by
  refine ⟨by simp [negLog], convexSubdiff_eq_empty_of_not_finite (by simp [negLog]), ?_⟩
  exact negLog_legendre.smooth.tendsto_norm_gradient (by simp) z
    (fun n => by simp [isOpen_Ioi.interior_eq, hz n]) ht

theorem constant_smooth_not_strict :
    let f := fun _ : ℝ => (↑(0 : ℝ) : EReal)
    IsEssentiallySmooth f ∧ ¬ IsEssentiallyStrictlyConvex f := by
  intro f
  have hp : IsProperFunction f := isProperFunction_coe _
  have hc : Convex ℝ (realEpigraph f) :=
    convex_realEpigraph_coe_iff.mpr (convexOn_const 0 convex_univ)
  have hm (x : ℝ) : 0 ∈ convexSubdiff f x := mem_convexSubdiff_coe_iff.mpr fun _ => by simp
  have he : effectiveDomain f = univ := effectiveDomain_coe _
  refine ⟨⟨by simp [he], differentiableOn_const _, by simp [he]⟩, ?_⟩
  exact fun h => zero_ne_one ((isEssentiallyStrictlyConvex_iff hp hc).mp h (hm 0) (hm 1))

theorem halfLine_indicator :
    let f := convexIndicator (Ici (0 : ℝ))
    (interior (effectiveDomain f)).Nonempty ∧ 0 ∈ convexSubdiff f 0 ∧ -1 ∈ convexSubdiff f 0 ∧
      ¬ IsEssentiallySmooth f ∧ ¬ IsEssentiallyStrictlyConvex f := by
  intro f
  have hp : IsProperFunction f := isProperFunction_convexIndicator_iff.mpr nonempty_Ici
  have hc : Convex ℝ (realEpigraph f) := convex_realEpigraph_convexIndicator (convex_Ici _)
  have hl : LowerSemicontinuous f := by
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
    exact isClosed_Ici.prod isClosed_Ici
  have h₀ : (0 : ℝ) ∈ convexSubdiff f 0 := by simp [f, mem_convexSubdiff_convexIndicator_iff]
  have h₁ : (-1 : ℝ) ∈ convexSubdiff f 0 := by
    simp [f, mem_convexSubdiff_convexIndicator_iff]
  have h₂ : (0 : ℝ) ∈ convexSubdiff f 1 := by simp [f, mem_convexSubdiff_convexIndicator_iff]
  refine ⟨by simp [f], h₀, h₁, ?_, ?_⟩
  · intro hs
    have := (isEssentiallySmooth_iff_subsingleton hp hc hl).mp hs 0 h₀ h₁
    norm_num at this
  · exact fun hs => zero_ne_one ((isEssentiallyStrictlyConvex_iff hp hc).mp hs h₀ h₂)

theorem open_halfLine_without_closedness :
    let f := convexIndicator (Ioi (0 : ℝ))
    IsProperFunction f ∧ Convex ℝ (realEpigraph f) ∧ (∀ x, (convexSubdiff f x).Subsingleton) ∧
      ¬ IsEssentiallySmooth f ∧ ¬ LowerSemicontinuous f := by
  intro f
  have hp : IsProperFunction f := isProperFunction_convexIndicator_iff.mpr nonempty_Ioi
  have hc : Convex ℝ (realEpigraph f) := convex_realEpigraph_convexIndicator (convex_Ioi _)
  have he : (fun x => (f x).toReal) = fun _ => 0 := by
    funext x
    by_cases hx : 0 < x <;> simp [f, hx]
  have hsub (x : ℝ) : (convexSubdiff f x).Subsingleton := by
    intro u hu v hv
    have hi : x ∈ interior (effectiveDomain f) := by
      simpa only [f, effectiveDomain_convexIndicator, isOpen_Ioi.interior_eq] using
        (mem_convexSubdiff_convexIndicator_iff.mp hu).1
    have hd : DifferentiableAt ℝ (fun y => (f y).toReal) x := by rw [he]; fun_prop
    obtain ⟨w, hw⟩ := (differentiableAt_iff_convexSubdiff_eq_singleton hp hc hi).mp hd
    rw [hw] at hu hv
    exact subsingleton_singleton hu hv
  have hn : ¬ IsEssentiallySmooth f := by
    intro hs
    have ht := hs.tendsto_norm_gradient (x := 0) (by simp [f]) _
      (fun n => by simp [f, isOpen_Ioi.interior_eq]; positivity)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨n, h⟩ := (ht.eventually (eventually_gt_atTop 0)).exists
    simp [he] at h
  exact ⟨hp, hc, hsub, hn, fun hl => hn ((isEssentiallySmooth_iff_subsingleton hp hc hl).mpr hsub)⟩

theorem singleton_indicator :
    let f := convexIndicator ({0} : Set ℝ)
    interior (effectiveDomain f) = ∅ ∧ IsEssentiallyStrictlyConvex f ∧ ¬ IsEssentiallySmooth f := by
  intro f
  have hp : IsProperFunction f := isProperFunction_convexIndicator_iff.mpr (singleton_nonempty _)
  have hc : Convex ℝ (realEpigraph f) := convex_realEpigraph_convexIndicator (convex_singleton _)
  have hi : interior (effectiveDomain f) = ∅ := by simp [f]
  refine ⟨hi, (isEssentiallyStrictlyConvex_iff hp hc).mpr ?_, ?_⟩
  · intro x y u hx hy
    exact subsingleton_singleton (mem_convexSubdiff_convexIndicator_iff.mp hx).1
      (mem_convexSubdiff_convexIndicator_iff.mp hy).1
  · exact fun h => h.interior_nonempty.ne_empty hi

end Optimlib.Examples.Legendre

#print axioms Optimlib.IsEssentiallyStrictlyConvex
#print axioms Optimlib.isEssentiallyStrictlyConvex_iff
#print axioms Optimlib.IsEssentiallySmooth
#print axioms Optimlib.IsLegendre
#print axioms Optimlib.IsEssentiallySmooth.convexSubdiff_domain
#print axioms Optimlib.isEssentiallySmooth_iff_subsingleton
#print axioms Optimlib.isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_conjugate
#print axioms Optimlib.isEssentiallySmooth_iff_isEssentiallyStrictlyConvex_conjugate
#print axioms Optimlib.IsLegendre.fenchelConjugate
#print axioms Optimlib.IsLegendre.gradient_mem_convexSubdiff
#print axioms Optimlib.IsLegendre.mem_interior_of_mem_convexSubdiff
#print axioms Optimlib.IsLegendre.eq_of_mem_convexSubdiff
#print axioms Optimlib.IsLegendre.gradient_mem_interior
#print axioms Optimlib.IsLegendre.gradient_conjugate_gradient
#print axioms Optimlib.IsLegendre.gradient_gradient_conjugate
#print axioms Optimlib.IsLegendre.continuousOn_gradient
#print axioms Optimlib.isLegendre_halfNormSq
#print axioms Optimlib.isLegendre_exp
#print axioms Optimlib.Examples.Legendre.quadratic
#print axioms Optimlib.Examples.Legendre.exp_image
#print axioms Optimlib.Examples.Legendre.exp_inverse
#print axioms Optimlib.Examples.Legendre.exp_zero_excluded
#print axioms Optimlib.Examples.Legendre.expDual_steep
#print axioms Optimlib.Examples.Legendre.negLog_legendre
#print axioms Optimlib.Examples.Legendre.negLog_boundary
#print axioms Optimlib.Examples.Legendre.constant_smooth_not_strict
#print axioms Optimlib.Examples.Legendre.halfLine_indicator
#print axioms Optimlib.Examples.Legendre.open_halfLine_without_closedness
#print axioms Optimlib.Examples.Legendre.singleton_indicator
