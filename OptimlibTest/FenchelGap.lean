import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.FenchelGap

private noncomputable def quadratic (x : ℝ) : EReal := ↑((x - 2) ^ 2 / 2 : ℝ)

private noncomputable def penalty (x : ℝ) : EReal := ↑|x|

private theorem quadratic_proper : IsProperFunction quadratic := isProperFunction_coe _

private theorem penalty_proper : IsProperFunction penalty := isProperFunction_coe _

private theorem quadratic_gap (x u : ℝ) :
    fenchelYoungGap quadratic x u = ↑((x - 2 - u) ^ 2 / 2 : ℝ) := by
  have h := fenchelConjugate_translate (fun z : ℝ => ↑(‖z‖ ^ 2 / 2 : ℝ)) 2 u
  rw [fenchelConjugate_halfNormSq] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [fenchelYoungGap, show fenchelConjugate quadratic u = _ from h, quadratic,
    Real.inner_apply, Real.inner_apply, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub]
  congr 1
  ring

private theorem penalty_gap (x : ℝ) : fenchelYoungGap penalty x 1 = ↑(|x| - x) := by
  unfold fenchelYoungGap penalty
  rw [fenchelConjugate_abs, convexIndicator_of_mem (by norm_num),
    Real.inner_apply, one_mul, add_zero, EReal.coe_sub]

theorem negative_slope :
    let A : ℝ →ₗ[ℝ] ℝ := (-2 : ℝ) • LinearMap.id
    fenchelGap quadratic penalty A 4 1 = ↑(16 : ℝ) ∧
      fenchelYoungGap quadratic 4 (A.adjoint 1) + fenchelYoungGap penalty (A 4) 1 = ↑(24 : ℝ) := by
  intro A
  have ha : A.adjoint 1 = -2 := by simp [A]
  rw [fenchelGap_eq_add A quadratic_proper penalty_proper, quadratic_gap, quadratic_gap,
    penalty_gap, ha, ← EReal.coe_add, ← EReal.coe_add]
  norm_num [A]

theorem one_error_zero :
    -1 ∈ epsilonSubdiff quadratic 0 (1 / 2) ∧ 1 ∈ epsilonSubdiff penalty 0 0 ∧
      fenchelGap quadratic penalty LinearMap.id 0 1 ≤ ↑(1 / 2 : ℝ) := by
  have hf : -1 ∈ epsilonSubdiff quadratic 0 (1 / 2) := by
    rw [← fenchelYoungGap_le_iff quadratic_proper, quadratic_gap, EReal.coe_le_coe_iff]
    norm_num
  have hg : 1 ∈ epsilonSubdiff penalty 0 0 := by
    rw [← fenchelYoungGap_le_iff penalty_proper, penalty_gap, EReal.coe_le_coe_iff]
    norm_num
  refine ⟨hf, hg, (fenchelGap_le_iff_exists_epsilonSubdiff _ quadratic_proper penalty_proper).mpr
    ⟨1 / 2, 0, by norm_num, le_rfl, add_zero _, ?_, hg⟩⟩
  simpa only [LinearMap.adjoint_id, LinearMap.id_apply] using hf

theorem finite_stopping_bounds :
    let P := fun x => quadratic x + penalty x
    let D := fenchelDual quadratic penalty LinearMap.id
    P 0 - (⨅ x, P x) ≤ ↑(1 / 2 : ℝ) ∧ (⨆ y, D y) - D 1 ≤ ↑(1 / 2 : ℝ) := by
  intro P D
  have h := one_error_zero.2.2
  exact ⟨(primal_sub_iInf_le_fenchelGap LinearMap.id quadratic_proper penalty_proper 0 1).trans h,
    (iSup_sub_dual_le_fenchelGap LinearMap.id quadratic_proper penalty_proper 0 1).trans h⟩

theorem two_positive_errors :
    -1 ∈ epsilonSubdiff quadratic (-1) 2 ∧ 1 ∈ epsilonSubdiff penalty (-1) 2 ∧
      fenchelGap quadratic penalty LinearMap.id (-1) 1 = ↑(4 : ℝ) ∧
      ¬ fenchelGap quadratic penalty LinearMap.id (-1) 1 ≤ ↑(2 : ℝ) := by
  rw [← fenchelYoungGap_le_iff quadratic_proper, ← fenchelYoungGap_le_iff penalty_proper,
    fenchelGap_eq_add _ quadratic_proper penalty_proper, LinearMap.adjoint_id,
    LinearMap.id_apply, LinearMap.id_apply, quadratic_gap, penalty_gap, ← EReal.coe_add]
  norm_num [← EReal.coe_le_coe_iff]

private theorem gap_at_one : fenchelGap quadratic penalty LinearMap.id 1 1 = 0 := by
  rw [fenchelGap_eq_add _ quadratic_proper penalty_proper, LinearMap.adjoint_id,
    LinearMap.id_apply, quadratic_gap, penalty_gap, ← EReal.coe_add]
  norm_num

private theorem minimizes (z : ℝ) : quadratic 1 + penalty 1 ≤ quadratic z + penalty z := by
  have h := (fenchelGap_le_iff (ε := 0)).mp (gap_at_one.le.trans EReal.coe_zero.ge)
  rw [EReal.coe_zero, add_zero] at h
  exact h.trans ((fenchelWeakDuality _ quadratic_proper penalty_proper 1).trans
    (iInf_le (fun t => quadratic t + penalty t) z))

private theorem strong : IsStronglyConvex (fun z => quadratic z + penalty z) 1 := by
  simp only [quadratic, penalty, ← EReal.coe_add, isStronglyConvex_coe_iff,
    strongConvexOn_iff_convex]
  have h : ConvexOn ℝ univ (fun z : ℝ => ‖z‖ + 2 - 2 * z) :=
    ((convexOn_norm convex_univ).add (convexOn_const 2 convex_univ)).sub
      (ConcaveOn.smul (by norm_num : (0 : ℝ) ≤ 2) (concaveOn_id convex_univ))
  apply h.congr
  intro z _
  simp only [Real.norm_eq_abs, sq_abs]
  ring

theorem sharp_distance :
    let Δ := fenchelGap quadratic penalty LinearMap.id
    Δ 0 1 = ↑(1 / 2 : ℝ) ∧ Δ 0 1 = ↑(1 / 2 * ‖(0 : ℝ) - 1‖ ^ 2 : ℝ) ∧
      ‖(0 : ℝ) - 1‖ ≤ Real.sqrt (2 * (1 / 2) / 1) ∧ Δ 1 1 = 0 ∧
      -1 ∈ convexSubdiff quadratic 1 ∧ 1 ∈ convexSubdiff penalty 1 := by
  intro Δ
  have hp : IsProperFunction (fun z => quadratic z + penalty z) := by
    simp only [quadratic, penalty, ← EReal.coe_add]
    exact isProperFunction_coe _
  have h : Δ 0 1 = ↑(1 / 2 : ℝ) := by
    unfold Δ
    rw [fenchelGap_eq_add _ quadratic_proper penalty_proper, LinearMap.adjoint_id,
      LinearMap.id_apply, LinearMap.id_apply, quadratic_gap, penalty_gap, ← EReal.coe_add]
    norm_num
  have hl := quadratic_le_fenchelGap LinearMap.id quadratic_proper penalty_proper
    hp strong minimizes 0 1
  refine ⟨h, le_antisymm (by rw [h]; norm_num) hl,
    norm_sub_le_of_fenchelGap_le LinearMap.id quadratic_proper penalty_proper hp strong
      zero_lt_one minimizes h.le, gap_at_one, ?_⟩
  simpa only [LinearMap.adjoint_id, LinearMap.id_apply] using
    (fenchelGap_eq_zero_iff _ quadratic_proper penalty_proper).mp gap_at_one

theorem infeasible_dual (x : ℝ) : fenchelGap quadratic penalty LinearMap.id x 2 = ⊤ := by
  rw [fenchelGap_eq_add _ quadratic_proper penalty_proper, quadratic_gap]
  unfold fenchelYoungGap penalty
  rw [fenchelConjugate_abs, convexIndicator_of_notMem (by norm_num),
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_sub_coe,
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

theorem constant_no_distance_bound :
    let f := fun _ : ℝ => (0 : EReal)
    (∀ z, f 0 + f 0 ≤ f z + f z) ∧ ¬ IsStronglyConvex (fun z => f z + f z) 1 ∧
      fenchelGap f f LinearMap.id 2 0 = 0 ∧ ¬ ‖(2 : ℝ) - 0‖ ≤ Real.sqrt (2 * 0 / 1) := by
  intro f
  refine ⟨fun _ => le_rfl, ?_, ?_, by norm_num⟩
  · intro hs
    have hp : IsProperFunction (fun z => f z + f z) := by simpa [f] using isProperFunction_zero ℝ
    have hz := (zero_mem_convexSubdiff_iff hp 0).mpr (isMinOn_univ_iff.mpr fun _ => le_rfl)
    have h := hs.quadratic_support hp hz (y := 2) (by simp [f, mem_effectiveDomain])
    norm_num [f] at h
  · simp [fenchelGap, fenchelDual, fenchelConjugate_zero, f]

private noncomputable def twice : ℝ →ₗ[ℝ] ℝ := (2 : ℝ) • LinearMap.id

private noncomputable def ray := convexIndicator (Ioi (1 : ℝ))

private noncomputable def slope (x : ℝ) : EReal := ↑x

private theorem ray_proper : IsProperFunction ray :=
  isProperFunction_convexIndicator_iff.mpr ⟨2, by norm_num⟩

private theorem slope_proper : IsProperFunction slope := isProperFunction_coe id

private theorem ray_strict (x : ℝ) : ↑(2 : ℝ) < ray x + slope (twice x) := by
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · rw [ray, convexIndicator_of_mem hx, zero_add, slope, EReal.coe_lt_coe_iff]
    change 2 < 2 * x
    linarith [mem_Ioi.mp hx]
  · rw [ray, convexIndicator_of_notMem hx, EReal.top_add_of_ne_bot (slope_proper.ne_bot _)]
    exact EReal.coe_lt_top _

private theorem ray_inf : (⨅ x, ray x + slope (twice x)) = ↑(2 : ℝ) := by
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp ?_) (le_iInf fun x => (ray_strict x).le)
  intro t ht
  rw [EReal.coe_lt_coe_iff] at ht
  refine iInf_le_of_le (t / 2) ?_
  rw [ray, convexIndicator_of_mem (by rw [mem_Ioi]; linarith), zero_add, slope,
    EReal.coe_le_coe_iff]
  change 2 * (t / 2) ≤ t
  linarith

theorem infeasible_primal : fenchelGap ray slope twice 1 1 = ⊤ := by
  rw [fenchelGap_eq_add twice ray_proper slope_proper, fenchelYoungGap,
    show ray 1 = ⊤ from convexIndicator_of_notMem (by simp),
    EReal.top_add_of_ne_bot (ray_proper.fenchelConjugate_ne_bot _), EReal.top_sub_coe,
    EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot
      (fenchelYoungGap_nonneg slope_proper _ _))]

theorem primal_not_attained (ε : ℝ) (hε : 0 < ε) :
    (∀ x, (⨅ z, ray z + slope (twice z)) < ray x + slope (twice x)) ∧
      (∃ y, fenchelDual ray slope twice y = ↑(2 : ℝ)) ∧
      (∃ y, fenchelGap ray slope twice (1 + ε / 2) y ≤ (ε : EReal)) ∧
      ¬ ∃ x y, fenchelGap ray slope twice x y = 0 := by
  have hf := convex_realEpigraph_convexIndicator (convex_Ioi (1 : ℝ))
  have hg : Convex ℝ (realEpigraph slope) :=
    convex_realEpigraph_coe_iff.mpr (convexOn_id convex_univ)
  have hri : ∃ a ∈ intrinsicInterior ℝ (effectiveDomain ray),
      twice a ∈ intrinsicInterior ℝ (effectiveDomain slope) := by
    refine ⟨2, interior_subset_intrinsicInterior ?_, interior_subset_intrinsicInterior ?_⟩
    · norm_num [ray]
    · simp [slope, effectiveDomain]
  have hb := ray_inf.trans_ne (EReal.coe_ne_bot _)
  obtain ⟨y, hy⟩ := exists_fenchelDual_eq_of_ri twice ray_proper slope_proper hf hg hri hb
  refine ⟨fun x => ray_inf.trans_lt (ray_strict x), ⟨y, hy.trans ray_inf⟩,
    (primal_le_iInf_add_iff_exists_fenchelGap_le twice ray_proper slope_proper hf hg hri hb _ _).mp
      ?_, ?_⟩
  · rw [ray_inf, ray, convexIndicator_of_mem (by rw [mem_Ioi]; linarith), zero_add,
      slope, ← EReal.coe_add, EReal.coe_le_coe_iff]
    change 2 * (1 + ε / 2) ≤ 2 + ε
    linarith
  · rintro ⟨x, v, hv⟩
    have h := primal_sub_iInf_le_fenchelGap twice ray_proper slope_proper x v
    rw [hv, EReal.sub_nonpos, ray_inf] at h
    exact (ray_strict x).not_ge h

private noncomputable def negRoot (x : ℝ) : EReal := if 0 ≤ x then ↑(-Real.sqrt x) else ⊤

private theorem negRoot_proper : IsProperFunction negRoot := by
  refine ⟨fun x => ?_, 0, by simp [mem_effectiveDomain, negRoot]⟩
  unfold negRoot
  split <;> simp

private theorem negRoot_convex : Convex ℝ (realEpigraph negRoot) := by
  have hc : ConcaveOn ℝ (Ici 0) Real.sqrt := by
    refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab => ?_⟩
    have hs : ConvexOn ℝ univ (fun t : ℝ => t ^ 2) := Even.convexOn_pow even_two
    have h := hs.2 (mem_univ (Real.sqrt x)) (mem_univ (Real.sqrt y)) ha hb hab
    dsimp only at h
    rw [Real.sq_sqrt hx, Real.sq_sqrt hy] at h
    exact Real.le_sqrt_of_sq_le h
  have he : realEpigraph negRoot = {p : ℝ × ℝ | p.1 ∈ Ici 0 ∧ -Real.sqrt p.1 ≤ p.2} := by
    ext ⟨x, t⟩
    by_cases hx : 0 ≤ x <;> simp [mem_realEpigraph, negRoot, hx, -EReal.coe_neg]
  rw [he]
  exact hc.neg.convex_epigraph

private theorem negRoot_no_subgradient (v : ℝ) : v ∉ convexSubdiff negRoot 0 := by
  intro hv
  let t := (|v| + 1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have h := hv.2.2 (t ^ 2)
  rw [negRoot, ite_eq_left le_rfl, Real.sqrt_zero, neg_zero, EReal.coe_zero, zero_add,
    Real.inner_apply, sub_zero, negRoot, ite_eq_left (sq_nonneg _), Real.sqrt_sq ht.le,
    EReal.coe_le_coe_iff] at h
  have he : (|v| + 1) * t = 1 := mul_inv_cancel₀ (by positivity)
  have h' : v * t ≤ -1 := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [h]
  linarith only [he, h', ht, mul_le_mul_of_nonneg_right (neg_abs_le v) ht.le]

theorem dual_not_attained :
    let f := fun _ : ℝ => (0 : EReal)
    let A : ℝ →ₗ[ℝ] ℝ := 0
    IsProperFunction negRoot ∧ Convex ℝ (realEpigraph negRoot) ∧
      (¬ ∃ a ∈ intrinsicInterior ℝ (effectiveDomain f),
        A a ∈ intrinsicInterior ℝ (effectiveDomain negRoot)) ∧
      (∀ x, f x + negRoot (A x) = 0) ∧ (⨆ v, fenchelDual f negRoot A v) = 0 ∧
      (∀ v, fenchelDual f negRoot A v < 0) ∧ ¬ ∃ v, fenchelGap f negRoot A 0 v ≤ ↑(0 : ℝ) := by
  intro f A
  have hf : IsProperFunction f := isProperFunction_zero ℝ
  have hp (x : ℝ) : f x + negRoot (A x) = 0 := by simp [A, f, negRoot]
  have hgap (v : ℝ) : 0 < fenchelGap f negRoot A 0 v := by
    refine lt_of_le_of_ne (fenchelGap_nonneg A hf negRoot_proper 0 v) fun he => ?_
    have h := ((fenchelGap_eq_zero_iff A hf negRoot_proper).mp he.symm).2
    exact negRoot_no_subgradient v (by simpa only [map_zero] using h)
  have hd (v : ℝ) : fenchelDual f negRoot A v < 0 := by
    simpa only [fenchelGap, hp, EReal.sub_pos] using hgap v
  refine ⟨negRoot_proper, negRoot_convex, ?_, hp, le_antisymm (iSup_le fun v => (hd v).le) ?_,
    hd, fun ⟨v, hv⟩ => (hgap v).not_ge (by simpa using hv)⟩
  · intro hri
    have hi : (⨅ x, f x + negRoot (A x)) = 0 := by simp only [hp, iInf_const]
    obtain ⟨v, hv⟩ := exists_fenchelDual_eq_of_ri A hf negRoot_proper
      (convex_realEpigraph_zero ℝ) negRoot_convex hri (hi.trans_ne EReal.zero_ne_bot)
    exact (hd v).ne (hv.trans hi)
  rw [← EReal.le_of_forall_lt_iff_le]
  intro ε hε
  rw [EReal.coe_nonneg]
  by_contra! h
  have hbound : fenchelConjugate negRoot (1 / ε) ≤ ↑(-ε) := by
    refine fenchelConjugate_le_coe_iff.mpr fun x => ?_
    rw [negRoot]
    split
    · rename_i hx
      rw [EReal.coe_le_coe_iff, Real.inner_apply, div_mul_eq_mul_div, sub_le_iff_le_add,
        div_le_iff_of_neg h]
      nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x + ε)]
    · exact le_top
  have hlt := (le_iSup (fenchelDual f negRoot A) (1 / ε)).trans_lt hε
  simp only [fenchelDual, A, map_zero, LinearMap.zero_apply, neg_zero, fenchelConjugate_zero,
    f, iInf_const, zero_sub] at hlt
  exact hlt.not_ge (by rw [EReal.le_neg, ← EReal.coe_neg]; exact hbound)

end Optimlib.Examples.FenchelGap

#print axioms Optimlib.fenchelConjugate_zero
#print axioms Optimlib.fenchelYoungGap
#print axioms Optimlib.fenchelYoungGap_nonneg
#print axioms Optimlib.fenchelYoungGap_le_iff
#print axioms Optimlib.fenchelGap
#print axioms Optimlib.fenchelGap_eq_add
#print axioms Optimlib.fenchelGap_nonneg
#print axioms Optimlib.fenchelGap_le_iff
#print axioms Optimlib.fenchelGap_le_iff_exists_epsilonSubdiff
#print axioms Optimlib.fenchelGap_eq_zero_iff
#print axioms Optimlib.primal_sub_iInf_le_fenchelGap
#print axioms Optimlib.iSup_sub_dual_le_fenchelGap
#print axioms Optimlib.exists_fenchelDual_eq_of_ri
#print axioms Optimlib.primal_le_iInf_add_iff_exists_fenchelGap_le
#print axioms Optimlib.quadratic_le_fenchelGap
#print axioms Optimlib.norm_sub_le_of_fenchelGap_le
#print axioms Optimlib.Examples.FenchelGap.negative_slope
#print axioms Optimlib.Examples.FenchelGap.one_error_zero
#print axioms Optimlib.Examples.FenchelGap.finite_stopping_bounds
#print axioms Optimlib.Examples.FenchelGap.two_positive_errors
#print axioms Optimlib.Examples.FenchelGap.sharp_distance
#print axioms Optimlib.Examples.FenchelGap.infeasible_dual
#print axioms Optimlib.Examples.FenchelGap.constant_no_distance_bound
#print axioms Optimlib.Examples.FenchelGap.infeasible_primal
#print axioms Optimlib.Examples.FenchelGap.primal_not_attained
#print axioms Optimlib.Examples.FenchelGap.dual_not_attained
