import Optimlib

set_option autoImplicit false

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Optimlib.Examples.DirectionalDerivative

noncomputable def negRoot (x : ℝ) : EReal := if 0 ≤ x then ↑(-Real.sqrt x) else ⊤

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

private theorem negRoot_zero : negRoot 0 = 0 := by simp [negRoot]

private theorem negRoot_dom : 0 ∈ effectiveDomain negRoot := by
  simp [mem_effectiveDomain, negRoot_zero]

private theorem negRoot_proper : IsProperFunction negRoot := by
  refine ⟨fun x => ?_, 0, negRoot_dom⟩
  unfold negRoot
  split <;> simp [-EReal.coe_neg]

private theorem infeasible {f : ℝ → EReal} {d : ℝ} (h₀ : f 0 = 0)
    (hout : ∀ t : ℝ, 0 < t → f (t * d) = ⊤) : convexDirectionalDeriv f 0 d = ⊤ := by
  apply top_unique
  refine le_iInf₂ fun t ht => ?_
  rw [zero_add, smul_eq_mul, hout t ht, h₀, sub_zero,
    EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ht) (EReal.coe_ne_top _)]

theorem negRoot_right : convexDirectionalDeriv negRoot 0 1 = ⊥ := by
  apply (EReal.eq_bot_iff_forall_lt _).mpr
  intro r
  by_contra! h
  let s := (|r| + 1)⁻¹
  have hs : 0 < s := by unfold s; positivity
  have hq := (coe_le_convexDirectionalDeriv_iff negRoot_proper negRoot_dom).mp h (s ^ 2)
    (sq_pos_of_pos hs)
  rw [negRoot_zero, zero_add, zero_add, smul_eq_mul, mul_one, negRoot,
    ite_eq_left (sq_nonneg _), Real.sqrt_sq hs.le, EReal.coe_le_coe_iff] at hq
  have hsr : s * r ≤ -1 := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [hq]
  have hr := (inv_mul_le_iff₀ (show 0 < |r| + 1 by positivity)).mp hsr
  linarith [neg_abs_le r]

theorem negRoot_left : convexDirectionalDeriv negRoot 0 (-1) = ⊤ := by
  apply infeasible negRoot_zero
  intro t ht
  simp [negRoot, ht.not_ge, -EReal.coe_neg]

theorem negRoot_quotients (d : ℝ) :
    MonotoneOn (fun t : ℝ => (negRoot (0 + t • d) - negRoot 0) / (t : EReal)) (Ioi 0) ∧
    Tendsto (fun t : ℝ => (negRoot (0 + t • d) - negRoot 0) / (t : EReal))
      (𝓝[>] 0) (𝓝 (convexDirectionalDeriv negRoot 0 d)) :=
  ⟨monotoneOn_convexDifferenceQuotient negRoot_proper negRoot_convex negRoot_dom d,
    tendsto_convexDirectionalDeriv negRoot_proper negRoot_convex negRoot_dom d⟩

theorem boundary_max_failure :
    convexDirectionalDeriv negRoot 0 0 = 0 ∧ convexSubdiff negRoot 0 = ∅ ∧
    convexDirectionalDeriv negRoot 0 0 ≠ supportFunction (convexSubdiff negRoot 0) 0 := by
  have h₀ := convexDirectionalDeriv_zero negRoot_proper negRoot_dom
  have h : convexSubdiff negRoot 0 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    have hle := (mem_convexSubdiff_iff_le_convexDirectionalDeriv negRoot_proper negRoot_dom).mp hu 1
    rw [negRoot_right] at hle
    exact EReal.coe_ne_bot _ (bot_unique hle)
  exact ⟨h₀, h, by simp [h, h₀, supportFunction]⟩

theorem nonconvex_quotients :
    let q (t : ℝ) := ((↑(-(t ^ 2)) : EReal) - 0) / (t : EReal)
    ¬ MonotoneOn q (Ioi 0) ∧ Tendsto q (𝓝[>] 0) (𝓝 0) ∧
      convexDirectionalDeriv (fun y : ℝ => ↑(-(y ^ 2))) 0 1 < 0 := by
  intro q
  have he (t : ℝ) (ht : 0 < t) : q t = ↑(-t) := by
    unfold q
    rw [sub_zero, ← EReal.coe_div, neg_div, sq, mul_div_cancel_right₀ _ ht.ne']
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have hle := h (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show (2 : ℝ) ∈ Ioi 0 by norm_num)
      (by norm_num)
    rw [he _ zero_lt_one, he _ (by norm_num), EReal.coe_le_coe_iff] at hle
    norm_num at hle
  · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine (show Tendsto (fun t : ℝ => (↑(-t) : EReal)) (𝓝[>] 0) (𝓝 0) from
      by simpa using EReal.tendsto_coe.mpr ht.neg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (he t ht).symm
  · refine (convexDirectionalDeriv_le_div _ _ _ zero_lt_one).trans_lt ?_
    norm_num [← EReal.coe_div, ← EReal.coe_sub, -EReal.coe_neg]

private theorem ray_proper : IsProperFunction (convexIndicator (Ici (0 : ℝ))) :=
  isProperFunction_convexIndicator_iff.mpr ⟨0, by simp⟩

private theorem ray_dom : (0 : ℝ) ∈ effectiveDomain (convexIndicator (Ici 0)) := by simp

theorem ray_deriv (d : ℝ) :
    convexDirectionalDeriv (convexIndicator (Ici 0)) 0 d = if 0 ≤ d then 0 else ⊤ := by
  split_ifs with hd
  · refine le_antisymm ((convexDirectionalDeriv_le_div _ _ _ zero_lt_one).trans ?_) ?_
    · simp [hd]
    refine le_iInf₂ fun t ht => ?_
    simp [smul_eq_mul, mul_nonneg ht.le hd]
  · apply infeasible (by simp)
    intro t ht
    exact convexIndicator_of_notMem (not_le.mpr (mul_neg_of_pos_of_neg ht (not_le.mp hd)))

theorem ray_subdiff : convexSubdiff (convexIndicator (Ici (0 : ℝ))) 0 = Iic 0 := by
  ext u
  rw [mem_convexSubdiff_iff_le_convexDirectionalDeriv ray_proper ray_dom, mem_Iic]
  constructor
  · intro h
    simpa [ray_deriv, Real.inner_apply] using h 1
  · intro hu d
    rw [ray_deriv, Real.inner_apply]
    split_ifs with hd
    · exact EReal.coe_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg hu hd)
    · exact le_top

theorem ray_fermat : IsMinOn (convexIndicator (Ici (0 : ℝ))) univ 0 ∧
    (0 : ℝ) ∈ convexSubdiff (convexIndicator (Ici 0)) 0 := by
  rw [isMinOn_univ_iff_convexDirectionalDeriv_nonneg ray_proper ray_dom, ray_subdiff]
  refine ⟨fun d => ?_, by simp⟩
  rw [ray_deriv]
  split <;> simp

private theorem abs_convex : ConvexOn ℝ univ (fun x : ℝ => |x|) :=
  convexOn_norm convex_univ

private theorem abs_dom : (0 : ℝ) ∈ interior (effectiveDomain (fun x : ℝ => ↑|x|)) := by simp

theorem abs_deriv (d : ℝ) : convexDirectionalDeriv (fun x : ℝ => ↑|x|) 0 d = ↑|d| := by
  have hp := isProperFunction_coe (fun x : ℝ => |x|)
  apply le_antisymm
  · refine (convexDirectionalDeriv_le_div _ _ _ zero_lt_one).trans ?_
    simp only [zero_add, one_smul, abs_zero, ← EReal.coe_sub, ← EReal.coe_div, sub_zero,
      div_one, le_refl]
  · apply (coe_le_convexDirectionalDeriv_iff hp (interior_subset abs_dom)).mpr
    intro t ht
    simp [smul_eq_mul, abs_mul, abs_of_pos ht]

theorem abs_subdiff : convexSubdiff (fun x : ℝ => ↑|x|) 0 = Icc (-1) 1 := by
  ext u
  rw [mem_convexSubdiff_iff_le_convexDirectionalDeriv (isProperFunction_coe (fun x => |x|))
    (interior_subset abs_dom)]
  simp only [abs_deriv, Real.inner_apply, EReal.coe_le_coe_iff, mem_Icc]
  constructor
  · intro h
    exact ⟨by simpa [neg_le] using h (-1), by simpa using h 1⟩
  · intro hu d
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hu)

theorem abs_support (d : ℝ) : supportFunction (Icc (-1) 1) d = ↑|d| := by
  rw [← abs_subdiff, ← convexDirectionalDeriv_eq_supportFunction (isProperFunction_coe _)
    (convex_realEpigraph_coe_iff.mpr abs_convex) abs_dom, abs_deriv]

theorem abs_right (d : ℝ) : HasRightDerivative (fun x : ℝ => |x|) 0 d |d| := by
  have h := hasRightDerivative_support_convexSubdiff abs_convex 0 d
  rwa [abs_subdiff, abs_support, EReal.toReal_coe] at h

theorem abs_maximizers (u : ℝ) :
    let S := convexSubdiff (fun x : ℝ => ↑|x|) 0
    (u ∈ S ∧ (⟪u, (1 : ℝ)⟫ : EReal) = supportFunction S 1 ↔ u = 1) ∧
    (u ∈ S ∧ (⟪u, (-1 : ℝ)⟫ : EReal) = supportFunction S (-1) ↔ u = -1) := by
  intro S
  simp only [S, abs_subdiff, abs_support, Real.inner_apply, EReal.coe_eq_coe_iff]
  constructor <;> constructor
  · rintro ⟨_, h⟩
    simpa using h
  · rintro rfl
    norm_num
  · rintro ⟨_, h⟩
    norm_num at h
    linarith
  · rintro rfl
    norm_num

theorem abs_strict_subadditivity :
    let p (d : ℝ) := (convexDirectionalDeriv (fun x : ℝ => ↑|x|) 0 d).toReal
    Continuous p ∧ (∀ a : ℝ, 0 ≤ a → ∀ d, p (a • d) = a * p d) ∧
    (∀ d e, p (d + e) ≤ p d + p e) ∧ p (1 + -1) < p 1 + p (-1) := by
  intro p
  have hf := isProperFunction_coe (fun x : ℝ => |x|)
  have hc := convex_realEpigraph_coe_iff.mpr abs_convex
  refine ⟨continuous_convexDirectionalDeriv_toReal hf hc abs_dom,
    fun _ ha => convexDirectionalDeriv_toReal_smul hf hc abs_dom ha,
    convexDirectionalDeriv_toReal_add_le hf hc abs_dom, ?_⟩
  norm_num [p, abs_deriv]

end Optimlib.Examples.DirectionalDerivative

#print axioms Optimlib.convexDirectionalDeriv
#print axioms Optimlib.convexDirectionalDeriv_le_div
#print axioms Optimlib.convexDirectionalDeriv_zero
#print axioms Optimlib.monotoneOn_convexDifferenceQuotient
#print axioms Optimlib.tendsto_convexDirectionalDeriv
#print axioms Optimlib.coe_le_convexDirectionalDeriv_iff
#print axioms Optimlib.mem_convexSubdiff_iff_le_convexDirectionalDeriv
#print axioms Optimlib.isMinOn_univ_iff_convexDirectionalDeriv_nonneg
#print axioms Optimlib.exists_mem_convexSubdiff_eq_convexDirectionalDeriv
#print axioms Optimlib.convexDirectionalDeriv_eq_supportFunction
#print axioms Optimlib.convexDirectionalDeriv_finite
#print axioms Optimlib.inner_le_convexDirectionalDeriv_toReal
#print axioms Optimlib.convexDirectionalDeriv_toReal_smul
#print axioms Optimlib.convexDirectionalDeriv_toReal_add_le
#print axioms Optimlib.continuous_convexDirectionalDeriv_toReal
#print axioms Optimlib.hasRightDerivative_convexDirectionalDeriv
#print axioms Optimlib.exists_mem_convexSubdiff_coe_eq_support
#print axioms Optimlib.supportFunction_convexSubdiff_coe_finite
#print axioms Optimlib.hasRightDerivative_support_convexSubdiff
#print axioms Optimlib.Examples.DirectionalDerivative.negRoot_right
#print axioms Optimlib.Examples.DirectionalDerivative.negRoot_left
#print axioms Optimlib.Examples.DirectionalDerivative.negRoot_quotients
#print axioms Optimlib.Examples.DirectionalDerivative.boundary_max_failure
#print axioms Optimlib.Examples.DirectionalDerivative.nonconvex_quotients
#print axioms Optimlib.Examples.DirectionalDerivative.ray_deriv
#print axioms Optimlib.Examples.DirectionalDerivative.ray_subdiff
#print axioms Optimlib.Examples.DirectionalDerivative.ray_fermat
#print axioms Optimlib.Examples.DirectionalDerivative.abs_deriv
#print axioms Optimlib.Examples.DirectionalDerivative.abs_subdiff
#print axioms Optimlib.Examples.DirectionalDerivative.abs_support
#print axioms Optimlib.Examples.DirectionalDerivative.abs_right
#print axioms Optimlib.Examples.DirectionalDerivative.abs_maximizers
#print axioms Optimlib.Examples.DirectionalDerivative.abs_strict_subadditivity
