import Optimlib

set_option autoImplicit false

open Set
open scoped Pointwise RealInnerProductSpace

namespace Optimlib.Examples

theorem supportFunction_ballSum :
    let B := Metric.closedBall (0 : ℝ) 1
    supportFunction (((fun x => (3 : ℝ) + x) '' B) + B) (-2) = ((-2 : ℝ) : EReal) ∧
      supportFunction B (1 + -1) < supportFunction B 1 + supportFunction B (-1) ∧
      supportFunction B (-1) ≠ (-1 : EReal) * supportFunction B 1 := by
  intro B
  rw [supportFunction_add, supportFunction_translate]
  simp only [B, supportFunction_closedBall _ _ zero_le_one, ← EReal.coe_add, ← EReal.coe_one,
    ← EReal.coe_neg, ← EReal.coe_mul, ne_eq, EReal.coe_eq_coe_iff, EReal.coe_lt_coe_iff]
  norm_num [Real.inner_apply]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem supportFunction_boxImage :
    let u : Plane := !₂[1, 0]
    let A : Plane →L[ℝ] Plane := (EuclideanSpace.proj 1).smulRight u
    let B := coefficientBox (0 : Plane) !₂[1, 3]
    supportFunction (A '' B) u = ((3 : ℝ) : EReal) ∧ supportFunction B (A u) = 0 := by
  intro u A B
  have ha : A.adjoint u = !₂[0, 1] := by
    apply ext_inner_left ℝ
    intro z
    rw [A.adjoint_inner_right]
    simp [A, u, PiLp.inner_apply, Fin.sum_univ_two]
  have hr : ∀ j, 0 ≤ (!₂[1, 3] : Plane) j := by norm_num [Fin.forall_fin_two]
  rw [supportFunction_image, ha, show A u = 0 by simp [A, u]]
  unfold B
  rw [supportFunction_coefficientBox _ _ hr, supportFunction_coefficientBox _ _ hr]
  norm_num [Fin.sum_univ_two]

theorem supportFunction_empty_zeroScale :
    supportFunction (∅ : Set ℝ) 1 = ⊥ ∧
      supportFunction ∅ ((0 : ℝ) • (1 : ℝ)) ≠
        ((0 : ℝ) : EReal) * supportFunction (∅ : Set ℝ) 1 := by
  simp

theorem supportFunction_unboundedRay :
    let C := Ici (0 : ℝ)
    supportFunction C 1 = ⊤ ∧ supportFunction C (-1) = 0 ∧
      supportFunction C ((2 : ℝ) • (1 : ℝ)) = ⊤ ∧
      supportFunction C ((0 : ℝ) • (1 : ℝ)) = 0 ∧ convexSubdiff (supportFunction C) 1 = ∅ := by
  intro C
  have hzero : (0 : ℝ) ∈ C := self_mem_Ici
  have hne : C.Nonempty := ⟨0, hzero⟩
  have htop : supportFunction C 1 = ⊤ := by
    apply (EReal.eq_top_iff_forall_lt _).mpr
    intro r
    refine lt_of_not_ge fun h => ?_
    have h' := supportFunction_le_coe_iff.mp h (max r 0 + 1)
      (show 0 ≤ max r 0 + 1 by positivity)
    simp only [Real.inner_apply] at h'
    linarith [le_max_left r (0 : ℝ)]
  refine ⟨htop, ?_, ?_, ?_, ?_⟩
  · refine le_antisymm ?_ (by simpa using inner_le_supportFunction hzero (-1))
    rw [← EReal.coe_zero, supportFunction_le_coe_iff]
    intro a ha
    simpa [Real.inner_apply] using (show 0 ≤ a from ha)
  · rw [supportFunction_smul hne (by norm_num : (0 : ℝ) ≤ 2), htop,
      EReal.mul_top_of_pos (EReal.coe_pos.mpr (by norm_num))]
  · rw [supportFunction_smul hne le_rfl, EReal.coe_zero, zero_mul]
  · rw [convexSubdiff_supportFunction hne (convex_Ici _) isClosed_Ici, htop]
    simp

theorem supportFunction_openInterval :
    let U := Ioo (0 : ℝ) 1
    let C := Icc (0 : ℝ) 1
    supportFunction U = supportFunction C ∧
      (∀ u, (⟪u, (1 : ℝ)⟫ : EReal) ≤ supportFunction U u) ∧ (1 : ℝ) ∉ U ∧
      (∀ x ∈ U, (⟪(1 : ℝ), x⟫ : EReal) < supportFunction U 1) ∧
      (1 : ℝ) ∈ C ∧ (⟪(1 : ℝ), (1 : ℝ)⟫ : EReal) = supportFunction C 1 ∧
      convexSubdiff (supportFunction U) 1 = {(1 : ℝ)} := by
  intro U C
  have hsup := supportFunction_closedConvexHull U
  rw [closedConvexHull_eq_closure_convexHull, (convex_Ioo _ _).convexHull_eq,
    closure_Ioo zero_ne_one] at hsup
  have h1 : (1 : ℝ) ∈ C := right_mem_Icc.mpr zero_le_one
  have hne : C.Nonempty := ⟨1, h1⟩
  have hmem := (mem_iff_forall_inner_le_supportFunction hne (convex_Icc _ _) isClosed_Icc).mp h1
  have hone : supportFunction C 1 = ((1 : ℝ) : EReal) := by
    refine le_antisymm (supportFunction_le_coe_iff.mpr fun a ha => ?_) ?_
    · simpa [Real.inner_apply] using ha.2
    · simpa [Real.inner_apply] using hmem 1
  refine ⟨hsup.symm, ?_, by norm_num [U], ?_, h1, ?_, ?_⟩
  · rwa [← hsup]
  · intro x hx
    rw [← hsup, hone, EReal.coe_lt_coe_iff]
    simpa [Real.inner_apply] using hx.2
  · simp [hone]
  · rw [← hsup, convexSubdiff_supportFunction hne (convex_Icc _ _) isClosed_Icc, hone]
    ext x
    simp
    rintro rfl
    exact h1

theorem supportFunction_nonconvexPair :
    let C : Set ℝ := {-1, 1}
    (0 : ℝ) ∉ C ∧ ∀ u, (⟪u, (0 : ℝ)⟫ : EReal) ≤ supportFunction C u := by
  intro C
  refine ⟨by norm_num [C], fun u => ?_⟩
  rcases le_total 0 u with h | h
  · refine le_trans ?_ (inner_le_supportFunction (show (1 : ℝ) ∈ C by simp [C]) u)
    simpa [Real.inner_apply] using h
  · refine le_trans ?_ (inner_le_supportFunction (show (-1 : ℝ) ∈ C by simp [C]) u)
    simpa [Real.inner_apply] using h

theorem supportFunction_absSubdiff :
    let p := fun x : ℝ => (↑|x| : EReal)
    p = supportFunction (convexSubdiff p 0) := by
  intro p
  apply eq_supportFunction_convexSubdiff_zero
  · exact ⟨fun x => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  · exact (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
  · intro x y
    unfold p
    rw [← EReal.coe_add]
    exact EReal.coe_le_coe (abs_add_le x y)
  · intro t ht x
    simp [p, abs_mul, abs_of_pos ht, EReal.coe_mul]

private theorem rayIndicator_sublinear {C : Set ℝ} (ha : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (hs : ∀ t : ℝ, 0 < t → ∀ x, t * x ∈ C ↔ x ∈ C) :
    let p := convexIndicator C
    (∀ x y, p (x + y) ≤ p x + p y) ∧ (∀ (t : ℝ), 0 < t → ∀ x, p (t • x) = (t : EReal) * p x) := by
  intro p
  constructor
  · intro x y
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · simp [p, hx, hy, ha x hx y hy]
    all_goals simp [p, hx, hy]
  · intro t ht x
    by_cases hx : x ∈ C <;>
      simp [p, hx, hs t ht x, EReal.mul_top_of_pos (EReal.coe_pos.mpr ht)]

theorem supportFunction_rayIndicator :
    let p := convexIndicator (Ici (0 : ℝ))
    p = supportFunction (convexSubdiff p 0) ∧ supportFunction (convexSubdiff p 0) (-1) = ⊤ := by
  intro p
  obtain ⟨ha, hs⟩ := rayIndicator_sublinear (C := Ici 0)
    (fun _ hx _ hy => mem_Ici.mpr (add_nonneg (mem_Ici.mp hx) (mem_Ici.mp hy)))
    (fun _ ht _ => mul_nonneg_iff_of_pos_left ht)
  have hp : IsProperFunction p := isProperFunction_convexIndicator_iff.mpr ⟨0, self_mem_Ici⟩
  have hl : LowerSemicontinuous p := by
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph]
    have hepi : realEpigraph p = Ici 0 ×ˢ Ici 0 := by
      ext ⟨x, r⟩
      by_cases hx : 0 ≤ x <;> simp [mem_realEpigraph, p, convexIndicator, hx, EReal.coe_nonneg]
    rw [hepi]
    exact isClosed_Ici.prod isClosed_Ici
  have h := eq_supportFunction_convexSubdiff_zero hp hl ha hs
  refine ⟨h, ?_⟩
  rw [← h]
  exact convexIndicator_of_notMem (by norm_num)

theorem supportFunction_openRayIndicator :
    let p := convexIndicator (Ioi (0 : ℝ))
    IsProperFunction p ∧ (∀ x y, p (x + y) ≤ p x + p y) ∧
      (∀ (t : ℝ), 0 < t → ∀ x, p (t • x) = (t : EReal) * p x) ∧
      ¬ LowerSemicontinuous p ∧ p ≠ supportFunction (convexSubdiff p 0) := by
  intro p
  obtain ⟨ha, hs⟩ := rayIndicator_sublinear (C := Ioi 0)
    (fun _ hx _ hy => mem_Ioi.mpr (add_pos (mem_Ioi.mp hx) (mem_Ioi.mp hy)))
    (fun _ ht _ => mul_pos_iff_of_pos_left ht)
  have hp : IsProperFunction p := isProperFunction_convexIndicator_iff.mpr
    ⟨1, mem_Ioi.mpr zero_lt_one⟩
  have hzero : p 0 = ⊤ := convexIndicator_of_notMem (by simp)
  have hsub : convexSubdiff p 0 = ∅ := by ext; simp [mem_convexSubdiff, hzero]
  have hne : p ≠ supportFunction (convexSubdiff p 0) := by
    intro heq
    have h := congrFun heq 0
    rw [hzero, hsub, supportFunction_empty] at h
    exact top_ne_bot h
  exact ⟨hp, ha, hs, fun hl => hne (eq_supportFunction_convexSubdiff_zero hp hl ha hs), hne⟩

end Optimlib.Examples

#print axioms Optimlib.supportFunction_le_coe_iff
#print axioms Optimlib.inner_le_supportFunction
#print axioms Optimlib.supportFunction_empty
#print axioms Optimlib.supportFunction_zero
#print axioms Optimlib.supportFunction_smul
#print axioms Optimlib.supportFunction_add_le
#print axioms Optimlib.supportFunction_add
#print axioms Optimlib.supportFunction_translate
#print axioms Optimlib.supportFunction_image
#print axioms Optimlib.supportFunction_closedConvexHull
#print axioms Optimlib.mem_iff_forall_inner_le_supportFunction
#print axioms Optimlib.convexSubdiff_supportFunction
#print axioms Optimlib.eq_supportFunction_convexSubdiff_zero
#print axioms Optimlib.Examples.supportFunction_ballSum
#print axioms Optimlib.Examples.supportFunction_boxImage
#print axioms Optimlib.Examples.supportFunction_empty_zeroScale
#print axioms Optimlib.Examples.supportFunction_unboundedRay
#print axioms Optimlib.Examples.supportFunction_openInterval
#print axioms Optimlib.Examples.supportFunction_nonconvexPair
#print axioms Optimlib.Examples.supportFunction_absSubdiff
#print axioms Optimlib.Examples.supportFunction_rayIndicator
#print axioms Optimlib.Examples.supportFunction_openRayIndicator
