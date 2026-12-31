import Optimlib

set_option autoImplicit false

open Metric Set

namespace Optimlib.Examples.PLQSplitting

noncomputable def f (x : ℝ) : EReal := x

noncomputable def g (x : ℝ) : EReal := ↑((max x 0) ^ 2 - x)

noncomputable def T := douglasRachford (prox f 1) (prox g 1)

theorem objective (x : ℝ) : (f + g) x = ↑((max x 0) ^ 2) := by
  rw [Pi.add_apply, f, g, ← EReal.coe_add, add_sub_cancel]

theorem solutions : {x | IsMinOn (f + g) univ x} = Iic 0 := by
  ext x
  rw [mem_ofPred, isMinOn_univ_iff, mem_Iic]
  simp only [objective, EReal.coe_le_coe_iff]
  constructor
  · intro h
    have hx : max x 0 ^ 2 ≤ 0 := by simpa using h 0
    exact max_eq_right_iff.mp ((sq_nonpos_iff _).mp hx)
  · intro hx y
    rw [max_eq_right hx, zero_pow two_ne_zero]
    exact sq_nonneg _

theorem not_stronglyConvex {μ : ℝ} (hμ : 0 < μ) :
    ¬ StrongConvexOn univ μ (fun x => ((f + g) x).toReal) := by
  intro h
  simp only [objective, EReal.toReal_coe] at h
  have hm (x : ℝ) (hx : x ≤ 0) : x ∈ minimizers (fun y => max y 0 ^ 2) univ := by
    refine ⟨mem_univ _, isMinOn_univ_iff.mpr fun y => ?_⟩
    rw [max_eq_right hx, zero_pow two_ne_zero]
    exact sq_nonneg _
  exact (neg_ne_zero.mpr one_ne_zero) (minimizers_subsingleton (h.strictConvexOn hμ)
    (hm _ (neg_nonpos.mpr zero_le_one)) (hm 0 le_rfl))

theorem f_plq : IsPiecewiseLinearQuadratic f := by
  have hp : IsPolyhedralFunction f := by
    unfold IsPolyhedralFunction
    convert IsPolyhedralSet.halfSpace
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) 0 using 1
    ext ⟨x, y⟩
    exact EReal.coe_le_coe_iff.trans sub_nonpos.symm
  exact hp.isPiecewiseLinearQuadratic (isProperFunction_coe id)

theorem g_plq : IsPiecewiseLinearQuadratic g := by
  have h : ConvexOn ℝ univ (fun x : ℝ => max x 0) :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  have hc := (h.pow (fun _ _ => le_max_right _ _) 2).sub (concaveOn_id convex_univ)
  let L : PLQPiece g := {
    cell := Iic 0
    polyhedral := IsPolyhedralSet.halfSpace (ContinuousLinearMap.id ℝ ℝ) 0
    A := 0
    b := 1
    c := 0
    symmetric := by simp
    formula := by
      intro x hx
      simp [g, max_eq_right (mem_Iic.mp hx), quadraticObjective] }
  let R : PLQPiece g := {
    cell := Ici 0
    polyhedral := by
      convert IsPolyhedralSet.halfSpace (-ContinuousLinearMap.id ℝ ℝ) 0 using 1
      ext x
      change 0 ≤ x ↔ -x ≤ 0
      exact neg_nonpos.symm
    A := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    b := 1
    c := 0
    symmetric := by
      intro x y
      simp
      ring
    formula := by
      intro x hx
      rw [g, max_eq_left (mem_Ici.mp hx), EReal.coe_eq_coe_iff]
      simp [quadraticObjective]
      ring }
  refine ⟨isProperFunction_coe _, convex_realEpigraph_coe_iff.mpr hc,
    Bool, inferInstance, fun i => if i then L else R, ?_⟩
  ext x
  rw [mem_iUnion]
  simp only [Bool.exists_bool, Bool.false_eq_true, ↓reduceIte, L, R, mem_Ici, mem_Iic]
  exact iff_of_true (EReal.coe_ne_top _) (le_total 0 x)

theorem prox_f (w : ℝ) : prox f 1 w = w - 1 := by
  apply (prox_eq_iff f_plq.proper f_plq.convex f_plq.lsc one_pos w _).mpr
  apply mem_convexSubdiff_coe_iff.mpr
  intro y
  simp

theorem step (w : ℝ) : T w = if w ≤ 1 then w else 1 + (w - 1) / 3 := by
  let p := if w ≤ 1 then w - 1 else (w - 1) / 3
  have hp : prox g 1 (w - 2) = p := by
    apply (prox_eq_iff g_plq.proper g_plq.convex g_plq.lsc one_pos _ _).mpr
    apply mem_convexSubdiff_coe_iff.mpr
    intro y
    rw [Real.inner_apply, inv_one, one_smul]
    by_cases hw : w ≤ 1
    · rw [show p = w - 1 from ite_eq_left hw, max_eq_right (sub_nonpos.mpr hw)]
      linarith only [sq_nonneg (max y 0)]
    · have h := sub_nonneg.mpr (le_of_not_ge hw)
      rw [show p = (w - 1) / 3 from ite_eq_right hw, max_eq_left (div_nonneg h (by norm_num))]
      nlinarith only [sq_nonneg (max y 0 - (w - 1) / 3),
        mul_le_mul_of_nonneg_left (le_max_left y 0) h]
  rw [T, douglasRachford, reflectedResolvent, prox_f,
    show w - 1 + (w - 1) - w = w - 2 by ring, hp]
  unfold p
  split_ifs <;> ring

theorem fixedPoints : {w | T w = w} = Iic 1 := by
  ext w
  rw [mem_ofPred, mem_Iic, step]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by linarith) h

theorem fixedPoint_not_solution :
    T 1 = 1 ∧ ¬ IsMinOn (f + g) univ 1 ∧ prox f 1 1 = 0 ∧
      IsMinOn (f + g) univ (prox f 1 1) := by
  have hx (x : ℝ) : IsMinOn (f + g) univ x ↔ x ≤ 0 := Set.ext_iff.mp solutions x
  norm_num [step, hx, prox_f]

theorem orbit (k : ℕ) :
    T^[k] 2 = 1 + (1 / 3 : ℝ) ^ k ∧ prox f 1 (T^[k] 2) = (1 / 3 : ℝ) ^ k := by
  have h : T^[k] 2 = 1 + (1 / 3 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, step,
        ite_eq_right (not_le.mpr (lt_add_of_pos_right _ (by positivity))), pow_succ]
      ring
  rw [h, prox_f, add_sub_cancel_left]
  exact ⟨rfl, rfl⟩

theorem linearRate (w : ℝ) :
    ∃ M q : ℝ, 0 < M ∧ 0 < q ∧ q < 1 ∧ ∀ k : ℕ,
      infDist (T^[k] w) (Iic 1) ≤ M * q ^ k ∧
      infDist (prox f 1 (T^[k] w)) (Iic 0) ≤ M * q ^ k := by
  obtain ⟨_, _, _, _, _, M, q, hM, hq, hq', h⟩ :=
    f_plq.douglasRachford_linearRate g_plq one_pos fixedPoint_not_solution.1 w
  rw [← fixedPoints, ← solutions]
  exact ⟨M, q, hM, hq, hq', fun k => ⟨(h k).1, (h k).2.1⟩⟩

end Optimlib.Examples.PLQSplitting

#print axioms Optimlib.IsFiniteUnionOfPolyhedra.douglasRachford
#print axioms Optimlib.IsFiniteUnionOfPolyhedra.prox
#print axioms Optimlib.infDist_prox_le_infDist_douglasRachford
#print axioms Optimlib.IsPiecewiseLinearQuadratic.prox_graph
#print axioms Optimlib.IsPiecewiseLinearQuadratic.douglasRachford_graph
#print axioms Optimlib.IsPiecewiseLinearQuadratic.douglasRachford_linearRate
#print axioms Optimlib.Examples.PLQSplitting.objective
#print axioms Optimlib.Examples.PLQSplitting.solutions
#print axioms Optimlib.Examples.PLQSplitting.not_stronglyConvex
#print axioms Optimlib.Examples.PLQSplitting.f_plq
#print axioms Optimlib.Examples.PLQSplitting.g_plq
#print axioms Optimlib.Examples.PLQSplitting.prox_f
#print axioms Optimlib.Examples.PLQSplitting.step
#print axioms Optimlib.Examples.PLQSplitting.fixedPoints
#print axioms Optimlib.Examples.PLQSplitting.fixedPoint_not_solution
#print axioms Optimlib.Examples.PLQSplitting.orbit
#print axioms Optimlib.Examples.PLQSplitting.linearRate
