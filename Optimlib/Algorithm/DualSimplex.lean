module

public import Optimlib.Algorithm.SimplexBland

@[expose] public section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Relation
namespace Optimlib.LPBasis

variable {ι : Type*} [Fintype ι] {Y : Type*} [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {A : EuclideanSpace ℝ ι →L[ℝ] Y} (B : LPBasis A) {b : Y} {c : EuclideanSpace ℝ ι}
local notation "X" => EuclideanSpace ℝ ι
local notation "P" => A.ker.orthogonalProjectionOnto

omit [FiniteDimensional ℝ Y] in
theorem inner_supported {x y : X} (hx : ∀ i, i ∉ B.basic → x i = 0)
    (hy : ∀ i ∈ B.basic, y i = 0) : ⟪x, y⟫ = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ B.basic
  · rw [hy i hi, inner_zero_right]
  · rw [hx i hi, inner_zero_left]

theorem reduced_basic (c : X) {i : ι} (hi : i ∈ B.basic) : B.reducedCost c i = 0 := by
  classical
  have hz : B.direction i = 0 := sub_eq_zero.mpr (B.leftInv _ fun k hk => by
    simp [show k ≠ i from fun h => hk (h ▸ hi)]).symm
  rw [← B.cost_direction, hz, inner_zero_right]

theorem project_reduced (c : X) : P (B.reducedCost c) = P c := by
  apply ext_inner_right ℝ
  intro z
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, reducedCost, inner_sub_left,
    A.adjoint_inner_left, show A z = 0 from z.property, inner_zero_right, sub_zero]

theorem reduced_eq (c : X) (hs : ∀ i ∈ B.basic, c i = 0) : B.reducedCost c = c := by
  have hz : B.solve.adjoint c = 0 := by
    apply ext_inner_left ℝ
    intro y
    rw [B.solve.adjoint_inner_right, inner_zero_right]
    exact B.inner_supported (B.support y) hs
  rw [reducedCost, hz, map_zero, sub_zero]

theorem reduced_project (c : X) : B.reducedCost (P c) = B.reducedCost c := by
  apply ext_inner_right ℝ
  intro z
  let v : A.ker := ⟨z - B.solve (A z), by
    change A (z - B.solve (A z)) = 0
    rw [map_sub, B.rightInv, sub_self]⟩
  have he (w : X) : ⟪B.reducedCost w, z⟫ = ⟪w, (v : X)⟫ := by
    rw [reducedCost, inner_sub_left, A.adjoint_inner_left, B.solve.adjoint_inner_left]
    exact (inner_sub_right _ _ _).symm
  rw [he, he]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v c

noncomputable def dual : LPBasis P where
  basic := B.basicᶜ
  solve := ((ContinuousLinearMap.id ℝ X) - A.adjoint.comp B.solve.adjoint).comp A.ker.subtypeL
  rightInv z := (B.project_reduced z).trans (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z)
  support z _ hi := B.reduced_basic z (not_not.mp hi)
  leftInv x hx := (B.reduced_project x).trans (B.reduced_eq x fun i hi => hx i (not_not.mpr hi))

theorem dual_solve (c : X) : B.dual.solve (P c) = B.reducedCost c := B.reduced_project c

theorem dual_reduced (b : Y) : B.dual.reducedCost (B.solve b) = B.solve b :=
  B.dual.reduced_eq _ (B.support b)

noncomputable def recover (D : LPBasis P) (c : X) : Y :=
  B.solve.adjoint (c - D.solve (P c))

theorem recover_slack (D : LPBasis P) (c : X) :
    c - A.adjoint (B.recover D c) = D.solve (P c) := by
  have hz := B.reduced_project (c - D.solve (P c))
  rw [map_sub, D.rightInv, sub_self] at hz
  simp only [reducedCost, Submodule.coe_zero, map_zero, sub_zero] at hz
  unfold recover
  exact sub_eq_iff_eq_add.mpr (by
    rw [add_comm, ← sub_eq_iff_eq_add]
    exact (sub_eq_zero.mp hz.symm))

theorem dual_optimal (D : LPBasis P) (hs : 0 ≤ D.solve (P c))
    (hx : 0 ≤ D.reducedCost (B.solve b)) :
    D.reducedCost (B.solve b) ∈ minimizers (fun x => ⟪c, x⟫) (lpFeasible A b) ∧
    B.recover D c ∈ minimizers (fun y => -⟪b, y⟫) (lpDualFeasible A c) := by
  have hf : D.reducedCost (B.solve b) ∈ lpFeasible A b := by
    refine mem_lpFeasible_iff.mpr ⟨?_, hx⟩
    rw [reducedCost, map_sub, B.rightInv, Submodule.adjoint_orthogonalProjectionOnto,
      show A (A.ker.subtypeL _) = 0 from (D.solve.adjoint (B.solve b)).property, sub_zero]
  have hd : B.recover D c ∈ lpDualFeasible A c :=
    mem_lpDualFeasible_iff.mpr (by rw [recover_slack]; exact hs)
  apply lp_optimal_of_eq hf hd
  rw [← sub_eq_zero, lp_gap_eq hf, B.recover_slack]
  exact D.inner_supported (D.support _) (fun _ h => D.reduced_basic _ h)

variable [LinearOrder ι]

theorem dual_simplex (b : Y) (hc : 0 ≤ B.reducedCost c) :
    ∃ D : LPBasis P, ReflTransGen (Bland (P c) (B.solve b)) B.dual D ∧ 0 ≤ D.solve (P c) ∧
      ((D.HasRay (B.solve b) ∧ lpFeasible A b = ∅) ∨
        D.reducedCost (B.solve b) ∈ minimizers (fun x => ⟪c, x⟫) (lpFeasible A b) ∧
        B.recover D c ∈ minimizers (fun y => -⟪b, y⟫) (lpDualFeasible A c)) := by
  have hs : 0 ≤ B.dual.solve (P c) := by rw [dual_solve]; exact hc
  obtain ⟨D, p, hd, h⟩ := phaseII hs (B.solve b)
  refine ⟨D, p, hd, ?_⟩
  rcases h with hx | ⟨hr, hu⟩
  · exact .inr (B.dual_optimal D hd hx)
  refine .inl ⟨hr, Set.eq_empty_of_forall_notMem fun x hx => ?_⟩
  have hv : B.solve b - x ∈ A.ker := by
    change A (B.solve b - x) = 0
    rw [map_sub, B.rightInv, (mem_lpFeasible_iff.mp hx).1, sub_self]
  let v : A.ker := ⟨_, hv⟩
  have hf : v ∈ lpDualFeasible P (B.solve b) := by
    rw [mem_lpDualFeasible_iff, Submodule.adjoint_orthogonalProjectionOnto]
    change 0 ≤ B.solve b - (B.solve b - x)
    rw [sub_sub_cancel]
    exact (mem_lpFeasible_iff.mp hx).2
  have hl : (⟪P c, v⟫ : EReal) ≤ optimalValue (fun s => ⟪B.solve b, s⟫) (lpFeasible P (P c)) :=
    le_optimalValue_iff.mpr fun _ h => EReal.coe_le_coe (lp_weak_duality h hf)
  exact EReal.coe_ne_bot _ (le_bot_iff.mp (hl.trans hu.le))

end Optimlib.LPBasis
