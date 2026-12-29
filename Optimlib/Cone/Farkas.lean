/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.Moreau

public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hull_range_eq_image (v : ι → E) :
    (PointedCone.hull ℝ (Set.range v) : Set E) =
      Fintype.linearCombination ℝ v '' Set.Ici 0 := by
  ext b
  rw [SetLike.mem_coe, PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun i => (x i).val, fun i => (x i).val_nonneg, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i => ⟨x i, hx i⟩, rfl⟩

private theorem exists_zero_coeff {A : (ι → ℝ) →ₗ[ℝ] E} (hA : A.ker ≠ ⊥)
    {x : ι → ℝ} (hx : 0 ≤ x) :
    ∃ y : ι → ℝ, 0 ≤ y ∧ A y = A x ∧ ∃ i, y i = 0 := by
  obtain ⟨v, hv, i, hi⟩ : ∃ v ∈ A.ker, ∃ i, 0 < v i := by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨-v, A.ker.neg_mem hv, i, neg_pos.mpr h⟩
    · exact ⟨v, hv, i, h⟩
  let s := Finset.univ.filter fun j => 0 < v j
  obtain ⟨k, hk, hmin⟩ := s.exists_min_image (fun j => x j / v j)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hk' := (Finset.mem_filter.mp hk).2
  refine ⟨x - (x k / v k) • v, ?_, ?_, k, ?_⟩
  · intro j
    change 0 ≤ x j - x k / v k * v j
    apply sub_nonneg.mpr
    rcases le_or_gt (v j) 0 with hj | hj
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hx k) hk'.le) hj).trans (hx j)
    · exact (le_div_iff₀ hj).mp (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
  · rw [map_sub, map_smul, LinearMap.mem_ker.mp hv, smul_zero, sub_zero]
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hk'.ne').symm

theorem isClosed_pointedCone_hull {s : Set E} (hs : s.Finite) :
    IsClosed (PointedCone.hull ℝ s : Set E) := by
  classical
  rw [← hs.coe_toFinset]
  induction hs.toFinset using Finset.strongInductionOn with
  | _ s ih =>
    let A := Fintype.linearCombination ℝ (fun i : s => (i : E))
    have heq : (PointedCone.hull ℝ (s : Set E) : Set E) = A '' Set.Ici 0 := by
      simpa only [Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq] using
        hull_range_eq_image (fun i : s => (i : E))
    by_cases hA : A.ker = ⊥
    · rw [heq]
      exact (LinearMap.isClosedEmbedding_of_injective hA).isClosedMap _ isClosed_Ici
    have hunion : (PointedCone.hull ℝ (s : Set E) : Set E) =
        ⋃ i : s, (PointedCone.hull ℝ (s.erase i : Set E) : Set E) := by
      apply Set.Subset.antisymm
      · rw [heq]
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hxy, i, hi⟩ := exists_zero_coeff hA hx
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        rw [← hxy, Fintype.linearCombination_apply]
        apply Submodule.sum_mem
        intro j _
        by_cases hji : j = i
        · rw [hji, hi, zero_smul]
          exact Submodule.zero_mem _
        · exact PointedCone.smul_mem _ (hy j) (PointedCone.subset_hull
            (Finset.mem_erase.mpr ⟨fun h => hji (Subtype.ext h), j.property⟩))
      · exact Set.iUnion_subset fun i => Submodule.span_mono
          (Finset.coe_subset.mpr (Finset.erase_subset _ _))
    rw [hunion]
    exact isClosed_iUnion_of_finite fun i => ih _ (Finset.erase_ssubset i.property)

theorem isClosed_of_fg_pointedCone {C : PointedCone ℝ E} (hC : C.FG) :
    IsClosed (C : Set E) := by
  obtain ⟨s, hs, rfl⟩ := Submodule.fg_def.mp hC
  exact isClosed_pointedCone_hull hs

theorem isClosed_image_nonneg (A : EuclideanSpace ℝ ι →L[ℝ] E) :
    IsClosed (A '' Set.Ici 0) := by
  let v := fun i => A (EuclideanSpace.basisFun ι ℝ i)
  have heq (x : EuclideanSpace ℝ ι) : Fintype.linearCombination ℝ v x.ofLp = A x := by
    simpa only [Fintype.linearCombination_apply, EuclideanSpace.basisFun_repr, map_sum,
      map_smul, v] using congrArg A ((EuclideanSpace.basisFun ι ℝ).sum_repr x)
  have hrange : A '' Set.Ici 0 = (PointedCone.hull ℝ (Set.range v) : Set E) := by
    rw [hull_range_eq_image]
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.ofLp, hx, heq x⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨WithLp.toLp 2 x, hx, (heq _).symm⟩
  rw [hrange]
  exact isClosed_pointedCone_hull (Set.finite_range v)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem farkas_iff (A : EuclideanSpace ℝ ι →L[ℝ] H) (b : H) :
    (∃ x, 0 ≤ x ∧ A x = b) ↔ ∀ y, 0 ≤ A.adjoint y → 0 ≤ ⟪b, y⟫ := by
  have h := ProperCone.relative_hyperplane_separation (C := nonnegOrthant ι) (f := A) (b := b)
  have horth : (nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) = Set.Ici 0 :=
    Set.ext fun x => mem_nonnegOrthant x
  rw [innerDual_nonnegOrthant] at h
  change b ∈ closure (A '' (nonnegOrthant ι : Set (EuclideanSpace ℝ ι))) ↔ _ at h
  simp only [horth, (isClosed_image_nonneg A).closure_eq, mem_nonnegOrthant] at h
  exact h

theorem farkas (A : EuclideanSpace ℝ ι →L[ℝ] H) (b : H) :
    Xor (∃ x, 0 ≤ x ∧ A x = b) (∃ y, 0 ≤ A.adjoint y ∧ ⟪b, y⟫ < 0) := by
  rw [xor_iff_iff_not, farkas_iff]
  simp only [not_exists, not_and, not_lt]

end Optimlib
