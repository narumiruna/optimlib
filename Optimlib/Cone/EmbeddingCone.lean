module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Optimlib.Cone.Projection

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

abbrev HomogeneousSpace (X Y : Type*) := WithLp 2 (X × WithLp 2 (Y × ℝ))

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (K : ProperCone ℝ X)

noncomputable def homogeneousCone (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    ProperCone ℝ (HomogeneousSpace X Y) :=
  K.comap (WithLp.fstL 2 ℝ X (WithLp 2 (Y × ℝ))) ⊓
    (ProperCone.nonneg ℝ ℝ).comap ((WithLp.sndL 2 ℝ Y ℝ).comp
      (WithLp.sndL 2 ℝ X (WithLp 2 (Y × ℝ))))

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem HomogeneousSpace.inner_eq (u v : HomogeneousSpace X Y) :
    ⟪u, v⟫ = ⟪u.fst, v.fst⟫ + (⟪u.snd.fst, v.snd.fst⟫ + u.snd.snd * v.snd.snd) := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, Real.inner_apply]
  rfl

@[simp] theorem mem_homogeneousCone (u : HomogeneousSpace X Y) :
    u ∈ homogeneousCone K Y ↔ u.fst ∈ K ∧ 0 ≤ u.snd.snd := Iff.rfl

variable [CompleteSpace X] [CompleteSpace Y]

theorem mem_innerDual_homogeneousCone (v : HomogeneousSpace X Y) :
    v ∈ ProperCone.innerDual (homogeneousCone K Y : Set (HomogeneousSpace X Y)) ↔
      v.fst ∈ ProperCone.innerDual (K : Set X) ∧ v.snd.fst = 0 ∧ 0 ≤ v.snd.snd := by
  rw [ProperCone.mem_innerDual]
  constructor
  · intro h
    refine ⟨ProperCone.mem_innerDual.mpr fun x hx => ?_, ?_, ?_⟩
    · simpa [HomogeneousSpace.inner_eq] using
        h (x := WithLp.toLp 2 (x, (0 : WithLp 2 (Y × ℝ)))) ⟨hx, le_rfl⟩
    · apply real_inner_self_nonpos.mp
      simpa [HomogeneousSpace.inner_eq] using
        h (x := WithLp.toLp 2 (0, WithLp.toLp 2 (-v.snd.fst, (0 : ℝ)))) ⟨K.zero_mem, le_rfl⟩
    · simpa [HomogeneousSpace.inner_eq] using
        h (x := WithLp.toLp 2 (0, WithLp.toLp 2 ((0 : Y), (1 : ℝ)))) ⟨K.zero_mem, zero_le_one⟩
  · rintro ⟨hs, hy, hκ⟩ u hu
    rw [HomogeneousSpace.inner_eq, hy, inner_zero_right, zero_add]
    exact add_nonneg (ProperCone.mem_innerDual.mp hs hu.1) (mul_nonneg hu.2 hκ)

theorem coneProjection_homogeneousCone (u : HomogeneousSpace X Y) :
    coneProjection (homogeneousCone K Y) u =
      WithLp.toLp 2 (coneProjection K u.fst, WithLp.toLp 2 (u.snd.fst, max u.snd.snd 0)) := by
  have h := (coneProjection_eq_iff_inner_le_zero K u.fst _).mp rfl
  rw [coneProjection_eq_iff_inner_le_zero]
  refine ⟨⟨h.1, le_max_right _ _⟩, fun w hw => ?_⟩
  simp only [HomogeneousSpace.inner_eq, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst,
    WithLp.toLp_snd, sub_self, inner_zero_left, zero_add]
  refine add_nonpos (h.2 _ hw.1) ?_
  rcases le_total u.snd.snd 0 with ht | ht
  · rw [max_eq_right ht, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg ht hw.2
  · rw [max_eq_left ht, sub_self, zero_mul]

end Optimlib
