module

public import Optimlib.Convex.Conjugate
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

structure VectorNorm (E : Type*) [AddCommGroup E] [Module ℝ E] extends
    Seminorm ℝ E, AddGroupNorm E

namespace VectorNorm

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

instance : FunLike (VectorNorm E) E ℝ where
  coe p := p.toSeminorm
  coe_injective p q h := by
    have he : p.toSeminorm = q.toSeminorm := DFunLike.coe_injective h
    cases p
    cases q
    congr

@[ext] theorem ext {p q : VectorNorm E} (h : ∀ x, p x = q x) : p = q :=
  DFunLike.ext p q h

instance : SeminormClass (VectorNorm E) ℝ E where
  map_zero p := p.map_zero'
  map_add_le_add p := p.add_le'
  map_neg_eq_map p := p.neg'
  map_smul_eq_mul p := p.smul'

instance : AddGroupNormClass (VectorNorm E) E ℝ where
  eq_zero_of_map_eq_zero p := p.eq_zero_of_map_eq_zero' _

private abbrev normedSpace (p : VectorNorm E) :
    @NormedSpace ℝ E _ p.toAddGroupNorm.toNormedAddCommGroup.toSeminormedAddCommGroup :=
  @NormedSpace.mk ℝ E _ p.toAddGroupNorm.toNormedAddCommGroup.toSeminormedAddCommGroup
    ‹Module ℝ E› fun a x => (map_smul_eq_mul p a x).le

private theorem exists_norming_map (p : VectorNorm E) (x : E) :
    ∃ f : E →ₗ[ℝ] ℝ, (∀ y, f y ≤ p y) ∧ f x = p x := by
  let := p.toAddGroupNorm.toNormedAddCommGroup
  let := p.normedSpace
  obtain ⟨f, hf, hfx⟩ := exists_dual_vector'' ℝ x
  refine ⟨f.toLinearMap, fun y => ?_, hfx⟩
  exact (le_abs_self (f y)).trans ((f.le_opNorm y).trans
    (mul_le_of_le_one_left (norm_nonneg y) hf))

private theorem isCompact_image {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] (p : VectorNorm E) (f : E →ₗ[ℝ] F) :
    IsCompact (f '' {x | p x ≤ 1}) := by
  let := p.toAddGroupNorm.toNormedAddCommGroup
  let := p.normedSpace
  have h : {x | p x ≤ 1} = Metric.closedBall (0 : E) 1 := by
    ext x
    rw [Metric.mem_closedBall, dist_zero_right]
    rfl
  rw [h]
  exact (isCompact_closedBall _ _).image f.continuous_of_finiteDimensional

theorem isCompact_unitBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (p : VectorNorm F) : IsCompact {x | p x ≤ 1} := by
  simpa using p.isCompact_image (LinearMap.id : F →ₗ[ℝ] F)

end VectorNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def VectorNorm.euclidean (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : VectorNorm H where
  toSeminorm := normSeminorm ℝ H
  eq_zero_of_map_eq_zero' _ := norm_eq_zero.mp

variable [FiniteDimensional ℝ H] (p : VectorNorm H)

private noncomputable def dualValue (p : VectorNorm H) (u : H) : ℝ :=
  sSup ((fun x => ⟪u, x⟫) '' {x | p x ≤ 1})

private theorem dualValue_spec (u : H) :
    IsGreatest ((fun x => ⟪u, x⟫) '' {x | p x ≤ 1}) (dualValue p u) := by
  obtain ⟨x, hx, hmax⟩ := p.isCompact_unitBall.exists_isMaxOn
    ⟨0, by simp⟩ (continuous_const.inner continuous_id |>.continuousOn :
      ContinuousOn (fun x => ⟪u, x⟫) _)
  have h : IsGreatest ((fun x => ⟪u, x⟫) '' {x | p x ≤ 1}) ⟪u, x⟫ := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  rwa [dualValue, h.csSup_eq]

private theorem dualValue_le_iff (u : H) (r : ℝ) :
    dualValue p u ≤ r ↔ ∀ x, p x ≤ 1 → ⟪u, x⟫ ≤ r := by
  constructor
  · exact fun h x hx => ((dualValue_spec p u).2 ⟨x, hx, rfl⟩).trans h
  · intro h
    obtain ⟨x, hx, he⟩ := (dualValue_spec p u).1
    exact he ▸ h x hx

private theorem abs_inner_le_dualValue (u x : H) (hx : p x ≤ 1) :
    |⟪u, x⟫| ≤ dualValue p u := by
  have h := (dualValue_le_iff p u _).mp le_rfl
  exact abs_le'.mpr ⟨h x hx, by simpa using h (-x) (by simpa using hx)⟩

private theorem abs_inner_le_mul (u x : H) : |⟪u, x⟫| ≤ dualValue p u * p x := by
  by_cases hx : x = 0
  · simp [hx]
  have hp := map_pos_of_ne_zero p hx
  have h := abs_inner_le_dualValue p u ((p x)⁻¹ • x) (by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne'])
  rwa [real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp,
    mul_comm (p x)] at h

noncomputable def dualNorm (p : VectorNorm H) : VectorNorm H where
  toSeminorm := Seminorm.ofSMulLE (fun u => sSup ((fun x => ⟪u, x⟫) '' {x | p x ≤ 1}))
    (by
      obtain ⟨x, _, hx⟩ := (dualValue_spec p 0).1
      simpa [dualValue] using hx.symm)
    (fun u v => by
      refine (dualValue_le_iff p _ _).mpr fun x hx => ?_
      rw [inner_add_left]
      exact add_le_add ((dualValue_spec p u).2 ⟨x, hx, rfl⟩)
        ((dualValue_spec p v).2 ⟨x, hx, rfl⟩))
    (fun a u => by
      refine (dualValue_le_iff p _ _).mpr fun x hx => ?_
      rw [real_inner_smul_left, Real.norm_eq_abs]
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_inner_le_dualValue p u x hx) (abs_nonneg _)))
  eq_zero_of_map_eq_zero' u hu := by
    change dualValue p u = 0 at hu
    have h := abs_inner_le_mul p u u
    rw [hu, zero_mul, abs_nonpos_iff, inner_self_eq_zero] at h
    exact h

theorem dualNorm_le_iff {u : H} {r : ℝ} :
    dualNorm p u ≤ r ↔ ∀ x, p x ≤ 1 → ⟪u, x⟫ ≤ r :=
  dualValue_le_iff p u r

theorem exists_inner_eq_dualNorm (u : H) :
    ∃ x, p x ≤ 1 ∧ ⟪u, x⟫ = dualNorm p u :=
  (dualValue_spec p u).1

theorem supportFunction_unitBall_eq_dualNorm (u : H) :
    supportFunction {x | p x ≤ 1} u = (dualNorm p u : EReal) := by
  refine le_antisymm (iSup₂_le fun x hx => EReal.coe_le_coe
    ((dualNorm_le_iff p).mp le_rfl x hx)) ?_
  obtain ⟨x, hx, he⟩ := exists_inner_eq_dualNorm p u
  exact le_iSup₂_of_le x hx (EReal.coe_le_coe he.ge)

theorem abs_inner_le_dualNorm_mul (u x : H) :
    |⟪u, x⟫| ≤ dualNorm p u * p x :=
  abs_inner_le_mul p u x

theorem dualNorm_dualNorm : dualNorm (dualNorm p) = p := by
  ext x
  apply le_antisymm
  · refine (dualNorm_le_iff _).mpr fun u hu => ?_
    rw [real_inner_comm]
    exact (le_abs_self _).trans ((abs_inner_le_dualNorm_mul p u x).trans
      (mul_le_of_le_one_left (apply_nonneg p x) hu))
  · obtain ⟨f, hf, he⟩ := p.exists_norming_map x
    let u := (InnerProductSpace.toDual ℝ H).symm f.toContinuousLinearMap
    have hu (y : H) : ⟪u, y⟫ = f y := InnerProductSpace.toDual_symm_apply
    have h : dualNorm p u ≤ 1 := (dualNorm_le_iff p).mpr fun y hy =>
      (hu y).le.trans ((hf y).trans hy)
    have hle := (dualNorm_le_iff (dualNorm p) (u := x)).mp le_rfl u h
    rwa [real_inner_comm, hu, he] at hle

theorem dualNorm_euclidean :
    dualNorm (VectorNorm.euclidean H) = VectorNorm.euclidean H := by
  ext u
  change dualNorm _ u = ‖u‖
  apply le_antisymm
  · refine (dualNorm_le_iff _).mpr fun x hx => ?_
    exact (le_abs_self _).trans ((abs_real_inner_le_norm u x).trans
      (mul_le_of_le_one_right (norm_nonneg _) hx))
  · by_cases hu : u = 0
    · simp [hu]
    have h := abs_inner_le_dualNorm_mul (VectorNorm.euclidean H) u u
    rw [abs_of_nonneg real_inner_self_nonneg, real_inner_self_eq_norm_sq, sq] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hu)

variable (ι : Type*) [Fintype ι]

noncomputable def VectorNorm.linfty : VectorNorm (EuclideanSpace ℝ ι) where
  toSeminorm := Seminorm.of (fun x => ‖x.ofLp‖)
    (fun x y => norm_add_le x.ofLp y.ofLp) (fun a x => norm_smul a x.ofLp)
  eq_zero_of_map_eq_zero' _ h := (WithLp.ofLp_eq_zero 2).mp (norm_eq_zero.mp h)

noncomputable def VectorNorm.l1 : VectorNorm (EuclideanSpace ℝ ι) where
  toSeminorm := Seminorm.of (fun x => ∑ i, |x i|)
    (fun x y => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => abs_add_le (x i) (y i))
    (fun a x => by
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum, Real.norm_eq_abs])
  eq_zero_of_map_eq_zero' x h := by
    change ∑ i, |x i| = 0 at h
    ext i
    exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => abs_nonneg (x i))).mp h i (Finset.mem_univ i))

theorem dualNorm_linfty :
    dualNorm (VectorNorm.linfty ι) = VectorNorm.l1 ι := by
  ext u
  change dualNorm _ u = ∑ i, |u i|
  apply le_antisymm
  · refine (dualNorm_le_iff _).mpr fun x hx => ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.inner_apply]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((norm_le_pi_norm x.ofLp i).trans hx)
  · let x : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => if 0 ≤ u i then 1 else -1
    have hx : VectorNorm.linfty ι x ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      simp only [x]
      split <;> simp
    have he : ⟪u, x⟫ = ∑ i, |u i| := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Real.inner_apply, x]
      split
      next h => rw [mul_one, abs_of_nonneg h]
      next h => rw [mul_neg_one, abs_of_neg (not_le.mp h)]
    rw [← he]
    exact (dualNorm_le_iff _).mp le_rfl x hx

theorem dualNorm_l1 :
    dualNorm (VectorNorm.l1 ι) = VectorNorm.linfty ι := by
  rw [← dualNorm_linfty, dualNorm_dualNorm]

end Optimlib
