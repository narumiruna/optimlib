import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.PenaltyInner

noncomputable section

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "X" => PiLp 2 (fun _ : Unit => V)
local notation "Y" => PiLp 2 (fun _ : Fin 2 => V)

theorem two_blocks : UniformBlockP (id : Y → Y) (1 / 2) 2 ∧
    ¬ UniformFixedBlockP (id : Y → Y) (1 / 2) 2 := by
  have hm : IsStronglyMonotoneOn Set.univ (id : Y → Y) 1 := by
    intro x _ y _
    simp
  exact ⟨by simpa using hm.uniformBlockP, not_uniformFixedBlockP _ (by norm_num) (by norm_num)⟩

theorem zero_axis_bound (μ : ℝ) (x : V) :
    ‖socPowerPenalty sqrtNegSmoothing μ 1 0 - socPowerPenalty sqrtNegSmoothing μ 1 x‖ ^ 2 ≤
      ⟪socPowerPenalty sqrtNegSmoothing μ 1 0 - socPowerPenalty sqrtNegSmoothing μ 1 x, x⟫ := by
  simpa only [neg_sub_neg, sub_zero] using
    isFirmlyNonexpansive_neg_socPowerPenalty_sqrtNegSmoothing μ x 0

def e : X := WithLp.toLp 2 fun _ => socUnit ℝ

def shift (c : ℝ) (x : X) : X := x + c • e

theorem strong (c : ℝ) : IsStronglyMonotoneOn Set.univ (shift c) 1 := by
  intro x _ y _
  simp [shift]

theorem lip (c : ℝ) : LipschitzWith 1 (shift c) := (isometry_add_right (c • e)).lipschitzWith

theorem original (c : ℝ) : ∃! p : X, ∀ i, (p i, shift c p i) ∈ socComplementaritySet ℝ :=
  existsUnique_socComplementarity_of_stronglyMonotone (strong c) (lip c) one_pos

theorem initial_map (c : ℝ) : penaltyInnerMap (shift c) 1 1 0 = (c - 1) • e := by
  apply PiLp.ext
  intro i
  rw [penaltyInnerMap_apply, PiLp.zero_apply, socPowerPenalty_of_snd_eq_zero _ _ _ _ rfl,
    WithLp.zero_fst, sqrtNegSmoothing_zero 1 one_pos, Real.rpow_one, sub_smul]
  simp [shift, e, socUnit]

theorem initial_exact : penaltyInnerCount (shift 1) 1 1 1 1 (1 / 100) 0 = 0 := by
  apply penaltyInnerCount_eq_zero
  norm_num [initial_map]

theorem initial_norm : ‖penaltyInnerMap (shift 2) 1 1 0‖ = 1 := by
  norm_num [initial_map, PiLp.norm_eq_of_L2, e, socUnit, WithLp.norm_toLp_fst]

theorem initial_threshold : penaltyInnerCount (shift 2) 1 1 1 1 1 0 = 0 :=
  penaltyInnerCount_eq_zero _ _ initial_norm.le

theorem unprojected : penaltyInnerIterate (shift 2) 1 1 1 1 0 1 () ∉ secondOrderCone ℝ := by
  rw [penaltyInnerIterate_succ (n := 0), penaltyInnerIterate_zero, penaltyInnerStep, initial_map]
  norm_num [e, socUnit]

theorem count_two : penaltyInnerCount (shift 2) 1 1 1 1 (3 / 4) 0 = 2 := by
  have h (n : ℕ) := penaltyInnerCount_le_iff (m := 1) (L := 1) (α := 1) (η := 3 / 4)
    one_pos (by norm_num) one_pos (by norm_num) (shift 2) 1 0 n
  simp only [initial_norm, mul_one] at h
  have hq : penaltyInnerFactor 1 1 1 ^ 2 = 3 / 4 := by
    rw [penaltyInnerFactor, Real.sq_sqrt] <;> norm_num
  have hq1 : 3 / 4 < penaltyInnerFactor 1 1 1 := by
    obtain ⟨hp, ht⟩ := penaltyInnerFactor_mem_Ioo (m := 1) (L := 1) one_pos (by norm_num) one_pos
    rw [← hq, sq]
    exact mul_lt_of_lt_one_left hp ht
  have hu := (h 2).mpr hq.le
  have hlo := mt (h 1).mp (by simpa only [pow_one] using hq1.not_ge)
  omega

theorem two_step_residual :
    let x := penaltyInnerIterate (shift 2) 1 1 1 1 0 2
    ∀ i, ‖shift 2 x i - socPowerPenalty sqrtNegSmoothing 1 1 (x i)‖ ≤ 3 / 4 := by
  simpa only [count_two, one_smul] using
    penaltyInnerIterate_spec (strong 2) (lip 2) one_pos (by norm_num) (α := 1) one_pos
      (η := 3 / 4) (by norm_num) 1 0

end

end Optimlib.Examples.PenaltyInner

#print axioms Optimlib.norm_socSpectralMap_sq
#print axioms Optimlib.norm_socSpectralMap_sub_sq
#print axioms Optimlib.lipschitzWith_one_socSpectralMap
#print axioms Optimlib.isFirmlyNonexpansive_neg_socPowerPenalty_sqrtNegSmoothing
#print axioms Optimlib.lipschitzWith_neg_socPowerPenalty_sqrtNegSmoothing
#print axioms Optimlib.inner_neg_socPowerPenalty_sub_nonneg
#print axioms Optimlib.IsStronglyMonotoneOn.uniformBlockP
#print axioms Optimlib.existsUnique_socComplementarity_of_stronglyMonotone
#print axioms Optimlib.penaltyInnerMap
#print axioms Optimlib.penaltyInnerMap_apply
#print axioms Optimlib.IsStronglyMonotoneOn.penaltyInnerMap
#print axioms Optimlib.lipschitzWith_penaltyInnerMap
#print axioms Optimlib.penaltyInnerFactor
#print axioms Optimlib.penaltyInnerFactor_mem_Ioo
#print axioms Optimlib.penaltyInnerStep
#print axioms Optimlib.penaltyInnerStep_sub_le
#print axioms Optimlib.penaltyInnerIterate
#print axioms Optimlib.penaltyInnerIterate_zero
#print axioms Optimlib.penaltyInnerIterate_succ
#print axioms Optimlib.penaltyInnerCount
#print axioms Optimlib.penaltyInnerCount_eq_zero
#print axioms Optimlib.penaltyInnerCount_le_iff
#print axioms Optimlib.norm_penaltyInnerMap_step_le
#print axioms Optimlib.norm_penaltyInnerMap_iterate_le
#print axioms Optimlib.norm_penaltyInnerMap_iterate_le_of_count_le
#print axioms Optimlib.penaltyInnerIterate_spec
#print axioms Optimlib.Examples.PenaltyInner.two_blocks
#print axioms Optimlib.Examples.PenaltyInner.zero_axis_bound
#print axioms Optimlib.Examples.PenaltyInner.original
#print axioms Optimlib.Examples.PenaltyInner.initial_exact
#print axioms Optimlib.Examples.PenaltyInner.initial_threshold
#print axioms Optimlib.Examples.PenaltyInner.unprojected
#print axioms Optimlib.Examples.PenaltyInner.count_two
#print axioms Optimlib.Examples.PenaltyInner.two_step_residual
