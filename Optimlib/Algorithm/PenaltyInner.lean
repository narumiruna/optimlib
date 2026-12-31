module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Optimlib.Algorithm.PenaltyStep
public import Optimlib.Cone.Product
public import Optimlib.Cone.SecondOrder.SmoothingLipschitz
public import Optimlib.Variational.StrongVI

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped RealInnerProductSpace NNReal

namespace Optimlib

variable {ι : Type*} [Fintype ι] {m μ α η : ℝ} {L : ℝ≥0}

theorem IsStronglyMonotoneOn.uniformBlockP [Nonempty ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {F : PiLp 2 H → PiLp 2 H} (hm : IsStronglyMonotoneOn Set.univ F m) :
    UniformBlockP F (m / Fintype.card ι) 2 := by
  intro x y
  have hc : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have h := hm x (Set.mem_univ _) y (Set.mem_univ _)
  rw [real_inner_comm, PiLp.inner_apply] at h
  have hs : ∑ _i : ι, m / Fintype.card ι * ‖x - y‖ ^ (2 : ℝ) ≤
      ∑ i, ⟪x i - y i, F x i - F y i⟫ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hc,
      Real.rpow_two]
    exact h
  simpa only [Finset.mem_univ, true_and] using Finset.exists_le_of_sum_le Finset.univ_nonempty hs

variable {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

local notation "X" => PiLp 2 (fun i => WithLp 2 (ℝ × E i))

theorem existsUnique_socComplementarity_of_stronglyMonotone [∀ i, CompleteSpace (E i)] {F : X → X}
    (hm : IsStronglyMonotoneOn Set.univ F m) (hl : LipschitzWith L F) (hm0 : 0 < m) :
    ∃! p : X, ∀ i, (p i, F p i) ∈ socComplementaritySet (E i) := by
  let K := productCone (fun i => secondOrderCone (E i))
  have h (p : X) : IsVISolution (K : Set X) F p ↔
      ∀ i, (p i, F p i) ∈ socComplementaritySet (E i) := by
    rw [isVISolution_iff_coneProjection_eq K one_pos, one_smul]
    simp only [mem_socComplementaritySet_iff]
    constructor
    · intro he i
      simpa only [K, coneProjection_productCone_apply, PiLp.sub_apply] using
        congrArg (fun z : X => z i) he
    · intro he
      apply PiLp.ext
      intro i
      simpa only [K, coneProjection_productCone_apply, PiLp.sub_apply] using he i
  obtain ⟨p, hp, hu⟩ := existsUnique_viSolution_of_stronglyMonotone ⟨0, K.zero_mem⟩ K.isClosed
    K.convex (fun x _ y _ => hm x (Set.mem_univ _) y (Set.mem_univ _)) hl.lipschitzOnWith hm0
  exact ⟨p, (h p).mp hp, fun y hy => hu y ((h y).mpr hy)⟩

def penaltyInnerMap (F : X → X) (μ α : ℝ) (x : X) : X :=
  F x + α • WithLp.toLp 2 (fun i => -socPowerPenalty sqrtNegSmoothing μ 1 (x i))

omit [Fintype ι] in
theorem penaltyInnerMap_apply (F : X → X) (μ α : ℝ) (x : X) (i : ι) :
    penaltyInnerMap F μ α x i = F x i - α • socPowerPenalty sqrtNegSmoothing μ 1 (x i) := by
  simp [penaltyInnerMap, sub_eq_add_neg]

private theorem firmlyNonexpansive_neg_penalty (μ : ℝ) :
    IsFirmlyNonexpansive (fun x : X =>
      WithLp.toLp 2 (fun i => -socPowerPenalty sqrtNegSmoothing μ 1 (x i))) := by
  intro x y
  rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply]
  exact Finset.sum_le_sum fun i _ =>
    isFirmlyNonexpansive_neg_socPowerPenalty_sqrtNegSmoothing μ (x i) (y i)

theorem IsStronglyMonotoneOn.penaltyInnerMap {F : X → X} (hm : IsStronglyMonotoneOn Set.univ F m)
    (hα : 0 ≤ α) (μ : ℝ) : IsStronglyMonotoneOn Set.univ (penaltyInnerMap F μ α) m := by
  intro x hx y hy
  unfold Optimlib.penaltyInnerMap
  rw [add_sub_add_comm, ← smul_sub, inner_add_left, real_inner_smul_left]
  exact (hm x hx y hy).trans (le_add_of_nonneg_right (mul_nonneg hα
    ((sq_nonneg _).trans (firmlyNonexpansive_neg_penalty μ x y))))

theorem lipschitzWith_penaltyInnerMap {F : X → X} (hl : LipschitzWith L F) (hα : 0 ≤ α) (μ : ℝ) :
    LipschitzWith (L + ⟨α, hα⟩) (penaltyInnerMap F μ α) := by
  have h := hl.add ((lipschitzWith_smul α).comp
    (firmlyNonexpansive_neg_penalty (E := E) μ).lipschitz)
  rwa [Real.nnNorm_of_nonneg hα, mul_one] at h

def penaltyInnerFactor (m : ℝ) (L : ℝ≥0) (α : ℝ) : ℝ :=
  Real.sqrt (1 - m ^ 2 / ((L : ℝ) + α) ^ 2)

theorem penaltyInnerFactor_mem_Ioo (hm0 : 0 < m) (hmL : m ≤ L) (hα : 0 < α) :
    penaltyInnerFactor m L α ∈ Set.Ioo (0 : ℝ) 1 := by
  have hM : m < (L : ℝ) + α := hmL.trans_lt (lt_add_of_pos_right _ hα)
  have hM2 := sq_pos_of_pos (hm0.trans hM)
  refine ⟨Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one hM2).mpr
    (pow_lt_pow_left₀ hM hm0.le (by decide)))), (Real.sqrt_lt' one_pos).mpr ?_⟩
  rw [one_pow]
  exact sub_lt_self _ (div_pos (sq_pos_of_pos hm0) hM2)

def penaltyInnerStep (F : X → X) (m : ℝ) (L : ℝ≥0) (μ α : ℝ) (z : X) : X :=
  z - (m / ((L : ℝ) + α) ^ 2) • penaltyInnerMap F μ α z

def penaltyInnerIterate (F : X → X) (m : ℝ) (L : ℝ≥0) (μ α : ℝ) (z : X) (n : ℕ) : X :=
  (penaltyInnerStep F m L μ α)^[n] z

omit [Fintype ι] in
theorem penaltyInnerIterate_zero (F : X → X) (m : ℝ) (L : ℝ≥0) (μ α : ℝ) (z : X) :
    penaltyInnerIterate F m L μ α z 0 = z := rfl

omit [Fintype ι] in
theorem penaltyInnerIterate_succ (F : X → X) (m : ℝ) (L : ℝ≥0) (μ α : ℝ) (z : X) (n : ℕ) :
    penaltyInnerIterate F m L μ α z (n + 1) =
      penaltyInnerStep F m L μ α (penaltyInnerIterate F m L μ α z n) :=
  Function.iterate_succ_apply' _ _ _

def penaltyInnerCount (F : X → X) (m : ℝ) (L : ℝ≥0) (μ α η : ℝ) (z : X) : ℕ :=
  let r := ‖penaltyInnerMap F μ α z‖
  if r ≤ η then 0 else ⌈Real.log (η / r) / Real.log (penaltyInnerFactor m L α)⌉₊

theorem penaltyInnerCount_eq_zero {F : X → X} {z : X} (m : ℝ) (L : ℝ≥0)
    (h : ‖penaltyInnerMap F μ α z‖ ≤ η) : penaltyInnerCount F m L μ α η z = 0 := by
  simp only [penaltyInnerCount, ite_eq_left h]

theorem penaltyInnerCount_le_iff (hm0 : 0 < m) (hmL : m ≤ L) (hα : 0 < α) (hη : 0 < η)
    (F : X → X) (μ : ℝ) (z : X) (n : ℕ) :
    penaltyInnerCount F m L μ α η z ≤ n ↔
      penaltyInnerFactor m L α ^ n * ‖penaltyInnerMap F μ α z‖ ≤ η := by
  obtain ⟨hq, hq1⟩ := penaltyInnerFactor_mem_Ioo hm0 hmL hα
  by_cases h : ‖penaltyInnerMap F μ α z‖ ≤ η
  · rw [penaltyInnerCount_eq_zero m L h]
    exact iff_of_true (Nat.zero_le _) ((mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ hq.le hq1.le)).trans h)
  have hr := hη.trans (lt_of_not_ge h)
  simp only [penaltyInnerCount, ite_eq_right h]
  rw [Nat.ceil_le, div_le_iff_of_neg (Real.log_neg hq hq1), ← Real.log_pow,
    Real.log_le_log_iff (pow_pos hq n) (div_pos hη hr), le_div_iff₀ hr]

variable [∀ i, CompleteSpace (E i)]

theorem penaltyInnerStep_sub_le {F : X → X} (hm : IsStronglyMonotoneOn Set.univ F m)
    (hl : LipschitzWith L F) (hm0 : 0 < m) (hmL : m ≤ L) (hα : 0 < α) (μ : ℝ) (x y : X) :
    ‖penaltyInnerStep F m L μ α x - penaltyInnerStep F m L μ α y‖ ≤
      penaltyInnerFactor m L α * ‖x - y‖ := by
  have hM : m ≤ (L : ℝ) + α := hmL.trans (le_add_of_nonneg_right hα.le)
  have hM0 := hm0.trans_le hM
  have ht := div_pos hm0 (sq_pos_of_pos hM0)
  have h := viStep_sub_le Set.univ_nonempty isClosed_univ convex_univ (hm.penaltyInnerMap hα.le μ)
    (lipschitzWith_penaltyInnerMap hl hα.le μ).lipschitzOnWith hm0 hM ht
    (Set.mem_univ x) (Set.mem_univ y)
  have he : viFactor m ((L : ℝ) + α) (m / ((L : ℝ) + α) ^ 2) = penaltyInnerFactor m L α := by
    unfold viFactor penaltyInnerFactor
    congr 1
    field_simp
    ring
  rw [← he]
  simpa only [viStep, metricProjection_of_mem _ _ _ (Set.mem_univ _), penaltyInnerStep] using! h

theorem norm_penaltyInnerMap_step_le {F : X → X} (hm : IsStronglyMonotoneOn Set.univ F m)
    (hl : LipschitzWith L F) (hm0 : 0 < m) (hmL : m ≤ L) (hα : 0 < α) (μ : ℝ) (z : X) :
    ‖penaltyInnerMap F μ α (penaltyInnerStep F m L μ α z)‖ ≤
      penaltyInnerFactor m L α * ‖penaltyInnerMap F μ α z‖ := by
  have ht : 0 < m / ((L : ℝ) + α) ^ 2 := by positivity
  have he (x : X) : ‖x - penaltyInnerStep F m L μ α x‖ =
      m / ((L : ℝ) + α) ^ 2 * ‖penaltyInnerMap F μ α x‖ := by
    rw [penaltyInnerStep, sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht.le]
  have h := penaltyInnerStep_sub_le hm hl hm0 hmL hα μ z (penaltyInnerStep F m L μ α z)
  rw [he, he, mul_left_comm] at h
  exact le_of_mul_le_mul_left h ht

theorem norm_penaltyInnerMap_iterate_le {F : X → X} (hm : IsStronglyMonotoneOn Set.univ F m)
    (hl : LipschitzWith L F) (hm0 : 0 < m) (hmL : m ≤ L) (hα : 0 < α) (μ : ℝ) (z : X) (n : ℕ) :
    ‖penaltyInnerMap F μ α (penaltyInnerIterate F m L μ α z n)‖ ≤
      penaltyInnerFactor m L α ^ n * ‖penaltyInnerMap F μ α z‖ := by
  induction n with
  | zero => simp only [penaltyInnerIterate_zero, pow_zero, one_mul, le_refl]
  | succ n ih =>
    rw [penaltyInnerIterate_succ, pow_succ', mul_assoc]
    exact (norm_penaltyInnerMap_step_le hm hl hm0 hmL hα μ _).trans
      (mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _))

theorem norm_penaltyInnerMap_iterate_le_of_count_le {F : X → X}
    (hm : IsStronglyMonotoneOn Set.univ F m)
    (hl : LipschitzWith L F) (hm0 : 0 < m) (hmL : m ≤ L) (hα : 0 < α) (hη : 0 < η)
    {z : X} {n : ℕ} (hn : penaltyInnerCount F m L μ α η z ≤ n) :
    ‖penaltyInnerMap F μ α (penaltyInnerIterate F m L μ α z n)‖ ≤ η :=
  (norm_penaltyInnerMap_iterate_le hm hl hm0 hmL hα μ z n).trans
    ((penaltyInnerCount_le_iff hm0 hmL hα hη F μ z n).mp hn)

theorem penaltyInnerIterate_spec {F : X → X} (hm : IsStronglyMonotoneOn Set.univ F m)
    (hl : LipschitzWith L F) (hm0 : 0 < m) (hmL : m ≤ L) (hα : 0 < α) (hη : 0 < η)
    (μ : ℝ) (z : X) :
    let x := penaltyInnerIterate F m L μ α z (penaltyInnerCount F m L μ α η z)
    ∀ i, ‖F x i - α • socPowerPenalty sqrtNegSmoothing μ 1 (x i)‖ ≤ η := by
  intro x i
  rw [← penaltyInnerMap_apply]
  exact (PiLp.norm_apply_le (penaltyInnerMap F μ α x) i).trans
    (norm_penaltyInnerMap_iterate_le_of_count_le hm hl hm0 hmL hα hη le_rfl)

end Optimlib
