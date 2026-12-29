/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.Entropy
public import Optimlib.Optimality.DomainKKT
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Water-filling on finitely many channels

The negative sum of logarithms is strictly convex on the domain where every
argument is positive. The common level determines a KKT certificate for
unit total power, including channels exactly at the threshold.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.WaterFilling

variable {ι : Type*} [Fintype ι]

/-- Common positive domain of the logarithms. -/
def domain (α : ι → ℝ) : Set (EuclideanSpace ℝ ι) := {x | ∀ i, 0 < α i + x i}

/-- Minimize the negative of the total logarithmic utility. -/
noncomputable def objective (α : ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  -∑ i, Real.log (α i + x i)

/-- Power assigned to each channel at level `w`. -/
noncomputable def allocation (α : ι → ℝ) (w : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => max 0 (w - α i)

/-- Multipliers for the inequalities `-xᵢ ≤ 0`, with budget multiplier `1 / w`. -/
noncomputable def multiplier (α : ι → ℝ) (w : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => 1 / w - 1 / (α i + allocation α w i)

variable {α : ι → ℝ} {x : EuclideanSpace ℝ ι} {w : ℝ}

omit [Fintype ι] in
private theorem affine_coord (α : ι → ℝ) (i : ι) (x y : EuclideanSpace ℝ ι)
    {a b : ℝ} (hab : a + b = 1) :
    α i + (a • x + b • y) i = a • (α i + x i) + b • (α i + y i) := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination -α i * hab

/-- Distinct allocations differ in at least one strictly concave log term. -/
theorem strictConvexOn_objective (α : ι → ℝ) : StrictConvexOn ℝ (domain α) (objective α) := by
  apply StrictConcaveOn.neg (f := fun x : EuclideanSpace ℝ ι => ∑ i, Real.log (α i + x i))
  constructor
  · intro x hx y hy a b ha hb hab i
    rw [affine_coord α i x y hab]
    exact (convex_Ioi (𝕜 := ℝ) (0 : ℝ)) (hx i) (hy i) ha hb hab
  · intro x hx y hy hne a b ha hb hab
    obtain ⟨i, hi⟩ := not_forall.mp (mt PiLp.ext hne)
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, affine_coord α _ x y hab]
    refine Finset.sum_lt_sum (fun j _ => strictConcaveOn_log_Ioi.concaveOn.2
      (hx j) (hy j) ha.le hb.le hab) ⟨i, Finset.mem_univ i, ?_⟩
    exact strictConcaveOn_log_Ioi.2 (hx i) (hy i) (fun h => hi (add_left_cancel h)) ha hb hab

/-- The ambient gradient at every point with positive log arguments. -/
theorem hasGradientAt_objective (hx : x ∈ domain α) :
    HasGradientAt (objective α) (WithLp.toLp 2 fun i => -(1 / (α i + x i))) x := by
  have hd (i : ι) : HasFDerivAt (fun y : EuclideanSpace ℝ ι => Real.log (α i + y i))
      ((α i + x i)⁻¹ • EuclideanSpace.proj i) x :=
    (((EuclideanSpace.proj i).hasFDerivAt).const_add (α i)).log (hx i).ne'
  rw [hasGradientAt_iff_hasFDerivAt]
  have he : InnerProductSpace.toDual ℝ _
      (WithLp.toLp 2 (fun i => -(1 / (α i + x i))) : EuclideanSpace ℝ ι) =
      -∑ i, (α i + x i)⁻¹ • EuclideanSpace.proj i := by
    ext y
    simp [PiLp.inner_apply, EuclideanSpace.proj, mul_comm]
  rw [he]
  exact (HasFDerivAt.fun_sum fun i _ => hd i).fun_neg

private theorem active_channel (hw : ∑ i, allocation α w i = 1) : ∃ i, α i < w := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.trans_ne one_ne_zero)
  exact ⟨i, lt_of_not_ge fun h => hi (max_eq_left (sub_nonpos.mpr h))⟩

private theorem sum_lt_of_level (hw : ∑ i, allocation α w i = 1) {v : ℝ} (hv : w < v) :
    ∑ i, allocation α w i < ∑ i, allocation α v i := by
  obtain ⟨i, hi⟩ := active_channel hw
  refine Finset.sum_lt_sum (fun j _ => max_le_max le_rfl (sub_le_sub hv.le (le_refl (α j))))
    ⟨i, Finset.mem_univ i, ?_⟩
  change max 0 (w - α i) < max 0 (v - α i)
  rw [max_eq_right (sub_nonneg.mpr hi.le)]
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- Total power is continuous and increases strictly once any channel is active. -/
theorem existsUnique_level [Nonempty ι] (hα : ∀ i, 0 < α i) :
    ∃! w : ℝ, ∑ i, allocation α w i = 1 := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hc : Continuous (fun t => ∑ i, allocation α t i) := continuous_finsetSum _ fun i _ =>
    continuous_const.max (continuous_id.sub continuous_const)
  have h₀ : ∑ i, allocation α 0 i ≤ 1 := by
    have hz (i : ι) : allocation α 0 i = 0 := max_eq_left (sub_nonpos.mpr (hα i).le)
    simp [hz]
  have h₁ : 1 ≤ ∑ i, allocation α (1 + α j) i := by
    have h : 1 ≤ allocation α (1 + α j) j := by simp [allocation]
    exact h.trans (Finset.single_le_sum (f := fun i => allocation α (1 + α j) i)
      (fun i _ => le_max_left _ _) (Finset.mem_univ j))
  obtain ⟨w, _, hw⟩ := intermediate_value_Icc (add_pos one_pos (hα j)).le hc.continuousOn
    (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨h₀, h₁⟩)
  refine ⟨w, hw, fun v hv => ?_⟩
  rcases lt_trichotomy v w with h | h | h
  · exact False.elim ((sum_lt_of_level hv h).ne (hv.trans hw.symm))
  · exact h
  · exact False.elim ((sum_lt_of_level hw h).ne (hw.trans hv.symm))

theorem level_pos (hα : ∀ i, 0 < α i) (hw : ∑ i, allocation α w i = 1) : 0 < w := by
  obtain ⟨i, hi⟩ := active_channel hw
  exact (hα i).trans hi

omit [Fintype ι] in
theorem multiplier_nonneg (hw : 0 < w) (α : ι → ℝ) : 0 ≤ multiplier α w := by
  intro i
  apply sub_nonneg.mpr
  apply one_div_le_one_div_of_le hw
  exact sub_le_iff_le_add'.mp (le_max_right 0 (w - α i))

omit [Fintype ι] in
theorem complementary (α : ι → ℝ) (w : ℝ) (i : ι) :
    multiplier α w i * allocation α w i = 0 := by
  rcases le_total w (α i) with h | h
  · rw [show allocation α w i = 0 from max_eq_left (sub_nonpos.mpr h), mul_zero]
  · have he : α i + allocation α w i = w := by
      rw [show allocation α w i = w - α i from max_eq_right (sub_nonneg.mpr h)]
      ring
    simp [multiplier, he]

theorem simplex_subset_domain (hα : ∀ i, 0 < α i) : probabilitySimplex ι ⊆ domain α :=
  fun _ hx i => add_pos_of_pos_of_nonneg (hα i) (hx.1 i)

/-- The single affine equality sums the allocated power. -/
noncomputable def budget (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ Unit :=
  (innerSL ℝ (WithLp.toLp 2 (fun _ : ι => (1 : ℝ)) : EuclideanSpace ℝ ι)).smulRight
    (WithLp.toLp 2 fun _ => 1)

private theorem budget_apply (x : EuclideanSpace ℝ ι) (u : Unit) : budget ι x u = ∑ i, x i := by
  simp [budget, PiLp.inner_apply]

/-- With positive offsets the simplex lies entirely inside the log domain. -/
theorem feasibleSet_eq (hα : ∀ i, 0 < α i) :
    Mixed.feasibleSet (domain α) (Empty.elim : Empty → EuclideanSpace ℝ ι → ℝ)
      (-ContinuousLinearMap.id ℝ _) 0 (budget ι) (WithLp.toLp 2 fun _ => 1) =
      probabilitySimplex ι := by
  ext y
  constructor
  · rintro ⟨_, ⟨hi, he⟩, _⟩
    have h := congrArg (fun z : EuclideanSpace ℝ Unit => z ()) he
    exact ⟨neg_nonpos.mp hi, by simpa [budget_apply] using h⟩
  · intro hy
    exact ⟨simplex_subset_domain hα hy, ⟨neg_nonpos.mpr hy.1,
      PiLp.ext fun u => (budget_apply y u).trans hy.2⟩, fun i => i.elim⟩

private theorem lagrangian_minimum (hx : x ∈ domain α)
    {μ : EuclideanSpace ℝ ι} {ν : ℝ} (hs : ∀ i, μ i = ν - 1 / (α i + x i)) :
    IsMinOn (Mixed.lagrangian (objective α) (Empty.elim : Empty → EuclideanSpace ℝ ι → ℝ)
      (-ContinuousLinearMap.id ℝ _) 0 (budget ι) (WithLp.toLp 2 fun _ => 1) 0 μ
        (WithLp.toLp 2 fun _ => ν)) (domain α) x := by
  let e : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ => 1
  have hg : gradient (objective α) x = μ - ν • e := by
    rw [(hasGradientAt_objective hx).gradient]
    exact PiLp.ext fun i => by simp [e, hs]
  have he (y : EuclideanSpace ℝ ι) :
      ⟪(WithLp.toLp 2 (fun _ => ν) : EuclideanSpace ℝ Unit),
        budget ι y - WithLp.toLp 2 (fun _ => 1)⟫ = ν * (⟪e, y⟫ - 1) := by
    simp [PiLp.inner_apply, budget_apply, e, mul_comm]
  refine isMinOn_iff.mpr fun y hy => ?_
  have h := add_inner_gradient_le_of_convexOn (strictConvexOn_objective α).convexOn
    hx hy (hasGradientAt_objective hx).differentiableAt
  rw [hg, inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right] at h
  simp only [Mixed.lagrangian, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    show ∀ z : EuclideanSpace ℝ ι, (-ContinuousLinearMap.id ℝ _) z = -z from fun _ => rfl,
    sub_zero, inner_neg_right, he]
  linarith

/-- The budget multiplier is positive; the channel multipliers have the
sign for the rows of the negative identity. -/
theorem kkt (hα : ∀ i, 0 < α i) (hw : ∑ i, allocation α w i = 1) :
    Mixed.KKT (domain α) (objective α) (Empty.elim : Empty → EuclideanSpace ℝ ι → ℝ)
      (-ContinuousLinearMap.id ℝ _) 0 (budget ι) (WithLp.toLp 2 fun _ => 1)
      (allocation α w) 0 (multiplier α w) (WithLp.toLp 2 fun _ => 1 / w) := by
  have hx : allocation α w ∈ probabilitySimplex ι := ⟨fun _ => le_max_left _ _, hw⟩
  refine ⟨by rwa [feasibleSet_eq hα], le_rfl, multiplier_nonneg (level_pos hα hw) α,
    fun i => i.elim, fun i => ?_, lagrangian_minimum (simplex_subset_domain hα hx) (fun _ => rfl)⟩
  simp [complementary]

/-- The KKT allocation is the unique minimizer of negative utility. -/
theorem minimizers_eq_singleton (hα : ∀ i, 0 < α i) (hw : ∑ i, allocation α w i = 1) :
    minimizers (objective α) (probabilitySimplex ι) = {allocation α w} := by
  have hm := (kkt hα hw).mem_minimizers
  rw [feasibleSet_eq hα] at hm
  have hc := (strictConvexOn_objective α).subset (simplex_subset_domain hα)
    (convex_probabilitySimplex ι)
  ext y
  rw [Set.mem_singleton_iff]
  exact ⟨fun hy => hc.eq_of_isMinOn hy.2 hm.2 hy.1 hm.1, fun h => h.symm ▸ hm⟩

/-- The equivalent maximization problem, with the positive sum of logs. -/
theorem maximizer_iff (hα : ∀ i, 0 < α i) (hw : ∑ i, allocation α w i = 1) :
    x ∈ probabilitySimplex ι ∧
      IsMaxOn (fun y : EuclideanSpace ℝ ι => ∑ i, Real.log (α i + y i)) (probabilitySimplex ι) x ↔
        x = allocation α w := by
  rw [← Set.mem_singleton_iff, ← minimizers_eq_singleton hα hw, mem_minimizers_iff]
  simp [isMinOn_iff, isMaxOn_iff, objective]

end Optimlib.WaterFilling
