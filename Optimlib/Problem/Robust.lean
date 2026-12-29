/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Optimlib.Convex.Conjugate
public import Optimlib.Problem.Basic

/-!
# Robust linear inequalities

Each row must hold for every coefficient in its uncertainty set. We compute the
support of balls and boxes. For finitely many box rows and a linear objective,
one shared vector of auxiliary variables gives an LP. The value identities do
not require a linear objective, feasibility, or attainment.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Universal feasibility, with one uncertainty set per row. -/
def robustFeasible (U : I → Set H) (b : I → ℝ) : Set H :=
  {x | ∀ i, ∀ a ∈ U i, ⟪a, x⟫ ≤ b i}

section Support

variable {U : Set H} {x : H} {b : ℝ}

/-- This criterion includes empty and unbounded uncertainty sets. -/
theorem supportFunction_le_coe_iff :
    supportFunction U x ≤ (b : EReal) ↔ ∀ a ∈ U, ⟪a, x⟫ ≤ b := by
  simp only [supportFunction, iSup₂_le_iff, EReal.coe_le_coe_iff, real_inner_comm x]

theorem mem_robustFeasible_iff {S : I → Set H} {d : I → ℝ} :
    x ∈ robustFeasible S d ↔ ∀ i, supportFunction (S i) x ≤ (d i : EReal) :=
  forall_congr' fun _ => supportFunction_le_coe_iff.symm

/-- Pull the uncertain part of an affine coefficient back through the adjoint. -/
theorem robustAffine_iff_supportFunction_le [CompleteSpace H]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (a : H) (A : E →L[ℝ] H) (S : Set E) (x : H) (b : ℝ) :
    (∀ u ∈ S, ⟪a + A u, x⟫ ≤ b) ↔
      supportFunction S (A.adjoint x) ≤ (↑(b - ⟪a, x⟫) : EReal) := by
  simp only [supportFunction_le_coe_iff, A.adjoint_inner_right, inner_add_left,
    le_sub_iff_add_le']

private theorem supportFunction_eq_of_attained {a : H} (ha : a ∈ U) (heq : ⟪a, x⟫ = b)
    (hle : ∀ z ∈ U, ⟪z, x⟫ ≤ b) : supportFunction U x = (b : EReal) := by
  refine le_antisymm (supportFunction_le_coe_iff.mpr hle) ?_
  rw [← heq, real_inner_comm]
  exact le_iSup₂ (f := fun z (_ : z ∈ U) => (⟪x, z⟫ : EReal)) a ha

end Support

section Ball

open NormedSpace

variable {r : ℝ}

/-- The maximizing perturbation points along `x`. At `x = 0` take the center. -/
theorem closedBall_worstCoefficient (a x : H) (hr : 0 ≤ r) :
    a + r • normalize x ∈ Metric.closedBall a r ∧
      ⟪a + r • normalize x, x⟫ = ⟪a, x⟫ + r * ‖x‖ := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hr, inner_add_left, real_inner_smul_left]
  by_cases hx : x = 0
  · simp [hx, hr]
  rw [norm_normalize hx, mul_one, NormedSpace.normalize, real_inner_smul_left,
    real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)]
  exact ⟨le_rfl, rfl⟩

theorem supportFunction_closedBall (a x : H) (hr : 0 ≤ r) :
    supportFunction (Metric.closedBall a r) x = (↑(⟪a, x⟫ + r * ‖x‖) : EReal) := by
  obtain ⟨ha, heq⟩ := closedBall_worstCoefficient a x hr
  refine supportFunction_eq_of_attained ha heq fun z hz => ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  rw [← sub_le_iff_le_add', ← inner_sub_left]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

theorem robustClosedBall_iff (a x : H) (b : ℝ) (hr : 0 ≤ r) :
    (∀ z ∈ Metric.closedBall a r, ⟪z, x⟫ ≤ b) ↔ ⟪a, x⟫ + r * ‖x‖ ≤ b := by
  rw [← supportFunction_le_coe_iff, supportFunction_closedBall a x hr, EReal.coe_le_coe_iff]

variable [CompleteSpace H]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An affine perturbation only contributes through the adjoint, even for singular maps. -/
theorem robustAffineBall_iff (a : H) (A : E →L[ℝ] H) (x : H) (b : ℝ) (hr : 0 ≤ r) :
    (∀ u ∈ Metric.closedBall 0 r, ⟪a + A u, x⟫ ≤ b) ↔ ⟪a, x⟫ + r * ‖A.adjoint x‖ ≤ b := by
  rw [robustAffine_iff_supportFunction_le, supportFunction_closedBall _ _ hr,
    inner_zero_left, zero_add, EReal.coe_le_coe_iff, le_sub_iff_add_le']

/-- Containment of an affine image of a ball in a half-space with normal `a`. -/
theorem affineBall_subset_halfspace_iff (d : H) (B : E →L[ℝ] H) (a : H) (b : ℝ) (hr : 0 ≤ r) :
    (fun u => d + B u) '' Metric.closedBall 0 r ⊆ {y | ⟪a, y⟫ ≤ b} ↔
      ⟪a, d⟫ + r * ‖B.adjoint a‖ ≤ b := by
  rw [Set.subset_def, Set.forall_mem_image]
  simpa only [Set.mem_ofPred_eq, real_inner_comm a] using robustAffineBall_iff d B a b hr

end Ball

section Box

variable {ι : Type*} [Fintype ι]
local notation "X" => EuclideanSpace ℝ ι

/-- Independent coordinate errors with half-widths `r j`. -/
def coefficientBox (a r : X) : Set X := {z | ∀ j, |z j - a j| ≤ r j}

/-- Select the upper endpoint in a nonnegative direction and the lower endpoint otherwise. -/
noncomputable def boxWorstCoefficient (a r x : X) : X :=
  WithLp.toLp 2 fun j => a j + if 0 ≤ x j then r j else -r j

variable {r : EuclideanSpace ℝ ι}

theorem coefficientBox_worstCoefficient (a x : X) (hr : ∀ j, 0 ≤ r j) :
    boxWorstCoefficient a r x ∈ coefficientBox a r ∧
      ⟪boxWorstCoefficient a r x, x⟫ = ⟪a, x⟫ + ∑ j, r j * |x j| := by
  constructor
  · intro j
    by_cases hx : 0 ≤ x j <;> simp [boxWorstCoefficient, hx, abs_of_nonneg (hr j)]
  · simp only [PiLp.inner_apply, Real.inner_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hx : 0 ≤ x j
    · simp [boxWorstCoefficient, hx, add_mul, abs_of_nonneg hx]
    · simp [boxWorstCoefficient, hx, add_mul, abs_of_neg (lt_of_not_ge hx)]

theorem supportFunction_coefficientBox (a x : X) (hr : ∀ j, 0 ≤ r j) :
    supportFunction (coefficientBox a r) x = (↑(⟪a, x⟫ + ∑ j, r j * |x j|) : EReal) := by
  obtain ⟨ha, heq⟩ := coefficientBox_worstCoefficient a x hr
  refine supportFunction_eq_of_attained ha heq fun z hz => ?_
  rw [← sub_le_iff_le_add', ← inner_sub_left, PiLp.inner_apply]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Real.inner_apply, PiLp.sub_apply]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hz j) (abs_nonneg _)

theorem robustBox_iff (a x : X) (b : ℝ) (hr : ∀ j, 0 ≤ r j) :
    (∀ z ∈ coefficientBox a r, ⟪z, x⟫ ≤ b) ↔ ⟪a, x⟫ + ∑ j, r j * |x j| ≤ b := by
  rw [← supportFunction_le_coe_iff, supportFunction_coefficientBox a x hr, EReal.coe_le_coe_iff]

/-- The two linear bounds on each `t j` are shared by all rows. -/
def boxLPFeasible (a r : I → X) (b : I → ℝ) : Set (X × (ι → ℝ)) :=
  {p | (∀ j, p.1 j ≤ p.2 j ∧ -p.1 j ≤ p.2 j) ∧
    ∀ i, ⟪a i, p.1⟫ + ∑ j, r i j * p.2 j ≤ b i}

variable (a : I → EuclideanSpace ℝ ι) {ρ : I → EuclideanSpace ℝ ι} (b : I → ℝ)

theorem mem_robustFeasible_box_iff (hr : ∀ i j, 0 ≤ ρ i j) (x : X) :
    x ∈ robustFeasible (fun i => coefficientBox (a i) (ρ i)) b ↔
      ∃ t, (x, t) ∈ boxLPFeasible a ρ b := by
  constructor
  · intro hx
    exact ⟨fun j => |x j|, fun j => abs_le'.mp le_rfl,
      fun i => (robustBox_iff (a i) x (b i) (hr i)).mp (hx i)⟩
  · rintro ⟨t, ht, h⟩ i
    apply (robustBox_iff (a i) x (b i) (hr i)).mpr
    refine le_trans (add_le_add_right (Finset.sum_le_sum fun j _ => ?_) _) (h i)
    exact mul_le_mul_of_nonneg_left (abs_le'.mpr (ht j)) (hr i j)

theorem robustFeasible_box (hr : ∀ i j, 0 ≤ ρ i j) :
    robustFeasible (fun i => coefficientBox (a i) (ρ i)) b = Prod.fst '' boxLPFeasible a ρ b := by
  ext x
  rw [mem_robustFeasible_box_iff a b hr]
  exact ⟨fun ⟨t, ht⟩ => ⟨(x, t), ht, rfl⟩, fun ⟨(_, t), ht, rfl⟩ => ⟨t, ht⟩⟩

theorem robustBox_values (hr : ∀ i j, 0 ≤ ρ i j) (f : X → ℝ) :
    f '' robustFeasible (fun i => coefficientBox (a i) (ρ i)) b =
      (fun p => f p.1) '' boxLPFeasible a ρ b := by
  rw [robustFeasible_box a b hr, Set.image_image]

theorem robustBox_optimalValue (hr : ∀ i j, 0 ≤ ρ i j) (f : X → ℝ) :
    optimalValue f (robustFeasible (fun i => coefficientBox (a i) (ρ i)) b) =
      optimalValue (fun p => f p.1) (boxLPFeasible a ρ b) := by
  rw [robustFeasible_box a b hr, optimalValue, iInf_image]
  rfl

end Box

end Optimlib
