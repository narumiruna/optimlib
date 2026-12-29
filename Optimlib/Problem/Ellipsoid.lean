/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Optimlib.Convex.LogDet
public import Optimlib.Problem.Reformulation
public import Optimlib.Problem.Robust

/-!
# Enclosing and inscribed ellipsoids

The outer model uses an affine preimage of the closed unit ball. The inner model
uses an affine image. Positive definiteness is part of both parameter domains.
The volume reformulations preserve the solution sets, not the objective values.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric
open scoped RealInnerProductSpace

namespace Optimlib.Ellipsoid

variable {ι I : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι
local notation "S" => SymmetricMatrix ι
local notation "L" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)

/-- In the preimage parametrization `b` is the offset, not the center. -/
def outerSet (A : S) (b : E) : Set E := {x | ‖L A.toMatrix x + b‖ ≤ 1}

/-- In the image parametrization `d` is the center. -/
def innerSet (B : S) (d : E) : Set E :=
  (fun u => d + L B.toMatrix u) '' closedBall 0 1

/-- Positive definite parameters of ellipsoids containing `K`. -/
def outerFeasible (K : Set E) : Set (S × E) :=
  {p | p.1.toMatrix.PosDef ∧ K ⊆ outerSet p.1 p.2}

/-- Positive definite parameters of ellipsoids contained in `K`. -/
def innerFeasible (K : Set E) : Set (S × E) :=
  {p | p.1.toMatrix.PosDef ∧ innerSet p.1 p.2 ⊆ K}

/-- The real volume of the Euclidean closed unit ball. -/
def unitBallVolume (ι : Type*) [Fintype ι] : ℝ :=
  volume.real (closedBall (0 : EuclideanSpace ℝ ι) 1)

/-- The volume to minimize on `outerFeasible K`. -/
def outerVolume (p : S × E) : ℝ := volume.real (outerSet p.1 p.2)

/-- The volume to maximize on `innerFeasible K`. -/
def innerVolume (p : S × E) : ℝ := volume.real (innerSet p.1 p.2)

section Volume

/-- The unit ball has positive, finite measure before conversion to `ℝ`. -/
theorem volume_unitBall (ι : Type*) [Fintype ι] :
    0 < volume (closedBall (0 : EuclideanSpace ℝ ι) 1) ∧
      volume (closedBall (0 : EuclideanSpace ℝ ι) 1) < ⊤ :=
  ⟨measure_closedBall_pos _ _ zero_lt_one, measure_closedBall_lt_top⟩

theorem unitBallVolume_pos (ι : Type*) [Fintype ι] : 0 < unitBallVolume ι :=
  ENNReal.toReal_pos (volume_unitBall ι).1.ne' (volume_unitBall ι).2.ne

private theorem det_clm (A : S) :
    LinearMap.det (L A.toMatrix : E →ₗ[ℝ] E) = A.toMatrix.det :=
  LinearMap.det_toLpLin 2 A.toMatrix

/-- Translation does not affect the volume. Taking a preimage divides by the determinant. -/
theorem volume_outerSet {A : S} (hA : A.toMatrix.PosDef) (b : E) :
    volume (outerSet A b) = ENNReal.ofReal (unitBallVolume ι / A.toMatrix.det) := by
  let f := (L A.toMatrix).toLinearMap.equivOfDetNeZero ((det_clm A).trans_ne hA.det_pos.ne')
  have he : outerSet A b = f ⁻¹' ((fun y => y + b) ⁻¹' closedBall 0 1) := by
    ext x
    exact mem_closedBall_zero_iff.symm
  have hd : LinearMap.det (f : E →ₗ[ℝ] E) = A.toMatrix.det := det_clm A
  rw [he, Measure.addHaar_preimage_linearEquiv, LinearEquiv.det_coe_symm, hd,
    abs_of_pos (inv_pos.mpr hA.det_pos), measure_preimage_add_right, div_eq_mul_inv,
    mul_comm (unitBallVolume ι), ENNReal.ofReal_mul (inv_pos.mpr hA.det_pos).le,
    unitBallVolume, measureReal_def, ENNReal.ofReal_toReal (volume_unitBall ι).2.ne]

/-- Taking an affine image multiplies the unit ball volume by the determinant. -/
theorem volume_innerSet {B : S} (hB : B.toMatrix.PosDef) (d : E) :
    volume (innerSet B d) = ENNReal.ofReal (unitBallVolume ι * B.toMatrix.det) := by
  have he : innerSet B d = (fun y => d + y) '' (L B.toMatrix '' closedBall 0 1) :=
    (Set.image_image ..).symm
  rw [he, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_continuousLinearMap,
    det_clm, abs_of_pos hB.det_pos, mul_comm (unitBallVolume ι), ENNReal.ofReal_mul hB.det_pos.le,
    unitBallVolume, measureReal_def, ENNReal.ofReal_toReal (volume_unitBall ι).2.ne]

theorem outerVolume_eq {p : S × E} (hp : p.1.toMatrix.PosDef) :
    outerVolume p = unitBallVolume ι / p.1.toMatrix.det := by
  rw [outerVolume, measureReal_def, volume_outerSet hp,
    ENNReal.toReal_ofReal (div_pos (unitBallVolume_pos ι) hp.det_pos).le]

theorem innerVolume_eq {p : S × E} (hp : p.1.toMatrix.PosDef) :
    innerVolume p = unitBallVolume ι * p.1.toMatrix.det := by
  rw [innerVolume, measureReal_def, volume_innerSet hp,
    ENNReal.toReal_ofReal (mul_pos (unitBallVolume_pos ι) hp.det_pos).le]

end Volume

section Containment

theorem convex_outerSet (A : S) (b : E) : Convex ℝ (outerSet A b) := by
  intro x hx y hy a c ha hc hac
  have h := convex_closedBall (0 : E) 1 (mem_closedBall_zero_iff.mpr hx)
    (mem_closedBall_zero_iff.mpr hy) ha hc hac
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hac, one_smul] at h
  show ‖L A.toMatrix (a • x + c • y) + b‖ ≤ 1
  rw [map_add, map_smul, map_smul]
  exact mem_closedBall_zero_iff.mp h

/-- In particular, for finitely many points it suffices to test just the given points. -/
theorem convexHull_subset_outerSet_iff (x : I → E) (A : S) (b : E) :
    convexHull ℝ (Set.range x) ⊆ outerSet A b ↔ ∀ i, ‖L A.toMatrix (x i) + b‖ ≤ 1 :=
  ⟨fun h i => h (subset_convexHull ℝ _ (Set.mem_range_self i)),
    fun h => convexHull_min (Set.range_subset_iff.mpr h) (convex_outerSet A b)⟩

/-- Each row tests the entire inscribed ellipsoid, not just selected directions. -/
theorem innerSet_subset_halfspaces_iff (B : S) (d : E) (a : I → E) (b : I → ℝ) :
    innerSet B d ⊆ {y | ∀ i, ⟪a i, y⟫ ≤ b i} ↔
      ∀ i, ⟪a i, d⟫ + ‖(L B.toMatrix).adjoint (a i)‖ ≤ b i := by
  rw [Set.ofPred_forall, Set.subset_iInter_iff]
  exact forall_congr' fun i => by
    simpa only [innerSet, one_mul] using
      affineBall_subset_halfspace_iff d (L B.toMatrix) (a i) (b i) zero_le_one

end Containment

section Parameters

private theorem clm_combination (a c : ℝ) (A B : S) (u : E) :
    L (a • A + c • B).toMatrix u = a • L A.toMatrix u + c • L B.toMatrix u := by
  rw [SymmetricMatrix.toMatrix_add, SymmetricMatrix.toMatrix_smul, SymmetricMatrix.toMatrix_smul,
    map_add, map_smul, map_smul]
  rfl

/-- The set being enclosed need not be convex. -/
theorem convex_outerFeasible (K : Set E) : Convex ℝ (outerFeasible K) := by
  intro p hp q hq a c ha hc hac
  refine ⟨convex_posDef ι (x := p.1) (y := q.1) hp.1 hq.1 ha hc hac, fun x hx => ?_⟩
  show ‖L (a • p.1 + c • q.1).toMatrix x + (a • p.2 + c • q.2)‖ ≤ 1
  rw [clm_combination, add_add_add_comm, ← smul_add, ← smul_add]
  exact mem_closedBall_zero_iff.mp (convex_closedBall (0 : E) 1
    (mem_closedBall_zero_iff.mpr (hp.2 hx)) (mem_closedBall_zero_iff.mpr (hq.2 hx)) ha hc hac)

/-- For a fixed direction the image point depends linearly on both parameters. -/
theorem convex_innerFeasible {K : Set E} (hK : Convex ℝ K) : Convex ℝ (innerFeasible K) := by
  intro p hp q hq a c ha hc hac
  refine ⟨convex_posDef ι (x := p.1) (y := q.1) hp.1 hq.1 ha hc hac, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  show (a • p.2 + c • q.2) + L (a • p.1 + c • q.1).toMatrix u ∈ K
  rw [clm_combination, add_add_add_comm, ← smul_add, ← smul_add]
  exact hK (hp.2 ⟨u, hu, rfl⟩) (hq.2 ⟨u, hu, rfl⟩) ha hc hac

theorem convex_innerFeasible_halfspaces (a : I → E) (b : I → ℝ) :
    Convex ℝ (innerFeasible {y | ∀ i, ⟪a i, y⟫ ≤ b i}) := by
  apply convex_innerFeasible
  rw [Set.ofPred_forall]
  exact convex_iInter fun i => convex_halfSpace_le (innerₗ E (a i)).isLinear (b i)

/-- Convexity of the transformed enclosing objective jointly in the matrix and offset. -/
theorem convexOn_negLogDet_outerFeasible (K : Set E) :
    ConvexOn ℝ (outerFeasible K) (fun p => p.1.negLogDet) := by
  refine ⟨convex_outerFeasible K, ?_⟩
  intro p hp q hq a c ha hc hac
  exact (convexOn_negLogDet ι).2 (x := p.1) (y := q.1) hp.1 hq.1 ha hc hac

/-- Convexity of the transformed inscribed objective jointly in the matrix and center. -/
theorem convexOn_negLogDet_innerFeasible {K : Set E} (hK : Convex ℝ K) :
    ConvexOn ℝ (innerFeasible K) (fun p => p.1.negLogDet) := by
  refine ⟨convex_innerFeasible hK, ?_⟩
  intro p hp q hq a c ha hc hac
  exact (convexOn_negLogDet ι).2 (x := p.1) (y := q.1) hp.1 hq.1 ha hc hac

end Parameters

section Solutions

private theorem minimizers_eq_of_eqOn {X : Type*} {f g : X → ℝ} {K : Set X} (h : Set.EqOn f g K) :
    minimizers f K = minimizers g K := by
  ext x
  rw [mem_minimizers_iff, mem_minimizers_iff, isMinOn_iff, isMinOn_iff]
  refine and_congr_right fun hx => forall_congr' fun y => forall_congr' fun hy => ?_
  rw [h hx, h hy]

/-- Minimum enclosing volume and negative log determinant have the same minimizers. -/
theorem minimizers_outerVolume (K : Set E) :
    minimizers outerVolume (outerFeasible K) =
      minimizers (fun p => p.1.negLogDet) (outerFeasible K) := by
  let φ : ℝ → ℝ := fun t => unitBallVolume ι * Real.exp t
  have hφ : StrictMono φ := fun _ _ h =>
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) (unitBallVolume_pos ι)
  refine Eq.trans (minimizers_eq_of_eqOn ?_) (minimizers_comp_strictMonoOn (hφ.strictMonoOn _))
  intro p hp
  rw [outerVolume_eq hp.1, Function.comp_apply]
  simp only [φ, SymmetricMatrix.negLogDet, Real.exp_neg, Real.exp_log hp.1.det_pos, div_eq_mul_inv]

/-- Maximum inscribed volume is expressed by minimizing the negative volume.
Neither reformulation requires the existence of an optimizer. -/
theorem minimizers_neg_innerVolume (K : Set E) :
    minimizers (fun p => -innerVolume p) (innerFeasible K) =
      minimizers (fun p => p.1.negLogDet) (innerFeasible K) := by
  let φ : ℝ → ℝ := fun t => -(unitBallVolume ι * Real.exp (-t))
  have hφ : StrictMono φ := fun _ _ h => neg_lt_neg
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) (unitBallVolume_pos ι))
  refine Eq.trans (minimizers_eq_of_eqOn ?_) (minimizers_comp_strictMonoOn (hφ.strictMonoOn _))
  intro p hp
  simp only [innerVolume_eq hp.1, Function.comp_apply, φ, SymmetricMatrix.negLogDet,
    neg_neg, Real.exp_log hp.1.det_pos]

end Solutions

end Optimlib.Ellipsoid
