/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Optimlib.Analysis.QuadraticRange
public import Optimlib.Duality.Lagrange
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Instances.Matrix

/-!
# The S-procedure for one quadratic inequality

For the convention `g ≤ 0`, the certificate for `q ≥ 0` is the positive semidefinite
matrix of `q + μg` with `μ ≥ 0`. Only necessity uses a point with `g < 0`.
Neither polynomial needs to be convex.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Set

namespace Optimlib

/-- Separate the joint range from the open negative quadrant. Strict feasibility
rules out a separator that only sees the constraint. -/
theorem exists_quadraticForm_multiplier {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q g : QuadraticForm ℝ E) (hs : ∃ x, g x < 0) (h : ∀ x, g x < 0 → 0 ≤ q x) :
    ∃ μ : ℝ, 0 ≤ μ ∧ ∀ x, 0 ≤ q x + μ * g x := by
  have hd : Disjoint (Iio 0 ×ˢ Iio 0) (quadraticJointRange g q) := by
    apply disjoint_left.mpr
    rintro _ hp ⟨x, rfl⟩
    exact (h x hp.1).not_gt hp.2
  obtain ⟨L, d, hL, hr⟩ := geometric_hahn_banach_open ((convex_Iio _).prod (convex_Iio _))
    (isOpen_Iio.prod isOpen_Iio) (convex_quadraticJointRange g q) hd
  have hc (p : ℝ × ℝ) (hp : p ∈ Iic 0 ×ˢ Iic 0) : L p ≤ d := by
    apply closure_minimal (fun p hp => (hL p hp).le) (isClosed_Iic.preimage L.continuous)
    rwa [closure_prod_eq, closure_Iio]
  have hd0 : d = 0 := by
    apply le_antisymm
    · simpa using hr 0 (zero_mem_quadraticJointRange g q)
    · simpa using hc 0 ⟨le_rfl, le_rfl⟩
  subst d
  let a := L (1, 0)
  let b := L (0, 1)
  have hmap (u v : ℝ) : L (u, v) = a * u + b * v := by
    rw [show (u, v) = u • ((1, 0) : ℝ × ℝ) + v • ((0, 1) : ℝ × ℝ) by simp,
      map_add, map_smul, map_smul]
    simp [a, b, mul_comm]
  have ha : 0 ≤ a := by simpa [hmap] using hc (-1, 0) ⟨by norm_num, le_rfl⟩
  have hb : 0 ≤ b := by simpa [hmap] using hc (0, -1) ⟨le_rfl, by norm_num⟩
  have hpos : 0 < b := by
    obtain ⟨x, hx⟩ := hs
    have hlt := (hL (g x, -1) ⟨hx, by norm_num⟩).trans_le (hr _ ⟨x, rfl⟩)
    rw [hmap, hmap] at hlt
    exact hb.lt_of_ne fun he => by rw [← he] at hlt; linarith
  refine ⟨a / b, div_nonneg ha hb, fun x => ?_⟩
  have hx := hr _ ⟨x, rfl⟩
  rw [hmap] at hx
  field_simp
  linarith

/-- Coefficients of `xᵀQx + 2aᵀx + c`, with no definiteness assumption. -/
structure QuadraticPolynomial (ι : Type*) where
  Q : Matrix ι ι ℝ
  a : ι → ℝ
  c : ℝ
  symm : Q.IsSymm

namespace QuadraticPolynomial

variable {ι : Type*} (q g : QuadraticPolynomial ι)

/-- Homogenization, with a single extra coordinate. -/
noncomputable def matrix : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  fromBlocks q.Q (replicateCol Unit q.a) (replicateRow Unit q.a) (of fun _ _ => q.c)

private theorem hermitian_matrix : q.matrix.IsHermitian := by
  apply IsHermitian.fromBlocks (isHermitian_iff_isSymm.mpr q.symm)
  · ext; simp
  · exact isHermitian_iff_isSymm.mpr rfl

variable [Fintype ι]

/-- Evaluate the polynomial on real coordinate vectors. -/
noncomputable def eval (x : ι → ℝ) : ℝ := x ⬝ᵥ q.Q *ᵥ x + 2 * (q.a ⬝ᵥ x) + q.c

/-- The last coordinate equal to one recovers the original polynomial. -/
theorem matrix_apply_one (x : ι → ℝ) :
    let z := Sum.elim x (fun _ : Unit => (1 : ℝ))
    z ⬝ᵥ q.matrix *ᵥ z = q.eval x := by
  have ha : replicateCol Unit q.a *ᵥ (fun _ => (1 : ℝ)) = q.a := by
    ext; simp [mulVec, dotProduct]
  dsimp only [matrix, eval]
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, ha,
    sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_comm x q.a]
  simp [dotProduct, mulVec]
  ring

/-- If both homogeneous forms are negative, perturb the last coordinate to a
nonzero value while retaining both strict inequalities, then rescale to one. -/
private theorem exists_neg_slice (A B : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ)
    (z : ι ⊕ Unit → ℝ) (ha : z ⬝ᵥ A *ᵥ z < 0) (hb : z ⬝ᵥ B *ᵥ z < 0) :
    ∃ x : ι → ℝ,
      let w := Sum.elim x (fun _ : Unit => (1 : ℝ))
      w ⬝ᵥ A *ᵥ w < 0 ∧ w ⬝ᵥ B *ᵥ w < 0 := by
  let v (t : ℝ) := Sum.elim (z ∘ Sum.inl) (fun _ : Unit => t)
  have hv : Continuous v := by
    apply continuous_pi
    rintro (i | i)
    · exact continuous_const
    · exact continuous_id
  have hc (M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) : IsOpen {t | v t ⬝ᵥ M *ᵥ v t < 0} :=
    isOpen_lt (hv.dotProduct (continuous_const.matrix_mulVec hv)) continuous_const
  have he : v (z (.inr ())) = z := Sum.elim_comp_inl_inr z
  obtain ⟨t, ht, hA, hB⟩ := (dense_compl_singleton (0 : ℝ)).exists_mem_open
    ((hc A).inter (hc B)) ⟨z (.inr ()), by
      simpa only [mem_inter_iff, mem_ofPred_eq, he] using And.intro ha hb⟩
  change t ≠ 0 at ht
  refine ⟨t⁻¹ • (z ∘ Sum.inl), ?_⟩
  have hscale : Sum.elim (t⁻¹ • (z ∘ Sum.inl)) (fun _ : Unit => (1 : ℝ)) = t⁻¹ • v t := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact (inv_mul_cancel₀ ht).symm
  dsimp only
  rw [hscale]
  have hneg (M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) (hm : v t ⬝ᵥ M *ᵥ v t < 0) :
      (t⁻¹ • v t) ⬝ᵥ M *ᵥ (t⁻¹ • v t) < 0 := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← sq]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (inv_ne_zero ht)) hm
  exact ⟨hneg A hA, hneg B hB⟩

private theorem posSemidef_iff_slice {M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ}
    (hM : M.IsHermitian) : M.PosSemidef ↔ ∀ x : ι → ℝ,
      let z := Sum.elim x (fun _ : Unit => (1 : ℝ))
      0 ≤ z ⬝ᵥ M *ᵥ z := by
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right hM]
  simp only [star_trivial]
  refine ⟨fun h x => h _, fun h z => ?_⟩
  by_contra! hz
  obtain ⟨x, hx, _⟩ := exists_neg_slice M M z hz hz
  exact (h x).not_gt hx

/-- Global nonnegativity includes the directions with last coordinate zero. -/
theorem nonneg_iff_posSemidef : (∀ x, 0 ≤ q.eval x) ↔ q.matrix.PosSemidef := by
  rw [posSemidef_iff_slice q.hermitian_matrix]
  simp only [matrix_apply_one]

/-- The matrix pencil tests the global sign of the Lagrangian polynomial. -/
theorem posSemidef_add_smul_iff (μ : ℝ) :
    (q.matrix + μ • g.matrix).PosSemidef ↔ ∀ x, 0 ≤ q.eval x + μ * g.eval x := by
  rw [posSemidef_iff_slice (q.hermitian_matrix.add
    (g.hermitian_matrix.smul (IsSelfAdjoint.all μ)))]
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    matrix_apply_one]

/-- Sufficiency does not require strict feasibility, or even feasibility. -/
theorem nonneg_of_posSemidef_add_smul {μ : ℝ} (hμ : 0 ≤ μ)
    (hm : (q.matrix + μ • g.matrix).PosSemidef) (x : ι → ℝ) (hx : g.eval x ≤ 0) :
    0 ≤ q.eval x :=
  ((q.posSemidef_add_smul_iff g μ).mp hm x).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hμ hx))

private theorem form_apply [DecidableEq ι] (z : ι ⊕ Unit → ℝ) :
    q.matrix.toQuadraticForm' z = z ⬝ᵥ q.matrix *ᵥ z := by
  rw [toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply, toLinearMap₂'_apply']

/-- The S-lemma for a single, strictly feasible quadratic inequality. The plus
sign in the matrix pencil corresponds to writing the constraint as `g ≤ 0`. -/
theorem sProcedure (hs : ∃ x, g.eval x < 0) :
    (∀ x, g.eval x ≤ 0 → 0 ≤ q.eval x) ↔
      ∃ μ : ℝ, 0 ≤ μ ∧ (q.matrix + μ • g.matrix).PosSemidef := by
  classical
  refine ⟨fun h => ?_, fun ⟨_, hμ, hm⟩ => q.nonneg_of_posSemidef_add_smul g hμ hm⟩
  have hs' : ∃ z, g.matrix.toQuadraticForm' z < 0 := by
    obtain ⟨x, hx⟩ := hs
    exact ⟨Sum.elim x (fun _ => 1), by rwa [form_apply, matrix_apply_one]⟩
  have h' (z) (hz : g.matrix.toQuadraticForm' z < 0) : 0 ≤ q.matrix.toQuadraticForm' z := by
    rw [form_apply] at hz ⊢
    by_contra! hn
    obtain ⟨x, hx, hy⟩ := exists_neg_slice g.matrix q.matrix z hz hn
    rw [matrix_apply_one] at hx hy
    exact (h x hx.le).not_gt hy
  obtain ⟨μ, hμ, hsum⟩ := exists_quadraticForm_multiplier _ _ hs' h'
  refine ⟨μ, hμ, (q.posSemidef_add_smul_iff g μ).mpr fun x => ?_⟩
  simpa only [form_apply, matrix_apply_one] using hsum (Sum.elim x (fun _ => 1))

/-- Subtract a proposed lower bound from the constant term. -/
noncomputable def subConst (v : ℝ) : QuadraticPolynomial ι := { q with c := q.c - v }

theorem eval_subConst (v : ℝ) (x : ι → ℝ) : (q.subConst v).eval x = q.eval x - v := by
  simp only [eval, subConst, add_sub_assoc]

/-- Every real lower bound has a positive semidefinite certificate. The bound
need not be attained, and the objective and constraint may both be nonconvex. -/
theorem lowerBound_iff (hs : ∃ x, g.eval x < 0) (v : ℝ) :
    (v : EReal) ≤ optimalValue q.eval {x | g.eval x ≤ 0} ↔
      ∃ μ : ℝ, 0 ≤ μ ∧ ((q.subConst v).matrix + μ • g.matrix).PosSemidef := by
  rw [← (q.subConst v).sProcedure g hs, le_optimalValue_iff]
  simp only [eval_subConst, sub_nonneg, EReal.coe_le_coe_iff, mem_ofPred_eq]

/-- At a finite primal infimum the Lagrange dual attains that same value.
There is no hypothesis or conclusion of primal attainment. -/
theorem strongDuality (hs : ∃ x, g.eval x < 0) {v : ℝ}
    (hv : optimalValue q.eval {x | g.eval x ≤ 0} = (v : EReal)) :
    ∃ μ : ℝ, 0 ≤ μ ∧ lagrangeDualFunction q.eval g.eval μ = (v : EReal) ∧
      lagrangeDualValue (ProperCone.nonneg ℝ ℝ) q.eval g.eval = (v : EReal) := by
  obtain ⟨μ, hμ, hm⟩ := (q.lowerBound_iff g hs v).mp hv.ge
  have hdual : μ ∈ ProperCone.innerDual (ProperCone.nonneg ℝ ℝ : Set ℝ) := by
    refine ProperCone.mem_innerDual.mpr fun x hx => ?_
    rw [Real.inner_apply]
    exact mul_nonneg (ProperCone.mem_nonneg.mp hx) hμ
  have hlo : (v : EReal) ≤ lagrangeDualFunction q.eval g.eval μ := by
    refine le_lagrangeDualFunction_iff.mpr fun x => ?_
    have h := ((q.subConst v).posSemidef_add_smul_iff g μ).mp hm x
    rw [eval_subConst] at h
    rw [lagrangian, Real.inner_apply, mul_comm]
    linarith
  have hmid := lagrangeDualFunction_le_dualValue q.eval g.eval hdual
  have hup := lagrangeWeakDuality (ProperCone.nonneg ℝ ℝ) q.eval g.eval
  have he : lagrangeFeasible (ProperCone.nonneg ℝ ℝ) g.eval = {x | g.eval x ≤ 0} := by
    ext; simp [lagrangeFeasible]
  rw [he, hv] at hup
  exact ⟨μ, hμ, le_antisymm (hmid.trans hup) hlo, le_antisymm hup (hlo.trans hmid)⟩

variable [DecidableEq ι]

/-- The polynomial `‖x‖² - 1` for the Euclidean unit ball. -/
noncomputable def unitBall (ι : Type*) [DecidableEq ι] : QuadraticPolynomial ι :=
  ⟨1, 0, -1, isSymm_one⟩

theorem eval_unitBall (x : EuclideanSpace ℝ ι) :
    (unitBall ι).eval x.ofLp = ‖x‖ ^ 2 - 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [unitBall, eval, dotProduct, ← sq, sub_eq_add_neg]

/-- A quadratic is nonnegative on the closed Euclidean unit ball exactly when
the pencil with the ball constraint has a positive semidefinite member for `μ ≥ 0`. -/
theorem nonneg_unitBall_iff_posSemidef :
    (∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 → 0 ≤ q.eval x.ofLp) ↔
      ∃ μ : ℝ, 0 ≤ μ ∧ (q.matrix + μ • (unitBall ι).matrix).PosSemidef := by
  have hs : ∃ x, (unitBall ι).eval x < 0 := ⟨0, by simp [unitBall, eval]⟩
  have he (x : EuclideanSpace ℝ ι) : (unitBall ι).eval x.ofLp ≤ 0 ↔ ‖x‖ ≤ 1 := by
    rw [eval_unitBall, sub_nonpos, sq_le_one_iff₀ (norm_nonneg x)]
  rw [← q.sProcedure (unitBall ι) hs]
  exact ⟨fun h x hx => h (WithLp.toLp 2 x) ((he _).mp hx),
    fun h x hx => h _ ((he x).mpr hx)⟩

end QuadraticPolynomial

end Optimlib
