/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Instances.Matrix

/-!
# P-matrices and positive coordinate products

Mixing each row with the corresponding row of the identity expresses the determinant
as a weighted sum of principal minors. Nonsingularity of every such mixture is equivalent
to a positive coordinate product in every nonzero direction. On the Euclidean unit sphere
this gives a uniform lower bound, without any symmetry assumption.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι

/-- A real square matrix is a P-matrix if every nonempty principal minor is positive. -/
def IsPMatrix (M : Matrix ι ι ℝ) : Prop :=
  ∀ s : Finset ι, s.Nonempty → 0 < (M.toBlock (· ∈ s) (· ∈ s)).det

variable {M : Matrix ι ι ℝ}

section Determinant

open Matrix

/-- Weight of the principal minor on `s` when row `i` uses fraction `d i` of `M`. -/
noncomputable def pMatrixWeight (d : ι → ℝ) (s : Finset ι) : ℝ :=
  ∏ i, if i ∈ s then d i else 1 - d i

/-- Replacing the rows outside `s` by identity rows leaves just the minor on `s`. -/
private theorem det_selectRows (M : Matrix ι ι ℝ) (s : Finset ι) :
    (of (s.piecewise M (1 : Matrix ι ι ℝ))).det = (M.toBlock (· ∈ s) (· ∈ s)).det := by
  let A := of (s.piecewise M (1 : Matrix ι ι ℝ))
  have h₁ : A.toBlock (· ∈ s) (· ∈ s) = M.toBlock (· ∈ s) (· ∈ s) := by
    ext i j
    simp [A, Finset.piecewise, i.property]
  have h₂ : A.toBlock (· ∉ s) (· ∉ s) = 1 := by
    rw [← toBlock_one_self (· ∉ s)]
    ext i j
    simp [A, Finset.piecewise, i.property]
  have htri (i : ι) (hi : i ∉ s) (j : ι) (hj : j ∈ s) : A i j = 0 := by
    have hij : i ≠ j := fun e => hi (e ▸ hj)
    simp [A, Finset.piecewise, hi, one_apply_ne hij]
  rw [twoBlockTriangular_det A (· ∈ s) htri, h₁, h₂, det_one, mul_one,
    Subsingleton.elim (Subtype.fintype (· ∈ s)) (Finset.Subtype.fintype s)]

/-- Expand all rows at once. The empty principal minor has determinant one. -/
theorem det_diagonal_mix_eq_sum_principal (M : Matrix ι ι ℝ) (d : ι → ℝ) :
    (1 - diagonal d + diagonal d * M).det =
      ∑ s : Finset ι, pMatrixWeight d s * (M.toBlock (· ∈ s) (· ∈ s)).det := by
  rw [add_comm]
  refine ((detRowAlternating (n := ι) (R := ℝ)).toMultilinearMap.map_add_univ
    (diagonal d * M) ((1 : Matrix ι ι ℝ) - diagonal d)).trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  let A := of (s.piecewise M (1 : Matrix ι ι ℝ))
  let c := fun i => if i ∈ s then d i else 1 - d i
  have h : of (s.piecewise (diagonal d * M) ((1 : Matrix ι ι ℝ) - diagonal d)) =
      of (fun i j => c i * A i j) := by
    ext i j
    by_cases hi : i ∈ s
    · simp [c, A, Finset.piecewise, hi, diagonal_mul]
    · rcases eq_or_ne i j with rfl | hij
      · simp [c, A, Finset.piecewise, hi]
      · simp [c, A, Finset.piecewise, hi, hij]
  change (of (s.piecewise (diagonal d * M) ((1 : Matrix ι ι ℝ) - diagonal d))).det = _
  rw [h, det_mul_column c A, det_selectRows]
  rfl

/-- The weights sum to one, as seen by mixing the identity with itself. -/
theorem sum_pMatrixWeight (d : ι → ℝ) : ∑ s : Finset ι, pMatrixWeight d s = 1 := by
  simpa [toBlock_one_self] using (det_diagonal_mix_eq_sum_principal 1 d).symm

/-- Diagonal entries between zero and one give nonnegative weights. -/
theorem pMatrixWeight_nonneg {d : ι → ℝ} (hd : ∀ i, d i ∈ Set.Icc 0 1) (s : Finset ι) :
    0 ≤ pMatrixWeight d s := by
  apply Finset.prod_nonneg
  intro i _
  split
  · exact (hd i).1
  · exact sub_nonneg.mpr (hd i).2

/-- Every rowwise convex mixture of the identity and a P-matrix has positive determinant. -/
theorem IsPMatrix.det_diagonal_mix_pos (hM : IsPMatrix M) {d : ι → ℝ}
    (hd : ∀ i, d i ∈ Set.Icc 0 1) : 0 < (1 - diagonal d + diagonal d * M).det := by
  have hp (s : Finset ι) : 0 < (M.toBlock (· ∈ s) (· ∈ s)).det := by
    by_cases hs : s.Nonempty
    · exact hM s hs
    have : IsEmpty {i // i ∈ s} :=
      Finset.isEmpty_coe_sort.mpr (Finset.not_nonempty_iff_eq_empty.mp hs)
    rw [det_isEmpty]
    exact one_pos
  rw [det_diagonal_mix_eq_sum_principal]
  obtain ⟨s, hs, hn⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero ((sum_pMatrixWeight d).trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun t _ => mul_nonneg (pMatrixWeight_nonneg hd t) (hp t).le)
    ⟨s, hs, mul_pos (lt_of_le_of_ne' (pMatrixWeight_nonneg hd s) hn) (hp s)⟩

/-- Nonsingularity of all mixtures suffices: along the segment from the identity to
any selection of rows the determinant cannot change sign. -/
theorem isPMatrix_iff_det_diagonal_mix_ne_zero (M : Matrix ι ι ℝ) :
    IsPMatrix M ↔ ∀ d : ι → ℝ, (∀ i, d i ∈ Set.Icc 0 1) →
      (1 - diagonal d + diagonal d * M).det ≠ 0 := by
  refine ⟨fun hM _ hd => (hM.det_diagonal_mix_pos hd).ne', ?_⟩
  intro h s _
  let d := fun (t : ℝ) (i : ι) => if i ∈ s then t else 0
  let f := fun t => (1 - diagonal (d t) + diagonal (d t) * M).det
  have hd : Continuous d := continuous_pi fun i => continuous_id.if_const _ continuous_const
  have hc : Continuous f :=
    ((continuous_const.sub hd.matrix_diagonal).add
      (hd.matrix_diagonal.matrix_mul continuous_const)).matrix_det
  have h₀ : f 0 = 1 := by simp [f, d]
  have h₁ : f 1 = (M.toBlock (· ∈ s) (· ∈ s)).det := by
    rw [← det_selectRows]
    apply congrArg Matrix.det
    ext i j
    by_cases hi : i ∈ s <;>
      simp [d, hi, Finset.piecewise, diagonal_mul, diagonal_apply, Matrix.one_apply]
  rw [← h₁]
  by_contra! hn
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show 0 ∈ Set.Icc (f 1) (f 0) from ⟨hn, zero_le_one.trans h₀.ge⟩)
  apply h (d t) _ he
  intro i
  exact ite_mem.mpr ⟨fun _ => ht, fun _ => Set.left_mem_Icc.mpr zero_le_one⟩

private theorem mul_nonpos_iff_mix_zero (u v : ℝ) :
    u * v ≤ 0 ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) * u + t * v = 0 := by
  rw [mul_nonpos_iff]
  change _ ↔ (0 : ℝ) ∈ (fun t : ℝ => (1 - t) • u + t • v) '' Set.Icc 0 1
  rw [← segment_eq_image, segment_eq_uIcc, Set.mem_uIcc]
  tauto

private theorem diagonal_mix_mulVec (M : Matrix ι ι ℝ) (d z : ι → ℝ) (i : ι) :
    ((1 - diagonal d + diagonal d * M) *ᵥ z) i =
      (1 - d i) * z i + d i * (M *ᵥ z) i := by
  rw [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, Pi.add_apply, Pi.sub_apply,
    mulVec_diagonal, mulVec_diagonal, sub_mul, one_mul]

/-- The sign characterization of a P-matrix: a nonzero direction always has a
coordinate with strictly positive product with the corresponding image coordinate. -/
theorem isPMatrix_iff (M : Matrix ι ι ℝ) :
    IsPMatrix M ↔ ∀ z : V, z ≠ 0 → ∃ i, 0 < z i * M.toEuclideanLin z i := by
  rw [isPMatrix_iff_det_diagonal_mix_ne_zero]
  constructor
  · intro h z hz
    by_contra! hn
    choose d hd he using fun i => (mul_nonpos_iff_mix_zero _ _).mp (hn i)
    apply h d hd
    refine exists_mulVec_eq_zero_iff.mp ⟨z.ofLp, (WithLp.ofLp_injective 2).ne hz, ?_⟩
    funext i
    rw [diagonal_mix_mulVec]
    exact he i
  · intro h d hd he
    obtain ⟨z, hz, hk⟩ := exists_mulVec_eq_zero_iff.mpr he
    obtain ⟨i, hi⟩ := h (WithLp.toLp 2 z) ((WithLp.toLp_injective 2).ne hz)
    apply hi.not_ge
    apply (mul_nonpos_iff_mix_zero _ _).mpr
    refine ⟨d i, hd i, ?_⟩
    exact (diagonal_mix_mulVec M d z i).symm.trans (congrFun hk i)

end Determinant

/-- Minimum of the largest coordinate product over unit directions. In dimension zero
there are no such directions, and we use the positive constant one. -/
noncomputable def pMatrixAlpha (M : Matrix ι ι ℝ) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then
    sInf ((fun z : V => Finset.univ.sup' h fun i => z i * M.toEuclideanLin z i) ''
      Metric.sphere 0 1)
  else 1

/-- In positive dimension the minimum defining `pMatrixAlpha` is attained. -/
theorem isLeast_pMatrixAlpha [Nonempty ι] (M : Matrix ι ι ℝ) :
    IsLeast ((fun z : V => Finset.univ.sup' Finset.univ_nonempty
      fun i => z i * M.toEuclideanLin z i) '' Metric.sphere 0 1) (pMatrixAlpha M) := by
  have hc : Continuous (fun z : V => Finset.univ.sup' Finset.univ_nonempty
      fun i => z i * M.toEuclideanLin z i) := by
    refine Continuous.finset_sup'_apply (f := fun i (z : V) => z i * M.toEuclideanLin z i)
      Finset.univ_nonempty fun i _ => ?_
    exact (PiLp.continuous_apply _ _ i).mul
      ((PiLp.continuous_apply _ _ i).comp M.toEuclideanLin.continuous_of_finiteDimensional)
  rw [pMatrixAlpha, dite_eq_left Finset.univ_nonempty]
  exact ((isCompact_sphere _ _).image hc).isLeast_sInf
    ((NormedSpace.sphere_nonempty.mpr zero_le_one).image _)

/-- The unit-sphere minimum is strictly positive for a P-matrix. -/
theorem IsPMatrix.alpha_pos (hM : IsPMatrix M) : 0 < pMatrixAlpha M := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [pMatrixAlpha]
  | inr h =>
    obtain ⟨z, hz, he⟩ := (isLeast_pMatrixAlpha M).1
    obtain ⟨i, hi⟩ := (isPMatrix_iff M).mp hM z
      (ne_zero_of_mem_sphere one_ne_zero ⟨z, hz⟩)
    rw [← he]
    exact hi.trans_le (Finset.le_sup' (fun j => z j * M.toEuclideanLin z j) (Finset.mem_univ i))

/-- Rescaling the minimum gives a quadratic bound in some coordinate of each
nonzero vector. -/
theorem exists_pMatrixAlpha_le {z : V} (M : Matrix ι ι ℝ) (hz : z ≠ 0) :
    ∃ i, pMatrixAlpha M * ‖z‖ ^ 2 ≤ z i * M.toEuclideanLin z i := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact False.elim (hz (Subsingleton.elim _ _))
  | inr h =>
    let u := ‖z‖⁻¹ • z
    have hu : u ∈ Metric.sphere (0 : V) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hz)
    have hz' : ‖z‖ • u = z := smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) z
    have hα := (isLeast_pMatrixAlpha M).2 (Set.mem_image_of_mem _ hu)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => u i * M.toEuclideanLin u i)
    refine ⟨i, ?_⟩
    calc
      pMatrixAlpha M * ‖z‖ ^ 2 ≤ (u i * M.toEuclideanLin u i) * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hα.trans_eq hi) (sq_nonneg _)
      _ = (‖z‖ • u) i * M.toEuclideanLin (‖z‖ • u) i := by
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
        ring
      _ = _ := by rw [hz']

/-- A priori bound for points with nonpositive coordinate products against the affine
field. This also applies to solutions of a VI truncated by upper bounds. -/
theorem IsPMatrix.norm_le_of_mul_nonpos (hM : IsPMatrix M) {x q : V}
    (h : ∀ i, x i * (M.toEuclideanLin x + q) i ≤ 0) : ‖x‖ ≤ ‖q‖ / pMatrixAlpha M := by
  apply (le_div_iff₀ hM.alpha_pos).mpr
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨i, hi⟩ := exists_pMatrixAlpha_le M hx
  have he := h i
  rw [PiLp.add_apply, mul_add] at he
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  calc
    ‖x‖ * (‖x‖ * pMatrixAlpha M) = pMatrixAlpha M * ‖x‖ ^ 2 := by ring
    _ ≤ x i * M.toEuclideanLin x i := hi
    _ ≤ -(x i * q i) := by linarith only [he]
    _ ≤ |x i * q i| := neg_le_abs _
    _ = ‖x i‖ * ‖q i‖ := by rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖x‖ * ‖q‖ := mul_le_mul (x.norm_apply_le i) (q.norm_apply_le i)
      (norm_nonneg _) (norm_nonneg _)

end Optimlib
