/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Convergence
public import Optimlib.Variational.Hoffman

/-!
# Correction of a most violated halfspace

Project onto a row with largest positive violation, allowing any choice in a tie.
The squared distance to each feasible point decreases by at least the squared step
length. Hoffman's bound gives a geometric rate for distance to the feasible set.
-/

@[expose] public section

set_option autoImplicit false

open Metric
open scoped RealInnerProductSpace

namespace Optimlib.Mixed

variable {X κ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {B : X →L[ℝ] EuclideanSpace ℝ κ} {d : EuclideanSpace ℝ κ} {x y p : X} {i : κ}

/-- Row `i` attains the largest positive violation. Feasible points have no such row. -/
def MostViolated (B : X →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
    (x : X) (i : κ) : Prop :=
  0 < (B x - d)⁺ i ∧ ∀ j, (B x - d)⁺ j ≤ (B x - d)⁺ i

/-- A finite system has a most violated row at every infeasible point. -/
theorem exists_mostViolated [Fintype κ] [Nonempty κ] (hx : ¬ B x ≤ d) : ∃ i, MostViolated B d x i := by
  obtain ⟨i, _, h⟩ := Finset.univ.exists_max_image (fun j => (B x - d)⁺ j) Finset.univ_nonempty
  have hi (j : κ) := h j (Finset.mem_univ _)
  refine ⟨i, lt_of_not_ge fun hzero => hx ?_, hi⟩
  have hle : (B x - d)⁺ ≤ 0 := fun j => (hi j).trans hzero
  exact sub_nonpos.mp (posPart_eq_zero.mp (hle.antisymm (posPart_nonneg _)))

/-- The largest violation controls the sum of squared violations over all rows. -/
theorem MostViolated.norm_posPart_sq_le [Fintype κ] (hi : MostViolated B d x i) :
    ‖(B x - d)⁺‖ ^ 2 ≤ Fintype.card κ * ((B x - d)⁺ i) ^ 2 := by
  rw [norm_posPart_sq, ← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun j _ =>
    pow_le_pow_left₀ (le_max_right _ _) (hi.2 j) 2

variable [FiniteDimensional ℝ X]

/-- The Riesz representative of the `i`th coordinate of `B`. -/
noncomputable def rowNormal (B : X →L[ℝ] EuclideanSpace ℝ κ) (i : κ) : X :=
  (InnerProductSpace.toDual ℝ X).symm ((EuclideanSpace.proj i).comp B)

/-- The row normal has the sign corresponding to `B x ≤ d`. -/
theorem inner_rowNormal (B : X →L[ℝ] EuclideanSpace ℝ κ) (i : κ) (x : X) :
    ⟪rowNormal B i, x⟫ = B x i := by
  rw [rowNormal, InnerProductSpace.toDual_symm_apply]
  rfl

/-- The operator norm bounds every row norm, including zero rows. -/
theorem norm_rowNormal_le [Fintype κ] (B : X →L[ℝ] EuclideanSpace ℝ κ) (i : κ) :
    ‖rowNormal B i‖ ≤ ‖B‖ := by
  rw [rowNormal, LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
    (PiLp.norm_apply_le (B x) i).trans (B.le_opNorm x)

private theorem violation_le_inner (hp : B p ≤ d) (hi : 0 < (B x - d)⁺ i) :
    (B x - d)⁺ i ≤ ⟪x - p, rowNormal B i⟫ := by
  have h : 0 < B x i - d i := (lt_max_iff.mp hi).resolve_right (lt_irrefl _)
  rw [posPart_apply, PiLp.sub_apply, max_eq_left h.le, real_inner_comm, inner_sub_right,
    inner_rowNormal, inner_rowNormal]
  exact sub_le_sub_left (hp i) _

/-- A violated row of a consistent system cannot have zero normal. -/
theorem rowNormal_ne_zero_of_pos (hne : {p | B p ≤ d}.Nonempty) (hi : 0 < (B x - d)⁺ i) :
    rowNormal B i ≠ 0 := by
  obtain ⟨p, hp⟩ := hne
  have h := hi.trans_le (violation_le_inner hp hi)
  intro he
  rw [he, inner_zero_right] at h
  exact lt_irrefl _ h

/-- Projection onto row `i` for a nonzero normal. The step relation below
requires a nonzero normal whenever it uses this formula. -/
noncomputable def correctRow (B : X →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
    (x : X) (i : κ) : X :=
  x - ((B x - d)⁺ i / ‖rowNormal B i‖ ^ 2) • rowNormal B i

/-- Stay at a feasible point, or correct any most violated row. -/
def HalfspaceCorrection (B : X →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
    (x y : X) : Prop :=
  (B x ≤ d ∧ y = x) ∨ ∃ i, MostViolated B d x i ∧ rowNormal B i ≠ 0 ∧ y = correctRow B d x i

/-- Every starting point admits a correction for a consistent system. -/
theorem exists_halfspaceCorrection [Fintype κ] [Nonempty κ] (hne : {p | B p ≤ d}.Nonempty) (x : X) :
    ∃ y, HalfspaceCorrection B d x y := by
  by_cases hx : B x ≤ d
  · exact ⟨x, .inl ⟨hx, rfl⟩⟩
  obtain ⟨i, hi⟩ := exists_mostViolated hx
  exact ⟨_, .inr ⟨i, hi, rowNormal_ne_zero_of_pos hne hi.1, rfl⟩⟩

/-- No tie-breaking rule can move a feasible point. -/
theorem halfspaceCorrection_iff_of_le (hx : B x ≤ d) : HalfspaceCorrection B d x y ↔ y = x := by
  refine ⟨?_, fun he => .inl ⟨hx, he⟩⟩
  rintro (⟨_, he⟩ | ⟨i, hi, _, _⟩)
  · exact he
  have h := hi.1
  rw [posPart_eq_zero.mpr (sub_nonpos.mpr hx)] at h
  exact (lt_irrefl _ h).elim

/-- A stationary correction is equivalent to feasibility. -/
theorem halfspaceCorrection_self_iff : HalfspaceCorrection B d x x ↔ B x ≤ d := by
  refine ⟨?_, fun hx => .inl ⟨hx, rfl⟩⟩
  rintro (⟨hx, _⟩ | ⟨i, hi, hn, he⟩)
  · exact hx
  have hpos := div_pos hi.1 (sq_pos_of_pos (norm_pos_iff.mpr hn))
  exact (smul_ne_zero hpos.ne' hn (sub_eq_self.mp he.symm)).elim

private theorem correction_decrease {s v r a : ℝ} (hv : 0 < v) (hr : 0 < r) (ha : v ≤ a) :
    s - 2 * (v / r ^ 2 * a) + (v / r ^ 2 * r) ^ 2 ≤ s - (v / r) ^ 2 := by
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left ha hv.le]

/-- Correcting any violated row decreases the squared distance to **every**
feasible point by at least the squared distance to that row's halfspace. -/
theorem norm_correctRow_sub_sq_le (hp : B p ≤ d) (hi : 0 < (B x - d)⁺ i) :
    ‖correctRow B d x i - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 - ((B x - d)⁺ i / ‖rowNormal B i‖) ^ 2 := by
  have hr := norm_pos_iff.mpr (rowNormal_ne_zero_of_pos ⟨p, hp⟩ hi)
  rw [correctRow, sub_right_comm, norm_sub_sq_real, real_inner_smul_right,
    norm_smul_of_nonneg (div_nonneg hi.le (sq_nonneg _))]
  exact correction_decrease hi hr (violation_le_inner hp hi)

/-! ## Distance to the feasible set -/

/-- Contraction factor for squared distance, with `m` rows, Hoffman constant
`H` and common row-norm bound `M`. -/
noncomputable def correctionFactor (m : ℕ) (H M : ℝ) : ℝ := 1 - 1 / (1 + m * H ^ 2 * M ^ 2)

/-- The extra `1` in the denominator keeps the factor strictly positive. -/
theorem correctionFactor_mem_Ioo {m : ℕ} {H M : ℝ} (hm : 0 < m) (hH : 0 < H) (hM : 1 ≤ M) :
    correctionFactor m H M ∈ Set.Ioo (0 : ℝ) 1 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hM' := zero_lt_one.trans_le hM
  unfold correctionFactor
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (by positivity))),
    sub_lt_self _ (by positivity)⟩

private theorem decrease_le_factor {m : ℕ} {D W H M v r : ℝ} (hD : 0 ≤ D) (hH : D ≤ H * W)
    (hW : W ^ 2 ≤ m * v ^ 2) (hr : 0 < r) (hM : r ≤ M) :
    D ^ 2 - (v / r) ^ 2 ≤ correctionFactor m H M * D ^ 2 := by
  have h : D ^ 2 ≤ (m * H ^ 2 * M ^ 2) * (v / r) ^ 2 := by
    calc
      D ^ 2 ≤ (H * W) ^ 2 := pow_le_pow_left₀ hD hH _
      _ = H ^ 2 * W ^ 2 := mul_pow _ _ _
      _ ≤ H ^ 2 * (m * v ^ 2) := mul_le_mul_of_nonneg_left hW (sq_nonneg _)
      _ = (m * H ^ 2 * r ^ 2) * (v / r) ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  rw [correctionFactor, sub_mul, one_mul, one_div, inv_mul_eq_div, sub_le_sub_iff_left,
    div_le_iff₀ (by positivity)]
  linarith only [h, sq_nonneg (v / r)]

variable [Fintype κ] {H M : ℝ}

/-- One step contracts squared distance to the set. Only the error bound at
the current point is needed; `exists_halfspaceCorrection_rate` supplies it uniformly. -/
theorem HalfspaceCorrection.infDist_sq_le (hstep : HalfspaceCorrection B d x y)
    (hne : {p | B p ≤ d}.Nonempty) (hbound : infDist x {p | B p ≤ d} ≤ H * ‖(B x - d)⁺‖)
    (hrow : ∀ i, ‖rowNormal B i‖ ≤ M) :
    infDist y {p | B p ≤ d} ^ 2 ≤
      correctionFactor (Fintype.card κ) H M * infDist x {p | B p ≤ d} ^ 2 := by
  rcases hstep with ⟨hx, rfl⟩ | ⟨i, hi, hn, rfl⟩
  · simp [infDist_zero_of_mem (s := {p | B p ≤ d}) hx]
  have hcl : IsClosed {p | B p ≤ d} := isClosed_le B.continuous continuous_const
  obtain ⟨p, hp, he⟩ := hcl.exists_infDist_eq_dist hne x
  have hle := infDist_le_dist_of_mem (x := correctRow B d x i) hp
  rw [dist_eq_norm] at he hle
  refine (pow_le_pow_left₀ infDist_nonneg hle 2).trans
    ((norm_correctRow_sub_sq_le hp hi.1).trans ?_)
  rw [← he]
  exact decrease_le_factor infDist_nonneg hbound hi.norm_posPart_sq_le (norm_pos_iff.mpr hn) (hrow i)

/-- Sufficient steps for distance `D` to fall below or equal to `ε`, when
`0 < q < 1` bounds the ratio of squared distances and `ε > 0`. -/
noncomputable def correctionSteps (q D ε : ℝ) : ℕ :=
  if 0 < D then ⌈Real.log (ε ^ 2 / D ^ 2) / Real.log q⌉₊ else 0

section Trajectory

variable [Nonempty κ] {u : ℕ → X} (hne : {p | B p ≤ d}.Nonempty) (hH : 0 < H) (hM : 1 ≤ M)
  (hbound : ∀ x, infDist x {p | B p ≤ d} ≤ H * ‖(B x - d)⁺‖)
  (hrow : ∀ i, ‖rowNormal B i‖ ≤ M)
  (hstep : ∀ n, HalfspaceCorrection B d (u n) (u (n + 1)))

include hne hH hM hbound hrow hstep

/-- The geometric bound holds for every trajectory, including all tie choices. -/
theorem halfspaceCorrection_infDist_sq_le_geometric (n : ℕ) :
    infDist (u n) {p | B p ≤ d} ^ 2 ≤
      correctionFactor (Fintype.card κ) H M ^ n * infDist (u 0) {p | B p ≤ d} ^ 2 := by
  have hq := correctionFactor_mem_Ioo (Fintype.card_pos (α := κ)) hH hM
  exact le_geom (u := fun k => infDist (u k) {p | B p ≤ d} ^ 2) hq.1.le n
    fun k _ => (hstep k).infDist_sq_le hne (hbound _) hrow

/-- A logarithmic step count for any positive tolerance, including a feasible start. -/
theorem halfspaceCorrection_infDist_le_epsilon {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : correctionSteps (correctionFactor (Fintype.card κ) H M)
      (infDist (u 0) {p | B p ≤ d}) ε ≤ n) :
    infDist (u n) {p | B p ≤ d} ≤ ε := by
  have h := halfspaceCorrection_infDist_sq_le_geometric hne hH hM hbound hrow hstep n
  refine le_of_sq_le_sq ?_ hε.le
  rcases (infDist_nonneg (x := u 0) (s := {p | B p ≤ d})).eq_or_lt with hz | hp
  · exact h.trans (by rw [← hz]; simp [sq_nonneg])
  rw [correctionSteps, ite_eq_left hp, Nat.ceil_le] at hn
  have hq := correctionFactor_mem_Ioo (Fintype.card_pos (α := κ)) hH hM
  exact le_epsilon_of_le_geometric hq.1 hq.2 (sq_pos_of_pos hp) (sq_pos_of_pos hε) h hn

end Trajectory

/-- Hoffman's theorem gives one rate for all consistent right-hand sides of `B`.
The initial distance and tolerance determine the sufficient step count. -/
theorem exists_halfspaceCorrection_rate [Nonempty κ] (B : X →L[ℝ] EuclideanSpace ℝ κ) :
    ∃ H : ℝ, 0 < H ∧
      let q := correctionFactor (Fintype.card κ) H (max 1 ‖B‖)
      q ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ d, {p | B p ≤ d}.Nonempty → ∀ u : ℕ → X,
        (∀ n, HalfspaceCorrection B d (u n) (u (n + 1))) →
          (∀ n, infDist (u n) {p | B p ≤ d} ^ 2 ≤ q ^ n * infDist (u 0) {p | B p ≤ d} ^ 2) ∧
          (∀ ε > 0, ∀ n ≥ correctionSteps q (infDist (u 0) {p | B p ≤ d}) ε,
            infDist (u n) {p | B p ≤ d} ≤ ε) := by
  obtain ⟨H, hH, hbound⟩ := exists_hoffman_infDist B (0 : X →L[ℝ] EuclideanSpace ℝ Empty)
  have hM := le_max_left (1 : ℝ) ‖B‖
  have hrow (i : κ) := (norm_rowNormal_le B i).trans (le_max_right 1 _)
  refine ⟨H, hH, correctionFactor_mem_Ioo Fintype.card_pos hH hM, fun d hne u hstep => ?_⟩
  have hs : polyhedron B d (0 : X →L[ℝ] EuclideanSpace ℝ Empty) 0 = {p | B p ≤ d} := by
    simp [polyhedron]
  have hb := hbound d 0 (by rwa [hs])
  simp only [hs, violation_zero_eq] at hb
  exact ⟨halfspaceCorrection_infDist_sq_le_geometric hne hH hM hb hrow hstep,
    fun _ hε _ hn => halfspaceCorrection_infDist_le_epsilon hne hH hM hb hrow hstep hε hn⟩

end Optimlib.Mixed
