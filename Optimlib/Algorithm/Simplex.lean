module

public import Optimlib.Problem.LinearProgram

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

local notation "X" => EuclideanSpace ℝ ι

structure LPBasis (A : X →L[ℝ] Y) where
  basic : Set ι
  solve : Y →L[ℝ] X
  rightInv : ∀ b, A (solve b) = b
  support : ∀ b i, i ∉ basic → solve b i = 0
  leftInv : ∀ x, (∀ i, i ∉ basic → x i = 0) → solve (A x) = x

namespace LPBasis

variable {A : EuclideanSpace ℝ ι →L[ℝ] Y} (B : LPBasis A) {b : Y} {c : EuclideanSpace ℝ ι} {i j : ι}

noncomputable def reducedCost (c : X) : X := c - A.adjoint (B.solve.adjoint c)

noncomputable def direction (j : ι) : X :=
  EuclideanSpace.single j (1 : ℝ) - B.solve (A (EuclideanSpace.single j 1))

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ Y] in
theorem feasible (hb : 0 ≤ B.solve b) : B.solve b ∈ lpFeasible A b :=
  mem_lpFeasible_iff.mpr ⟨B.rightInv b, hb⟩

omit [DecidableEq ι] in
theorem optimal (hb : 0 ≤ B.solve b) (hc : 0 ≤ B.reducedCost c) :
    B.solve b ∈ minimizers (fun x => ⟪c, x⟫) (lpFeasible A b) ∧
    B.solve.adjoint c ∈ minimizers (fun y => -⟪b, y⟫) (lpDualFeasible A c) := by
  apply lp_optimal_of_eq (B.feasible hb) (mem_lpDualFeasible_iff.mpr hc)
  rw [real_inner_comm _ b, B.solve.adjoint_inner_left]

omit [Fintype ι] [FiniteDimensional ℝ Y] in
theorem map_direction (j : ι) : A (B.direction j) = 0 := by
  rw [direction, map_sub, B.rightInv, sub_self]

omit [Fintype ι] [FiniteDimensional ℝ Y] in
theorem direction_outside (hi : i ∉ B.basic) (j : ι) :
    B.direction j i = if i = j then 1 else 0 := by
  simp [direction, B.support _ _ hi, PiLp.single_apply]

theorem cost_direction (c : X) (j : ι) : ⟪c, B.direction j⟫ = B.reducedCost c j := by
  have h : ⟪c, B.direction j⟫ = ⟪B.reducedCost c, EuclideanSpace.single j (1 : ℝ)⟫ := by
    rw [direction, inner_sub_right, reducedCost, inner_sub_left, A.adjoint_inner_left,
      B.solve.adjoint_inner_left]
  simpa [EuclideanSpace.inner_single_right] using h

theorem entering (hc : B.reducedCost c j < 0) : j ∉ B.basic := by
  intro hj
  have h : B.direction j = 0 := by
    apply sub_eq_zero.mpr
    exact (B.leftInv _ fun k hk => by
      simp [show k ≠ j from fun e => hk (e ▸ hj)]).symm
  rw [← B.cost_direction, h, inner_zero_right] at hc
  exact lt_irrefl _ hc

omit [FiniteDimensional ℝ Y] in
noncomputable def exchange (hj : j ∉ B.basic) (hi : B.direction j i ≠ 0) : LPBasis A := by
  let d := B.direction j
  have hne : d i ≠ 0 := hi
  have hd : d j = 1 := by simp [d, B.direction_outside hj]
  have hz : ∀ k, k ∉ B.basic → k ≠ j → d k = 0 := by
    intro k hk hkj
    simp [d, B.direction_outside hk, hkj]
  let p := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => ℝ) i).comp B.solve
  refine ⟨(insert j B.basic) \ {i}, B.solve - ((d i)⁻¹ • p).smulRight d, ?_, ?_, ?_⟩
  · intro y
    change A (B.solve y - ((d i)⁻¹ * B.solve y i) • d) = y
    rw [map_sub, B.rightInv, map_smul, show A d = 0 from B.map_direction j, smul_zero, sub_zero]
  · intro y k hk
    change B.solve y k - (d i)⁻¹ * B.solve y i * d k = 0
    by_cases h : k = i
    · subst k
      field_simp
      ring
    · have hout : k ∉ insert j B.basic := fun he => hk ⟨he, h⟩
      simp only [Set.mem_insert_iff, not_or] at hout
      simp [B.support y k hout.2, hz k hout.2 hout.1]
  · intro x hx
    have xi : x i = 0 := hx i (fun h => h.2 rfl)
    have he : B.solve (A x) = x - x j • d := by
      have hs : ∀ k, k ∉ B.basic → (x - x j • d) k = 0 := by
        intro k hk
        change x k - x j * d k = 0
        by_cases h : k = j
        · simp [h, hd]
        · have xk := hx k (fun he => (Set.mem_insert_iff.mp he.1).elim h hk)
          simp [xk, hz k hk h]
      simpa only [map_sub, map_smul, show A d = 0 from B.map_direction j, smul_zero, sub_zero]
        using B.leftInv _ hs
    change B.solve (A x) - ((d i)⁻¹ * B.solve (A x) i) • d = x
    have ht : (d i)⁻¹ * B.solve (A x) i = -x j := by
      rw [he]
      change (d i)⁻¹ * (x i - x j * d i) = -x j
      rw [xi]
      field_simp
      ring
    rw [ht, he, neg_smul, sub_neg_eq_add, sub_add_cancel]

noncomputable def pivot (hj : j ∉ B.basic) (hi : B.direction j i < 0) : LPBasis A :=
  B.exchange hj hi.ne

def Leaves (b : Y) (j i : ι) : Prop :=
  B.direction j i < 0 ∧ ∀ k, B.direction j k < 0 →
    B.solve b i / -B.direction j i ≤ B.solve b k / -B.direction j k

omit [FiniteDimensional ℝ Y] in
theorem pivot_solve (hj : j ∉ B.basic) (hi : B.direction j i < 0) (b : Y) :
    (B.pivot hj hi).solve b = B.solve b + (B.solve b i / -B.direction j i) • B.direction j := by
  change B.solve b - ((B.direction j i)⁻¹ * B.solve b i) • B.direction j = _
  rw [div_neg, div_eq_mul_inv, mul_comm (B.solve b i), neg_smul, ← sub_eq_add_neg]

omit [FiniteDimensional ℝ Y] in
theorem exists_leaving (b : Y) (hd : ¬0 ≤ B.direction j) : ∃ i, B.Leaves b j i := by
  have hn : {k | B.direction j k < 0}.Nonempty := by
    by_contra he
    exact hd fun k => le_of_not_gt fun hk => he ⟨k, hk⟩
  obtain ⟨k, hk, hm⟩ := Set.exists_min_image _ (fun k => B.solve b k / -B.direction j k)
    (Set.toFinite _) hn
  exact ⟨k, hk, hm⟩

omit [FiniteDimensional ℝ Y] in
theorem pivot_feasible (hb : 0 ≤ B.solve b) (hj : j ∉ B.basic) (hl : B.Leaves b j i) :
    0 ≤ (B.pivot hj hl.1).solve b := by
  rw [B.pivot_solve]
  let t := B.solve b i / -B.direction j i
  have ht : 0 ≤ t := div_nonneg (hb i) (neg_nonneg.mpr hl.1.le)
  intro k
  change 0 ≤ B.solve b k + t * B.direction j k
  rcases lt_or_ge (B.direction j k) 0 with hk | hk
  · have h : t * -B.direction j k ≤ B.solve b k :=
      (le_div_iff₀ (neg_pos.mpr hk)).mp (hl.2 k hk)
    linarith
  · exact add_nonneg (hb k) (mul_nonneg ht hk)

theorem pivot_cost (hj : j ∉ B.basic) (hi : B.direction j i < 0) (b : Y) (c : X) :
    ⟪c, (B.pivot hj hi).solve b⟫ = ⟪c, B.solve b⟫ +
      B.solve b i / -B.direction j i * B.reducedCost c j := by
  rw [pivot_solve, inner_add_right, real_inner_smul_right, cost_direction]

theorem unbounded (hb : 0 ≤ B.solve b) (hc : B.reducedCost c j < 0)
    (hd : 0 ≤ B.direction j) : optimalValue (fun x => ⟪c, x⟫) (lpFeasible A b) = ⊥ := by
  apply eq_bot_iff.mpr
  by_contra! h
  obtain ⟨r, _, hr⟩ := EReal.lt_iff_exists_real_btwn.mp h
  let t := max 0 ((⟪c, B.solve b⟫ - r) / -B.reducedCost c j)
  have ht : 0 ≤ t := le_max_left _ _
  have hs : ⟪c, B.solve b⟫ - r ≤ t * -B.reducedCost c j :=
    (div_le_iff₀ (neg_pos.mpr hc)).mp (le_max_right _ _)
  have hx : B.solve b + t • B.direction j ∈ lpFeasible A b := by
    refine mem_lpFeasible_iff.mpr ⟨?_, add_nonneg hb (fun k => mul_nonneg ht (hd k))⟩
    rw [map_add, B.rightInv, map_smul, B.map_direction, smul_zero, add_zero]
  apply hr.not_ge
  refine (optimalValue_le (fun x => ⟪c, x⟫) hx).trans (EReal.coe_le_coe ?_)
  rw [inner_add_right, real_inner_smul_right, cost_direction]
  linarith

theorem step (hb : 0 ≤ B.solve b) (c : X) :
    B.solve b ∈ minimizers (fun x => ⟪c, x⟫) (lpFeasible A b) ∨
    optimalValue (fun x => ⟪c, x⟫) (lpFeasible A b) = ⊥ ∨
    ∃ j i, ∃ hc : B.reducedCost c j < 0, ∃ hl : B.Leaves b j i,
      let B' := B.pivot (B.entering hc) hl.1
      B'.solve b ∈ lpFeasible A b ∧ ⟪c, B'.solve b⟫ ≤ ⟪c, B.solve b⟫ ∧
      (0 < B.solve b i → ⟪c, B'.solve b⟫ < ⟪c, B.solve b⟫) := by
  by_cases h : ∃ j, B.reducedCost c j < 0
  · obtain ⟨j, hc⟩ := h
    by_cases hd : 0 ≤ B.direction j
    · exact Or.inr (Or.inl (B.unbounded hb hc hd))
    obtain ⟨i, hl⟩ := B.exists_leaving b hd
    refine Or.inr (Or.inr ⟨j, i, hc, hl, (B.pivot (B.entering hc) hl.1).feasible
      (B.pivot_feasible hb (B.entering hc) hl), ?_⟩)
    rw [pivot_cost]
    have hp := neg_pos.mpr hl.1
    exact ⟨add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hb i) hp.le) hc.le),
      fun hi => add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (div_pos hi hp) hc)⟩
  · exact Or.inl (B.optimal hb (fun k => le_of_not_gt fun hk => h ⟨k, hk⟩)).1

end LPBasis
end Optimlib
