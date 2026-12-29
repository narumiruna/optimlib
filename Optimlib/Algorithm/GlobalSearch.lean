/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Card
public import Optimlib.Analysis.Convergence
public import Optimlib.Problem.Basic

/-!
# Lipschitz global search

A feasible finite net gives an interval containing the optimal value. A cover by
cells also allows separate lower bounds: stop when no cell can improve on the
incumbent by more than the tolerance.

On `[a,b]ᶥ` with the sup metric, sample the lower corner of each closed subbox.
With `n > 0` subdivisions per axis, the spacing is `(b - a) / n` and at most
`n ^ Fintype.card ι` evaluations suffice for one grid. Dyadic refinement reaches
any positive objective tolerance. This is not an exact minimization guarantee.
-/

@[expose] public section

set_option autoImplicit false

open scoped NNReal

namespace Optimlib.GlobalSearch

section Certificates

variable {X J : Type*} {f : X → ℝ} {S : Set X} {x y : X} {lower : J → ℝ} {ε : ℝ}

/-- A feasible incumbent passes the gap test against every proposed lower bound.
The test itself needs neither a minimizer nor the true optimal value. -/
def CanStop (f : X → ℝ) (S : Set X) (x : X) (lower : J → ℝ) (ε : ℝ) : Prop :=
  x ∈ S ∧ ∀ j, f x - lower j ≤ ε

/-- Coverage and validity on each cell make the stopping test a global certificate. -/
theorem CanStop.optimalValue_bounds (h : CanStop f S x lower ε) {cells : J → Set X}
    (hcover : S ⊆ ⋃ j, cells j) (hvalid : ∀ j, ∀ z ∈ cells j, lower j ≤ f z) :
    ↑(f x - ε) ≤ optimalValue f S ∧ optimalValue f S ≤ f x := by
  refine ⟨le_optimalValue_iff.mpr fun z hz => ?_, optimalValue_le f h.1⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover hz)
  exact EReal.coe_le_coe ((sub_le_comm.mp (h.2 j)).trans (hvalid j z hj))

variable [PseudoMetricSpace X] {G : Set X} {δ : ℝ} {L : ℝ≥0}

/-- A finite `δ`-net whose samples all belong to the feasible set. -/
structure IsFeasibleNet (S G : Set X) (δ : ℝ) : Prop where
  finite : G.Finite
  subset : G ⊆ S
  cover : ∀ z ∈ S, ∃ w ∈ G, dist w z ≤ δ

theorem IsFeasibleNet.exists_best (h : IsFeasibleNet S G δ) (hne : S.Nonempty)
    (f : X → ℝ) : (minimizers f G).Nonempty := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨w, hw, -⟩ := h.cover z hz
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image G f h.finite ⟨w, hw⟩
  exact ⟨p, hp, isMinOn_iff.mpr hmin⟩

private theorem lower_le_of_dist (hf : LipschitzOnWith L f S) (hx : x ∈ S) (hy : y ∈ S)
    (hd : dist x y ≤ δ) : f x - L * δ ≤ f y := by
  have h := hf.dist_le_mul x hx y hy
  rw [Real.dist_eq] at h
  exact sub_le_comm.mp ((le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left hd L.2)))

/-- The best sampled value is an upper bound. Subtracting `Lδ` gives a lower bound
on the whole feasible set, even if the true infimum is not attained. -/
theorem IsFeasibleNet.optimalValue_bounds (h : IsFeasibleNet S G δ)
    (hf : LipschitzOnWith L f S) (hx : x ∈ minimizers f G) :
    ↑(f x - L * δ) ≤ optimalValue f S ∧ optimalValue f S ≤ f x := by
  refine ⟨le_optimalValue_iff.mpr fun z hz => ?_, optimalValue_le f (h.subset hx.1)⟩
  obtain ⟨w, hw, hd⟩ := h.cover z hz
  exact EReal.coe_le_coe ((sub_le_sub_right (hx.2 hw) _).trans
    (lower_le_of_dist hf (h.subset hw) hz hd))

/-- Real objective gap to any global minimizer. -/
theorem IsFeasibleNet.gap (h : IsFeasibleNet S G δ) (hf : LipschitzOnWith L f S)
    (hx : x ∈ minimizers f G) (hy : y ∈ minimizers f S) :
    0 ≤ f x - f y ∧ f x - f y ≤ L * δ := by
  have hl := (h.optimalValue_bounds hf hx).1.trans (optimalValue_le f hy.1)
  exact ⟨sub_nonneg.mpr (hy.2 (h.subset hx.1)), sub_le_comm.mp (EReal.coe_le_coe_iff.mp hl)⟩

end Certificates

/-! ## Uniform subdivision in the sup metric -/

variable {ι : Type*} {a b : ℝ} {n : ℕ} {j : ι → Fin n} {x : ι → ℝ}

/-- Closed box with the same interval in every coordinate. -/
def box (ι : Type*) (a b : ℝ) : Set (ι → ℝ) := Set.Icc (fun _ => a) (fun _ => b)

theorem box_nonempty (ι : Type*) (hab : a ≤ b) : (box ι a b).Nonempty :=
  Set.nonempty_Icc.mpr fun _ => hab

/-- Side length of each subbox for `n > 0`. -/
noncomputable def spacing (a b : ℝ) (n : ℕ) : ℝ := (b - a) / n

theorem spacing_nonneg (hab : a ≤ b) (n : ℕ) : 0 ≤ spacing a b n :=
  div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)

/-- The sample for a multi-index is the lower corner of its cell. -/
noncomputable def corner (a b : ℝ) (j : ι → Fin n) (i : ι) : ℝ :=
  a + (j i).val * spacing a b n

/-- Closed subboxes may share faces. -/
noncomputable def cell (a b : ℝ) (j : ι → Fin n) : Set (ι → ℝ) :=
  Set.Icc (corner a b j) (fun i => corner a b j i + spacing a b n)

/-- All distinct points to evaluate, including just one point if `a = b` and `n > 0`. -/
noncomputable def grid (ι : Type*) (a b : ℝ) (n : ℕ) : Set (ι → ℝ) :=
  Set.range (corner a b : (ι → Fin n) → ι → ℝ)

theorem corner_mem_cell (hab : a ≤ b) (j : ι → Fin n) : corner a b j ∈ cell a b j :=
  ⟨le_rfl, fun _ => le_add_of_nonneg_right (spacing_nonneg hab n)⟩

private theorem endpoint (a b : ℝ) (hn : 0 < n) : a + n * spacing a b n = b := by
  rw [spacing, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne', add_sub_cancel]

theorem cell_subset_box (hab : a ≤ b) (hn : 0 < n) (j : ι → Fin n) :
    cell a b j ⊆ box ι a b := by
  have hd := spacing_nonneg hab n
  refine Set.Icc_subset_Icc (fun i => le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd))
    (fun i => ?_)
  calc
    corner a b j i + spacing a b n = a + ((j i).val.succ : ℝ) * spacing a b n := by
      rw [corner, Nat.cast_succ, add_mul, one_mul, add_assoc]
    _ ≤ a + n * spacing a b n := by
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (j i).isLt) hd) _
    _ = b := endpoint a b hn

private theorem exists_interval {u d : ℝ} (hn : 0 < n) (hl : a ≤ u) (hu : u ≤ a + n * d) :
    ∃ k : Fin n, a + k.val * d ≤ u ∧ u ≤ a + k.val * d + d := by
  induction n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at hu
    by_cases h : a + n * d ≤ u
    · exact ⟨Fin.last n, h, hu⟩
    · have hn' : 0 < n := Nat.pos_of_ne_zero fun he => h (by simpa [he] using hl)
      obtain ⟨k, hk⟩ := ih hn' (le_of_not_ge h)
      exact ⟨k.castSucc, hk⟩

/-- Every point, including the upper endpoint in every coordinate, lies in a cell. -/
theorem iUnion_cell (ι : Type*) (hab : a ≤ b) (hn : 0 < n) :
    (⋃ j : ι → Fin n, cell a b j) = box ι a b := by
  refine Set.Subset.antisymm (Set.iUnion_subset (cell_subset_box hab hn)) fun z hz => ?_
  have h (i : ι) := exists_interval hn (hz.1 i) ((hz.2 i).trans_eq (endpoint a b hn).symm)
  choose k hk using h
  exact Set.mem_iUnion.mpr ⟨k, fun i => (hk i).1, fun i => (hk i).2⟩

variable [Fintype ι]

/-- One function evaluation per distinct sample is enough. -/
theorem grid_ncard_le (ι : Type*) [Fintype ι] (a b : ℝ) (n : ℕ) :
    (grid ι a b n).ncard ≤ n ^ Fintype.card ι := by
  rw [grid, ← Nat.card_coe_set_eq]
  refine (Finite.card_range_le _).trans ?_
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card]

/-- In a nondegenerate box the number of distinct samples is exactly `n ^ dim`. -/
theorem grid_ncard (ι : Type*) [Fintype ι] (hab : a < b) (hn : 0 < n) :
    (grid ι a b n).ncard = n ^ Fintype.card ι := by
  have hd : 0 < spacing a b n := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
  have hinj : Function.Injective (corner a b : (ι → Fin n) → ι → ℝ) := by
    intro k l h
    funext i
    exact Fin.ext (Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hd.ne'
      (add_left_cancel (congrFun h i))))
  rw [grid, Set.ncard_range_of_injective hinj, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card]

theorem dist_corner_le (hab : a ≤ b) (hx : x ∈ cell a b j) :
    dist (corner a b j) x ≤ spacing a b n := by
  refine (dist_pi_le_iff (spacing_nonneg hab n)).mpr fun i => ?_
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hx.1 i))]
  exact sub_le_iff_le_add'.mpr (hx.2 i)

theorem grid_isFeasibleNet (ι : Type*) [Fintype ι] (hab : a ≤ b) (hn : 0 < n) :
    IsFeasibleNet (box ι a b) (grid ι a b n) (spacing a b n) := by
  refine ⟨Set.finite_range _, Set.range_subset_iff.mpr fun k =>
    cell_subset_box hab hn k (corner_mem_cell hab k), fun z hz => ?_⟩
  rw [← iUnion_cell ι hab hn] at hz
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
  exact ⟨corner a b k, Set.mem_range_self k, dist_corner_le hab hk⟩

/-! ## Cell bounds and termination -/

variable {f : (ι → ℝ) → ℝ} {L : ℝ≥0} {ε : ℝ}

/-- On the compact box, compare an actual best sample with an attained optimum. -/
theorem exists_grid_gap (hab : a ≤ b) (hn : 0 < n) (hf : LipschitzOnWith L f (box ι a b)) :
    ∃ z ∈ minimizers f (grid ι a b n), ∃ y ∈ minimizers f (box ι a b),
      0 ≤ f z - f y ∧ f z - f y ≤ L * spacing a b n := by
  have h := grid_isFeasibleNet ι hab hn
  have hne := box_nonempty ι hab
  obtain ⟨z, hz⟩ := h.exists_best hne f
  obtain ⟨y, hy⟩ := minimizers_nonempty_of_isCompact isCompact_Icc hne hf.continuousOn
  exact ⟨z, hz, y, hy, h.gap hf hz hy⟩

/-- Lower bound proposed for one cell using the value at its corner. -/
noncomputable def cellLower (f : (ι → ℝ) → ℝ) (a b : ℝ) (L : ℝ≥0) (j : ι → Fin n) : ℝ :=
  f (corner a b j) - L * spacing a b n

theorem cellLower_le (hab : a ≤ b) (hn : 0 < n) (hf : LipschitzOnWith L f (box ι a b))
    (hx : x ∈ cell a b j) : cellLower f a b L j ≤ f x :=
  lower_le_of_dist hf (cell_subset_box hab hn j (corner_mem_cell hab j))
    (cell_subset_box hab hn j hx) (dist_corner_le hab hx)

/-- A successful test certifies the incumbent even if it is not a grid point. -/
theorem grid_stop_bounds (hab : a ≤ b) (hn : 0 < n) (hf : LipschitzOnWith L f (box ι a b))
    (hstop : CanStop f (box ι a b) x (cellLower (n := n) f a b L) ε) :
    ↑(f x - ε) ≤ optimalValue f (box ι a b) ∧ optimalValue f (box ι a b) ≤ f x :=
  hstop.optimalValue_bounds (iUnion_cell ι hab hn).ge fun _ _ => cellLower_le hab hn hf

/-- At least `L(b-a)/ε` subdivisions per axis suffice for every best sample to pass.
Validity of `L` is needed for `grid_stop_bounds`, not for this arithmetic test. -/
theorem grid_canStop (hab : a ≤ b) (hn : 0 < n) (hε : 0 < ε)
    (hcount : L * (b - a) / ε ≤ n) (hx : x ∈ minimizers f (grid ι a b n)) :
    CanStop f (box ι a b) x (cellLower (n := n) f a b L) ε := by
  refine ⟨(grid_isFeasibleNet ι hab hn).subset hx.1, fun k => ?_⟩
  have hd : L * spacing a b n ≤ ε :=
    le_epsilon_of_le_div hn hε (mul_div_assoc (L : ℝ) (b - a) n).ge hcount
  have h : f x ≤ f (corner a b k) := hx.2 (Set.mem_range_self k)
  unfold cellLower
  linarith

/-- Repeated bisection in all coordinates reaches the stopping test in finite depth.
At all later depths the same objective tolerance is guaranteed. -/
theorem exists_dyadic_stop (hab : a ≤ b) (hf : LipschitzOnWith L f (box ι a b))
    (hε : 0 < ε) : ∃ k : ℕ, ∀ m ≥ k, ∃ z ∈ minimizers f (grid ι a b (2 ^ m)),
      CanStop f (box ι a b) z (cellLower (n := 2 ^ m) f a b L) ε ∧
      ↑(f z - ε) ≤ optimalValue f (box ι a b) ∧ optimalValue f (box ι a b) ≤ f z := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ⌈L * (b - a) / ε⌉₊ (show 1 < (2 : ℕ) by decide)
  refine ⟨k, fun m hm => ?_⟩
  have hn : 0 < 2 ^ m := pow_pos (by decide) _
  obtain ⟨z, hz⟩ := (grid_isFeasibleNet ι hab hn).exists_best (box_nonempty ι hab) f
  have h := grid_canStop hab hn hε (Nat.ceil_le.mp
    (hk.le.trans (Nat.pow_le_pow_right (by decide) hm))) hz
  exact ⟨z, hz, h, grid_stop_bounds hab hn hf h⟩

end Optimlib.GlobalSearch
