/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Problem.IntegralPolyhedron
public import Optimlib.Analysis.TotallyUnimodular
import Mathlib.Analysis.Convex.KreinMilman

/-!
# The Hoffman–Kruskal theorem

Total unimodularity is equivalent to integrality of the nonnegative inequality
system for every integer right-hand side. Coordinate boxes handle unbounded
systems. Conversely, extending a solution of a square subsystem by zeros gives
a vertex after shifting the solution by an integer vector.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

open Matrix IntegerPolyhedron

variable {m n : Type*} [Fintype n]

/-- A bounded polyhedron is integral exactly when every vertex is integral.
Finiteness of the vertex set removes the closure from Krein–Milman. -/
theorem IsPolyhedralSet.integral_iff_extremePoints_subset {S : Set (EuclideanSpace ℝ n)}
    (hS : IsPolyhedralSet S) (hb : Bornology.IsBounded S) :
    Integral S ↔ S.extremePoints ℝ ⊆ Set.range ι := by
  refine ⟨Integral.extremePoints_subset, fun he => ?_⟩
  have hc := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS.isClosed, hb⟩
  have h := closure_convexHull_extremePoints hc hS.convex
  rw [(hS.finite_extremePoints.isClosed_convexHull ℝ).closure_eq] at h
  rw [Integral, image_ι_Z]
  exact Set.Subset.antisymm
    (h.ge.trans (convexHull_mono (Set.subset_inter extremePoints_subset he)))
    (convexHull_min Set.inter_subset_left hS.convex)

variable [Fintype m] {A : Matrix m n ℤ}

namespace IntegerPolyhedron

/-- A vertex solves a nonsingular block of tight rows of `[A; -I]`. For a TU
matrix this block has determinant `±1`, so the vertex has integer coordinates. -/
theorem extremePoints_subset_of_tu (hA : A.IsTotallyUnimodular) (b : m → ℤ) :
    (P A b).extremePoints ℝ ⊆ Set.range ι := by
  classical
  intro x hx
  rw [P_eq_mulVec_le] at hx
  obtain ⟨r, _, hd, he⟩ := exists_active_submatrix hx
  obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype _).mp (tu_fromRows_neg_one hA) n r id
  apply mem_range_ι_iff.mpr
  refine integerPoint_of_unimodular ?_ he
  rw [← hs]
  cases s with
  | zero => exact (hd hs.symm).elim
  | neg_one => exact Or.inr rfl
  | one => exact Or.inl rfl

/-- Adding arbitrary integer lower and upper bounds preserves integrality for TU data. -/
theorem integral_inter_Icc_of_tu (hA : A.IsTotallyUnimodular) (b : m → ℤ) (l u : n → ℤ) :
    Integral (P A b ∩ Set.Icc (ι l) (ι u)) := by
  classical
  let M := fromRows (fromRows A (1 : Matrix n n ℤ)) (-1 : Matrix n n ℤ)
  let d := Sum.elim (Sum.elim b u) (-l)
  have hbox : P M d = P A b ∩ Set.Icc (ι l) (ι u) := by
    ext x
    have hn : integerPoint (-l) = -integerPoint l := by ext; simp [integerPoint]
    rw [mem_P_iff, Set.mem_inter_iff, mem_P_iff, Set.mem_Icc]
    unfold M d
    rw [fromRows_mulVec_le_integerPoint_iff, fromRows_mulVec_le_integerPoint_iff,
      Matrix.map_neg _ (map_neg _), Matrix.map_one _ (map_zero _) (map_one _),
      neg_mulVec, one_mulVec, hn, neg_le_neg_iff]
    exact ⟨fun ⟨hp, ⟨ha, hu⟩, hl⟩ => ⟨⟨hp, ha⟩, hl, hu⟩,
      fun ⟨⟨hp, ha⟩, hl, hu⟩ => ⟨hp, ⟨ha, hu⟩, hl⟩⟩
  have hb : Bornology.IsBounded (P M d) := by
    rw [hbox]
    have hc : IsCompact (Set.Icc (integerPoint l) (integerPoint u)) := isCompact_Icc
    exact (hc.image (PiLp.continuous_toLp 2 (fun _ : n => ℝ))).isBounded.subset
      fun x hx => ⟨x.ofLp, hx.2, rfl⟩
  rw [← hbox, (isPolyhedralSet_P M d).integral_iff_extremePoints_subset hb]
  exact extremePoints_subset_of_tu (tu_fromRows_neg_one hA.fromRows_one) d

/-- A feasible point belongs to the convex hull of integer points already inside
its floor-to-ceiling box. No global bound on the polyhedron is needed. -/
theorem integral_of_tu (hA : A.IsTotallyUnimodular) (b : m → ℤ) : Integral (P A b) := by
  rw [Integral, image_ι_Z]
  refine Set.Subset.antisymm ?_ (convexHull_min Set.inter_subset_left (isPolyhedralSet_P A b).convex)
  intro x hx
  let l : n → ℤ := fun i => ⌊x i⌋
  let u : n → ℤ := fun i => ⌈x i⌉
  have h := integral_inter_Icc_of_tu hA b l u
  have hx' : x ∈ P A b ∩ Set.Icc (ι l) (ι u) :=
    ⟨hx, fun i => Int.floor_le _, fun i => Int.le_ceil _⟩
  rw [Integral, image_ι_Z] at h
  rw [h] at hx'
  exact convexHull_mono (Set.inter_subset_inter_left _ Set.inter_subset_left) hx'

/-- In a nonnegative system the active kernel also fixes every zero coordinate. -/
theorem mem_extremePoints_P_iff {b : m → ℤ} {x : EuclideanSpace ℝ n} (hx : x ∈ P A b) :
    x ∈ (P A b).extremePoints ℝ ↔
      ∀ v : n → ℝ, (∀ i, (A.map (Int.castRingHom ℝ) *ᵥ x.ofLp) i = integerPoint b i →
        (A.map (Int.castRingHom ℝ) *ᵥ v) i = 0) → (∀ j, x j = 0 → v j = 0) → v = 0 := by
  classical
  rw [P_eq_mulVec_le] at hx ⊢
  rw [mem_extremePoints_iff_mulVec_activeKer hx, fromRows_map, Matrix.map_neg _ (map_neg _),
    Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [fromRows_mulVec, neg_mulVec, one_mulVec, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    integerPoint, Pi.zero_apply, Pi.neg_apply, Int.cast_zero, neg_eq_zero, and_imp]

variable {k : Type*} [Fintype k] {c : k → n}

omit [Fintype m] in
private theorem submatrix_mulVec_of_support (M : Matrix m n ℝ) (r : k → m)
    (hc : Function.Injective c) {x : n → ℝ} (hx : ∀ j ∉ Set.range c, x j = 0) (i : k) :
    (M.submatrix r c *ᵥ (x ∘ c)) i = (M *ᵥ x) (r i) := by
  unfold mulVec dotProduct
  exact Fintype.sum_of_injective c hc _ _ (fun j hj => by rw [hx j hj, mul_zero]) (fun _ => rfl)

variable [DecidableEq k]

/-- Extend a nonnegative solution on a nonsingular square block by zeros. If its
selected row values are integers, some integer right-hand side makes it a vertex. -/
theorem exists_extremePoint_of_submatrix (r : k → m) (hc : Function.Injective c)
    (hd : (A.submatrix r c).det ≠ 0) {u : k → ℝ} (hu : 0 ≤ u)
    (hi : (A.submatrix r c).map (Int.castRingHom ℝ) *ᵥ u ∈ Set.range integerPoint) :
    ∃ (b : m → ℤ) (x : EuclideanSpace ℝ n), x ∈ (P A b).extremePoints ℝ ∧ x.ofLp ∘ c = u := by
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 (Function.extend c u 0)
  have hxc : x.ofLp ∘ c = u := funext (hc.extend_apply _ _)
  have hx0 (j : n) (hj : j ∉ Set.range c) : x j = 0 :=
    Function.extend_apply' (f := c) u 0 j hj
  have hn : 0 ≤ x := by
    intro j
    by_cases hj : j ∈ Set.range c
    · obtain ⟨i, rfl⟩ := hj
      exact (hu i).trans_eq (congrFun hxc i).symm
    · exact (hx0 j hj).ge
  let M := A.map (Int.castRingHom ℝ)
  let b : m → ℤ := fun i => ⌈(M *ᵥ x.ofLp) i⌉
  have hx : x ∈ P A b := ⟨hn, fun _ => Int.le_ceil _⟩
  obtain ⟨z, hz⟩ := hi
  have htight (i : k) : (M *ᵥ x.ofLp) (r i) = integerPoint b (r i) := by
    have he : (M *ᵥ x.ofLp) (r i) = (z i : ℝ) := by
      rw [← submatrix_mulVec_of_support M r hc hx0 i, hxc]
      exact (congrFun hz i).symm
    simp only [integerPoint, b, he, Int.ceil_intCast]
  refine ⟨b, x, (mem_extremePoints_P_iff hx).mpr ?_, hxc⟩
  intro v hv hvx
  have hv0 (j : n) (hj : j ∉ Set.range c) : v j = 0 := hvx j (hx0 j hj)
  have hD : IsUnit (M.submatrix r c) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_intCast_ne_zero hd))
  have hvc : v ∘ c = 0 := by
    apply mulVec_injective_of_isUnit hD
    rw [mulVec_zero]
    funext i
    rw [submatrix_mulVec_of_support M r hc hv0 i]
    exact hv (r i) (htight i)
  funext j
  by_cases hj : j ∈ Set.range c
  · obtain ⟨i, rfl⟩ := hj
    exact congrFun hvc i
  · exact hv0 j hj

-- Subtracting integer parts makes the solution nonnegative while preserving
-- integrality of the selected row values. The embedding lemma now applies.
private theorem integral_submatrix_solution
    (h : ∀ b : m → ℤ, (P A b).extremePoints ℝ ⊆ Set.range ι)
    (r : k → m) (hc : Function.Injective c) (hd : (A.submatrix r c).det ≠ 0)
    {d : k → ℤ} {y : k → ℝ} (hy : (A.submatrix r c).map (Int.castRingHom ℝ) *ᵥ y = integerPoint d) :
    y ∈ Set.range integerPoint := by
  let f : k → ℤ := fun i => ⌊y i⌋
  have hn : 0 ≤ y - integerPoint f := fun i => sub_nonneg.mpr (Int.floor_le _)
  have hi : (A.submatrix r c).map (Int.castRingHom ℝ) *ᵥ (y - integerPoint f) ∈
      Set.range integerPoint := by
    refine ⟨d - A.submatrix r c *ᵥ f, ?_⟩
    rw [mulVec_sub, hy, ← integerPoint_mulVec]
    ext i
    simp [integerPoint]
  obtain ⟨b, x, hx, hxc⟩ := exists_extremePoint_of_submatrix r hc hd hn hi
  obtain ⟨z, hz⟩ := h b hx
  rw [← hz] at hxc
  refine ⟨z ∘ c + f, ?_⟩
  funext i
  have he : (z (c i) : ℝ) = y i - ↑(f i) := congrFun hxc i
  simp [integerPoint, he]

end IntegerPolyhedron

/-- Vertex form of Hoffman–Kruskal. The universal quantifier over all integer
right-hand sides tests every column of the inverse of every nonsingular minor. -/
theorem hoffmanKruskal_extremePoints (A : Matrix m n ℤ) :
    A.IsTotallyUnimodular ↔ ∀ b : m → ℤ, (P A b).extremePoints ℝ ⊆ Set.range ι := by
  refine ⟨extremePoints_subset_of_tu, ?_⟩
  intro h k r c _ hc
  let D := A.submatrix r c
  by_cases hd : D.det = 0
  · exact ⟨0, SignType.coe_zero.trans hd.symm⟩
  have hdet : D.det = 1 ∨ D.det = -1 := by
    apply (det_eq_one_or_neg_one_iff_inverse_columns hd).mpr
    intro j
    apply integral_submatrix_solution h r hc hd (d := Pi.single j 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_intCast_ne_zero hd)),
      one_mulVec]
    funext i
    simp [integerPoint, Pi.single_apply]
  rcases hdet with hpos | hneg
  · exact ⟨1, SignType.coe_one.trans hpos.symm⟩
  · exact ⟨-1, SignType.coe_neg_one.trans hneg.symm⟩

/-- Hoffman–Kruskal: an integer matrix is totally unimodular iff every integer
right-hand side defines an integral nonnegative system, including empty or unbounded ones. -/
theorem hoffmanKruskal (A : Matrix m n ℤ) :
    A.IsTotallyUnimodular ↔ ∀ b : m → ℤ, Integral (P A b) :=
  ⟨integral_of_tu, fun h => (hoffmanKruskal_extremePoints A).mpr fun b =>
    (h b).extremePoints_subset⟩

end Optimlib
