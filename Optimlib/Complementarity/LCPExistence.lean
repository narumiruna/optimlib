/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Complementarity.Linear
public import Optimlib.Variational.VIExistence

/-!
# Existence for a P-matrix linear complementarity problem

On a sufficiently large box the VI cannot attain an upper bound. Tests toward
zero control the size of the candidate, then tests upward give dual feasibility.
No symmetry of the matrix or strong monotonicity of the field is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι

omit [DecidableEq ι] in
private theorem lcp_box (u : V) : IsCompact (Set.Icc 0 u) ∧ Convex ℝ (Set.Icc 0 u) := by
  let L : (ι → ℝ) →ₗ[ℝ] V :=
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Set.Icc 0 u = L '' Set.Icc (0 : ι → ℝ) u.ofLp := by
    ext x
    constructor
    · intro hx
      exact ⟨x.ofLp, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  rw [he]
  exact ⟨isCompact_Icc.image L.continuous_of_finiteDimensional, (convex_Icc _ _).linear_image L⟩

theorem IsPMatrix.exists_lcp {M : Matrix ι ι ℝ} (hM : IsPMatrix M) (q : V) :
    ∃ x, IsLCPSolution M q x := by
  let B := ‖q‖ / pMatrixAlpha M + 1
  let u : V := WithLp.toLp 2 fun _ => B
  let F := fun x => M.toEuclideanLin x + q
  have hB : 0 < B := add_pos_of_nonneg_of_pos (div_nonneg (norm_nonneg _) hM.alpha_pos.le) one_pos
  have hne : (Set.Icc 0 u).Nonempty := ⟨0, le_rfl, fun _ => hB.le⟩
  have hc : Continuous F := M.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const
  obtain ⟨x, hx'⟩ := exists_isVISolution_compact_convex (F := F) hne
    (lcp_box u).1 (lcp_box u).2 hc.continuousOn
  have hx : 0 ≤ x := hx'.1.1
  have hxu : x ≤ u := hx'.1.2
  have hcoord (i : ι) (r : ℝ) (ha : 0 ≤ x i + r) (hb : x i + r ≤ B) : 0 ≤ r * F x i := by
    have hm : x + EuclideanSpace.single i r ∈ Set.Icc 0 u := by
      constructor
      · intro j
        by_cases hj : j = i
        · simpa [hj, EuclideanSpace.single] using ha
        · simpa [EuclideanSpace.single, hj] using hx j
      · intro j
        by_cases hj : j = i
        · simpa [hj, u, EuclideanSpace.single] using hb
        · simpa [EuclideanSpace.single, hj] using hxu j
    simpa only [add_sub_cancel_left, EuclideanSpace.inner_single_right, starRingEnd_apply,
      star_trivial] using hx'.2 _ hm
  have hdown (i : ι) : x i * F x i ≤ 0 := by
    simpa using hcoord i (-x i) (by simp) (by simpa using hB.le)
  have hu : ‖x‖ < B := (hM.norm_le_of_mul_nonpos hdown).trans_lt (lt_add_one _)
  refine ⟨x, (isLCPSolution_iff M q x).mpr fun i => ?_⟩
  have hi : x i < B := lt_of_le_of_lt ((le_abs_self _).trans (PiLp.norm_apply_le x i)) hu
  have hs : 0 ≤ F x i := nonneg_of_mul_nonneg_right
    (hcoord i (B - x i) (by linarith) (by linarith)) (sub_pos.mpr hi)
  exact ⟨hx i, hs, le_antisymm (hdown i) (mul_nonneg (hx i) hs)⟩

theorem isPMatrix_iff_forall_existsUnique_lcp (M : Matrix ι ι ℝ) :
    IsPMatrix M ↔ ∀ q : V, ∃! x, IsLCPSolution M q x := by
  constructor
  · intro hM q
    obtain ⟨x, hx⟩ := hM.exists_lcp q
    exact ⟨x, hx, fun _ hy => hy.unique hx hM⟩
  · intro h
    exact (isPMatrix_iff_lcp_unique M).mpr fun q _ _ hx hy => (h q).unique hx hy

end Optimlib
