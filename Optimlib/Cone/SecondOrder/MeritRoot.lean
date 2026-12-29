/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.Merit

/-!
# Displacement of the Fischer–Burmeister square root

For `‖w‖ ≤ 1`, evaluate a Jordan square against `(1, w)`. The result is the squared
norm of a linear image. Its square root therefore admits a uniform displacement
bound, even at a zero eigenvalue. The extreme directions recover the scalar coordinate
of the root, and comparing opposite directions controls the vector coordinate.
-/

public section

open scoped RealInnerProductSpace Topology
open Asymptotics NormedSpace

namespace Optimlib

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

/-- The scalar term lets us use the closed unit ball even when `E` is trivial. -/
private def rootProbe (w : E) (x : V) : V :=
  WithLp.toLp 2 (Real.sqrt (1 - ‖w‖ ^ 2) * x.fst, x.snd + x.fst • w)

private theorem rootProbe_sq {w : E} (hw : ‖w‖ ≤ 1) (x : V) :
    ‖rootProbe w x‖ ^ 2 = (socSquare x).fst + ⟪(socSquare x).snd, w⟫ := by
  have hw' : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [WithLp.prod_norm_sq_eq_of_L2, socSquare_fst, socSquare_snd, real_inner_smul_left]
  simp only [rootProbe, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs,
    mul_pow, Real.sq_sqrt hw', norm_add_sq_real, norm_smul, real_inner_smul_right]
  ring

private theorem inner_le_of_unitBall {w : E} (hw : ‖w‖ ≤ 1) (a : E) :
    |⟪a, w⟫| ≤ ‖a‖ :=
  (abs_real_inner_le_norm a w).trans (mul_le_of_le_one_right (norm_nonneg _) hw)

private theorem rootProbe_sq_le {w : E} (hw : ‖w‖ ≤ 1) (x : V) :
    ‖rootProbe w x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
  rw [rootProbe_sq hw]
  have h := ((le_abs_self _).trans (inner_le_of_unitBall hw _)).trans
    ((mem_secondOrderCone _).mp (socSquare_mem x))
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rw [socSquare_fst] at h ⊢
  linarith

private def pairProbe (w : E) (p : V × V) : WithLp 2 (V × V) :=
  WithLp.toLp 2 (rootProbe w p.1, rootProbe w p.2)

private theorem pairProbe_norm {w : E} (hw : ‖w‖ ≤ 1) (p : V × V) :
    ‖pairProbe w p‖ = ‖rootProbe w (socFBRoot p.1 p.2)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [pairProbe, WithLp.toLp_fst, WithLp.toLp_snd, rootProbe_sq hw,
    socSquare_socFBRoot, WithLp.add_fst, WithLp.add_snd, inner_add_left]
  ring

private theorem pairProbe_le {w : E} (hw : ‖w‖ ≤ 1) (p : V × V) :
    ‖pairProbe w p‖ ≤ 2 * ‖p‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖rootProbe w p.1‖ ^ 2 + ‖rootProbe w p.2‖ ^ 2 ≤ _
  have h₁ := (sq_le_sq₀ (norm_nonneg p.1) (norm_nonneg p)).mpr (le_max_left _ _)
  have h₂ := (sq_le_sq₀ (norm_nonneg p.2) (norm_nonneg p)).mpr (le_max_right _ _)
  linarith only [rootProbe_sq_le hw p.1, rootProbe_sq_le hw p.2, h₁, h₂]

private theorem rootProbe_sub_le (p q : V × V) {w : E} (hw : ‖w‖ ≤ 1) :
    |‖rootProbe w (socFBRoot p.1 p.2)‖ - ‖rootProbe w (socFBRoot q.1 q.2)‖| ≤
      2 * ‖p - q‖ := by
  have sub (x y : V) : rootProbe w (x - y) = rootProbe w x - rootProbe w y := by
    apply WithLp.ofLp_injective 2
    simp [rootProbe, mul_sub, sub_smul, add_sub_add_comm]
  have h : pairProbe w p - pairProbe w q = pairProbe w (p - q) := by
    simp [pairProbe, ← WithLp.toLp_sub, sub]
  rw [← pairProbe_norm hw, ← pairProbe_norm hw]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [h]
  exact pairProbe_le hw _

private theorem normalize_direction (a : E) :
    ‖normalize a‖ ≤ 1 ∧ ⟪a, normalize a⟫ = ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  refine ⟨(norm_normalize ha).le, ?_⟩
  rw [NormedSpace.normalize, real_inner_smul_right, real_inner_self_eq_norm_mul_norm,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr ha)]

private theorem rootProbe_sq_eq {w : E} (hw : ‖w‖ ≤ 1) (x : V) :
    ‖rootProbe w x‖ ^ 2 = x.fst ^ 2 + ‖x.snd‖ ^ 2 + 2 * x.fst * ⟪x.snd, w⟫ := by
  rw [rootProbe_sq hw, socSquare_fst, socSquare_snd, real_inner_smul_left]

private theorem rootProbe_bounds {w : E} (hw : ‖w‖ ≤ 1) {x : V}
    (hx : x ∈ secondOrderCone E) :
    x.fst - ‖x.snd‖ ≤ ‖rootProbe w x‖ ∧ ‖rootProbe w x‖ ≤ x.fst + ‖x.snd‖ := by
  rw [mem_secondOrderCone] at hx
  have hx₀ := (norm_nonneg _).trans hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp (inner_le_of_unitBall hw x.snd)
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [rootProbe_sq_eq hw]
    linarith only [mul_le_mul_of_nonneg_left h₁ hx₀]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [rootProbe_sq_eq hw]
    linarith only [mul_le_mul_of_nonneg_left h₂ hx₀]

private theorem rootProbe_fst_le {x y : V} (hx : x ∈ secondOrderCone E)
    (hy : y ∈ secondOrderCone E) {d : ℝ}
    (h : ∀ w : E, ‖w‖ ≤ 1 → ‖rootProbe w x‖ - ‖rootProbe w y‖ ≤ d) :
    x.fst - y.fst ≤ d := by
  obtain ⟨hw, hwi⟩ := normalize_direction x.snd
  obtain ⟨hv, hvi⟩ := normalize_direction y.snd
  have hv' := (norm_neg _).trans_le hv
  have hx' := (mem_secondOrderCone _).mp hx
  have hy' := (mem_secondOrderCone _).mp hy
  -- The two extreme probe norms sum to twice the scalar coordinate.
  have hmax : ‖rootProbe (normalize x.snd) x‖ = x.fst + ‖x.snd‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by linarith [norm_nonneg x.snd])).mp
    rw [rootProbe_sq_eq hw, hwi]
    ring
  have hmin : ‖rootProbe (-normalize y.snd) y‖ = y.fst - ‖y.snd‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (sub_nonneg.mpr hy')).mp
    rw [rootProbe_sq_eq hv', inner_neg_right, hvi]
    ring
  linarith only [hmax, hmin, (rootProbe_bounds hw hy).2, (rootProbe_bounds hv' hx).1,
    h _ hw, h _ hv']

private theorem rootProbe_sq_sub_le {x y : V} (hx : x ∈ secondOrderCone E)
    (hy : y ∈ secondOrderCone E) {d : ℝ} (hd : 0 ≤ d) {w : E} (hw : ‖w‖ ≤ 1)
    (h : ‖rootProbe w x‖ - ‖rootProbe w y‖ ≤ d) :
    ‖rootProbe w x‖ ^ 2 - ‖rootProbe w y‖ ^ 2 ≤ 2 * (x.fst + y.fst) * d := by
  rw [sq_sub_sq]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans
    (mul_le_mul_of_nonneg_right ?_ hd)
  linarith only [(rootProbe_bounds hw hx).2, (rootProbe_bounds hw hy).2,
    (mem_secondOrderCone _).mp hx, (mem_secondOrderCone _).mp hy]

private theorem rootProbe_snd_le {x y : V} (hx : x ∈ secondOrderCone E)
    (hy : y ∈ secondOrderCone E) {d : ℝ} (hd : 0 ≤ d) (hf : |x.fst - y.fst| ≤ d)
    (h : ∀ w : E, ‖w‖ ≤ 1 → |‖rootProbe w x‖ - ‖rootProbe w y‖| ≤ d) :
    ‖x.snd - y.snd‖ ≤ 3 * d := by
  have hsum := (norm_add_le x.snd y.snd).trans
    (add_le_add ((mem_secondOrderCone _).mp hx) ((mem_secondOrderCone _).mp hy))
  by_cases hpos : 0 < x.fst + y.fst
  · let w := normalize (x.snd - y.snd)
    obtain ⟨hw, hi⟩ := normalize_direction (x.snd - y.snd)
    have hw' : ‖-w‖ ≤ 1 := (norm_neg _).trans_le hw
    -- Subtract the squared probe values in opposite directions. The squared
    -- norms cancel, leaving the change in the vector coordinate of the square.
    have h₁ := rootProbe_sq_sub_le hx hy hd hw (abs_le.mp (h _ hw)).2
    have h₂ := rootProbe_sq_sub_le hy hx hd hw' (by
      rw [← neg_sub]
      exact (abs_le'.mp (h _ hw')).2)
    rw [rootProbe_sq_eq hw, rootProbe_sq_eq hw] at h₁
    rw [rootProbe_sq_eq hw', rootProbe_sq_eq hw', inner_neg_right, inner_neg_right] at h₂
    -- Separate the change in the scalar factor from the change in the vector.
    have h₃ : -(d * (x.fst + y.fst)) ≤ (x.fst - y.fst) * ⟪x.snd + y.snd, w⟫ := by
      apply (abs_le.mp _).1
      rw [abs_mul]
      exact mul_le_mul hf ((inner_le_of_unitBall hw _).trans hsum) (abs_nonneg _) hd
    rw [inner_add_left] at h₃
    rw [inner_sub_left] at hi
    apply le_of_mul_le_mul_left _ hpos
    rw [← hi]
    dsimp [w] at h₂ h₃
    linarith only [h₁, h₂, h₃]
  · linarith only [norm_sub_le x.snd y.snd, (mem_secondOrderCone _).mp hx,
      (mem_secondOrderCone _).mp hy, hd, not_lt.mp hpos]

/-- A uniform displacement estimate for the square root, including the singular
boundary and the origin. The constant uses the maximum norm on the input pair. -/
theorem lipschitzWith_socFBRoot :
    LipschitzWith 7 (fun p : V × V => socFBRoot p.1 p.2) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro p q
  have hx := socFBRoot_mem p.1 p.2
  have hy := socFBRoot_mem q.1 q.2
  have h := fun w : E => fun hw : ‖w‖ ≤ 1 => rootProbe_sub_le p q hw
  have hf : |(socFBRoot p.1 p.2).fst - (socFBRoot q.1 q.2).fst| ≤ 2 * ‖p - q‖ := by
    apply abs_le'.mpr
    rw [neg_sub]
    refine ⟨rootProbe_fst_le hx hy (fun w hw => (abs_le.mp (h w hw)).2), ?_⟩
    apply rootProbe_fst_le hy hx
    intro w hw
    rw [← neg_sub]
    exact (abs_le'.mp (h w hw)).2
  have hs := rootProbe_snd_le hx hy (by positivity) hf h
  simp only [NNReal.coe_ofNat]
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs]
  linarith only [(sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hf,
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hs, sq_nonneg ‖p - q‖]

/-- The square root displacement has at most first order in the perturbation. -/
theorem socFBRoot_sub_isBigO (x y : V) :
    (fun p : V × V => socFBRoot p.1 p.2 - socFBRoot x y) =O[𝓝 (x, y)]
      (fun p : V × V => p - (x, y)) := by
  refine IsBigO.of_bound 7 (Filter.Eventually.of_forall fun p => ?_)
  simpa only [NNReal.coe_ofNat] using
    lipschitzWith_iff_norm_sub_le.mp lipschitzWith_socFBRoot p (x, y)

theorem continuous_socFBRoot : Continuous (fun p : V × V => socFBRoot p.1 p.2) :=
  lipschitzWith_socFBRoot.continuous

end

end Optimlib
