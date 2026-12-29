/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Variational.NormalCone
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# A local error bound for a smooth preimage

At a feasible point, assume that the derivative range and the Clarke tangent cone together
cover the target space. A moving-base tangent then gives a uniform decrease estimate for
the distance to the target set. Minimizing a penalized distance on a small closed ball
turns this estimate into a feasible correction.
-/

@[expose] public section

set_option autoImplicit false

open Filter Metric
open scoped Topology

namespace Optimlib

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {S : Set Y} {F : X → Y} {x : X}

/-- Strict differentiability controls secants whose two endpoints both move. -/
private theorem tendsto_preimage_secant {D : X →L[ℝ] Y} (hD : HasStrictFDerivAt F D x)
    {u : ℕ → X} {t : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 x)) (ht : Tendsto t atTop (𝓝 0))
    (hp : ∀ n, 0 < t n) (d : X) :
    Tendsto (fun n => (t n)⁻¹ • (F (u n) - F (u n - t n • d))) atTop (𝓝 (D d)) := by
  have hv : Tendsto (fun n => u n - t n • d) atTop (𝓝 x) := by
    simpa using hu.sub (ht.smul_const d)
  have h := hD.isLittleO.comp_tendsto (hu.prodMk_nhds hv)
  have hb : Asymptotics.IsBigO atTop (fun n => u n - (u n - t n • d)) t := by
    refine .of_bound ‖d‖ (.of_forall fun n => ?_)
    rw [sub_sub_cancel, norm_smul, mul_comm]
  have he := (h.trans_isBigO hb).tendsto_inv_smul_nhds_zero.add_const (D d)
  rw [zero_add] at he
  refine he.congr' (.of_forall fun n => ?_)
  simp only [Function.comp_apply, sub_sub_cancel, map_smul, smul_sub,
    inv_smul_smul₀ (hp n).ne', sub_add_cancel]

/-- Along a convergent sequence of unit residuals, correct the derivative part in the
source and the Clarke tangent part in the target. The remaining error is of smaller order
than the original residual. -/
private theorem preimage_descent_along {D : X →L[ℝ] Y} (hD : HasStrictFDerivAt F D x)
    {K : Set X} (hK : K ∈ 𝓝 x) {u : ℕ → X} {z : ℕ → Y} {t ε : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (hz : Tendsto z atTop (𝓝 (F x))) (hS : ∀ n, z n ∈ S)
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ n, 0 < t n) (hε : Tendsto ε atTop (𝓝 0))
    {d : X} {l : Y} (hl : l ∈ clarkeTangentConeAt S (F x))
    (hw : Tendsto (fun n => (t n)⁻¹ • (F (u n) - z n)) atTop (𝓝 (D d + l))) :
    ∀ᶠ n in atTop, ∃ v ∈ K, infDist (F v) S + ε n * dist v (u n) < t n := by
  obtain ⟨q, hq, hmem⟩ := hl.2 z hz hS t (tendsto_nhdsWithin_iff.mpr ⟨ht, .of_forall hp⟩)
  let v (n : ℕ) := u n - t n • d
  have hv : Tendsto v atTop (𝓝 x) := by simpa [v] using hu.sub (ht.smul_const d)
  have he : Tendsto (fun n => (t n)⁻¹ • (F (v n) - (z n + t n • q n))) atTop (𝓝 0) := by
    have h := (hw.sub (tendsto_preimage_secant hD hu ht hp d)).sub hq
    rw [add_sub_cancel_left, sub_self] at h
    refine h.congr' (.of_forall fun n => ?_)
    dsimp only [v]
    rw [← smul_sub, sub_sub_sub_cancel_left, sub_add_eq_sub_sub, smul_sub _ _ (t n • q n),
      inv_smul_smul₀ (hp n).ne']
  have hsmall := he.norm.add (hε.mul_const ‖d‖)
  rw [norm_zero, zero_mul, add_zero] at hsmall
  filter_upwards [hv.eventually hK, hmem, hsmall.eventually_lt_const one_pos] with n hn hzn hlt
  refine ⟨v n, hn, lt_of_le_of_lt (add_le_add_left (infDist_le_dist_of_mem hzn) _) ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hp n).le)] at hlt
  rw [dist_eq_norm, dist_comm, dist_eq_norm, show u n - v n = t n • d from sub_sub_cancel _ _,
    norm_smul, Real.norm_of_nonneg (hp n).le]
  rw [← lt_sub_iff_add_lt, inv_mul_lt_iff₀ (hp n)] at hlt
  linarith

variable [FiniteDimensional ℝ Y]

/-- Compactness of the unit sphere makes the decrease uniform over nearby infeasible points. -/
private theorem exists_preimage_descent (hS : IsClosed S) (hx : F x ∈ S)
    {D : X →L[ℝ] Y} (hD : HasStrictFDerivAt F D x)
    (hnd : ∀ w : Y, ∃ d : X, ∃ l ∈ clarkeTangentConeAt S (F x), w = D d + l)
    {K : Set X} (hK : K ∈ 𝓝 x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ u in 𝓝 x, F u ∉ S →
      ∃ v ∈ K, infDist (F v) S + ε * dist v u < infDist (F u) S := by
  by_contra h
  obtain ⟨ε, _, hp, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have bad (n : ℕ) : ∃ u, dist u x < ε n ∧ F u ∉ S ∧
      ¬ ∃ v ∈ K, infDist (F v) S + ε n * dist v u < infDist (F u) S := by
    by_contra hn
    refine h ⟨ε n, hp n, ?_⟩
    filter_upwards [ball_mem_nhds x (hp n)] with u hu
    exact fun hne => by_contra fun hb => hn ⟨u, hu, hne, hb⟩
  choose u hu hne hbad using bad
  have hux : Tendsto u atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
      (fun _ => dist_nonneg) (fun n => (hu n).le))
  have hFu := hD.continuousAt.tendsto.comp hux
  let t (n : ℕ) := infDist (F (u n)) S
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t, Function.comp_def, infDist_zero_of_mem hx] using
      ((continuous_infDist_pt S).tendsto (F x)).comp hFu
  have htp (n : ℕ) : 0 < t n := (hS.notMem_iff_infDist_pos ⟨_, hx⟩).mp (hne n)
  choose z hz he using fun n => hS.exists_infDist_eq_dist ⟨_, hx⟩ (F (u n))
  have hzx : Tendsto z atTop (𝓝 (F x)) := hFu.congr_dist (ht.congr he)
  let w (n : ℕ) := (t n)⁻¹ • (F (u n) - z n)
  have hw (n : ℕ) : w n ∈ sphere (0 : Y) 1 := by
    unfold w
    rw [mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (htp n).le), ← dist_eq_norm, ← he]
    exact inv_mul_cancel₀ (htp n).ne'
  obtain ⟨w₀, _, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Y) 1).tendsto_subseq hw
  obtain ⟨d, l, hl, rfl⟩ := hnd w₀
  have htop := hφ.tendsto_atTop
  have hstep := preimage_descent_along hD hK (hux.comp htop) (hzx.comp htop)
    (fun n => hz (φ n)) (ht.comp htop) (fun n => htp (φ n)) (hε.comp htop) hl (d := d) hlim
  obtain ⟨n, hn⟩ := hstep.exists
  exact hbad (φ n) hn

/-- A local error bound for `F u ∈ S` under the range condition with the Clarke tangent cone.
The constant is uniform over all nearby base points `a` and all comparison points `b ∈ S`. -/
theorem exists_preimage_error_bound [FiniteDimensional ℝ X] {S : Set Y} {F : X → Y} {x : X}
    (hS : IsClosed S) (hx : F x ∈ S) (hF : ContDiffAt ℝ 1 F x)
    (hnd : ∀ z : Y, ∃ d : X, ∃ l ∈ clarkeTangentConeAt S (F x), z = fderiv ℝ F x d + l) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 x, ∀ b ∈ S, ∃ u : X, F u ∈ S ∧ ‖u - a‖ ≤ C * ‖F a - b‖ := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (hF.eventually (by simp))
  have hc : ContinuousOn F (closedBall x r) := fun y hy =>
    (show ContDiffAt ℝ 1 F y from hball hy).continuousAt.continuousWithinAt
  have hD := hF.hasStrictFDerivAt (hF.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  obtain ⟨ε, hε, hstep⟩ := exists_preimage_descent hS hx hD hnd (closedBall_mem_nhds x hr)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hstep
  refine ⟨ε⁻¹, inv_pos.mpr hε, ?_⟩
  filter_upwards [closedBall_mem_nhds x hr, ball_mem_nhds x (half_pos hδ)] with a ha ha'
  have hcont : ContinuousOn (fun u => infDist (F u) S + ε * dist u a) (closedBall x r) :=
    ((continuous_infDist_pt S).comp_continuousOn hc).add (by fun_prop)
  obtain ⟨u, _, hmin⟩ := (isCompact_closedBall x r).exists_isMinOn ⟨a, ha⟩ hcont
  rw [isMinOn_iff] at hmin
  have hu : F u ∈ S := by
    -- Comparison with the feasible point `x` keeps the minimizer in the descent region.
    have hux := hmin x (mem_closedBall_self hr.le)
    simp only [infDist_zero_of_mem hx, zero_add] at hux
    have hua := le_of_mul_le_mul_left ((le_add_of_nonneg_left infDist_nonneg).trans hux) hε
    have hnear : dist u x < δ := by
      rw [dist_comm x a] at hua
      rw [mem_ball] at ha'
      linarith [dist_triangle u a x]
    by_contra hne
    obtain ⟨v, hv, hlt⟩ := hδ' hnear hne
    have hle := hmin v hv
    linarith [mul_le_mul_of_nonneg_left (dist_triangle v u a) hε.le]
  intro b hb
  refine ⟨u, hu, ?_⟩
  have hle := hmin a ha
  simp only [infDist_zero_of_mem hu, zero_add, dist_self, mul_zero, add_zero] at hle
  rw [← dist_eq_norm, ← dist_eq_norm, le_inv_mul_iff₀ hε]
  exact hle.trans (infDist_le_dist_of_mem hb)

end Optimlib
