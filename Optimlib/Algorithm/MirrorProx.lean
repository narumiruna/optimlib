/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.Bregman
public import Optimlib.Algorithm.Extragradient
public import Optimlib.Algorithm.Subgradient

/-!
# Mirror-Prox and the weak variational inequality gap

Both proximal steps have the same center. The predictor, not the updated center,
contributes to the average. A pointwise bound holds without a bounded domain;
only the uniform gap estimate needs a common bound on the initial divergences.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset Topology
open scoped RealInnerProductSpace NNReal

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {C U : Set H} {h : H → ℝ} {g F : H → H} {P : H → H → H}
  {σ t Ω : ℝ} {L : ℝ≥0} {x u : H} {N : ℕ}

/-- The first proximal step predicts where to evaluate the field. -/
noncomputable def mirrorPredict (P : H → H → H) (F : H → H) (t : ℝ) (x : H) : H :=
  P x (t • F x)

/-- The correction evaluates `F` at the predictor but still starts at `x`. -/
noncomputable def mirrorProx (P : H → H → H) (F : H → H) (t : ℝ) (x : H) : H :=
  P x (t • F (mirrorPredict P F t x))

/-- Average of the first `N` predictions, starting with the prediction at `x`. -/
noncomputable def mirrorProxAverage (P : H → H → H) (F : H → H) (t : ℝ) (x : H) (N : ℕ) : H :=
  iterateAverage (fun k => mirrorPredict P F t ((mirrorProx P F t)^[k] x)) N

/-- Weak (Minty) gap. Use this real supremum when the test values are nonempty
and bounded above, as proved in `mirrorProx_gap_le`. -/
noncomputable def weakVIGap (C : Set H) (F : H → H) (z : H) : ℝ :=
  sSup ((fun u => ⟪F u, z - u⟫) '' C)

section Quadratic

variable [CompleteSpace H] (hne : C.Nonempty) (hcl : IsClosed C) (hc : Convex ℝ C)

/-- A quadratic predictor is the projected forward step. -/
theorem mirrorPredict_eq_viStep (hp : IsBregmanProx C C id P) (F : H → H) (t : ℝ)
    (hx : x ∈ C) : mirrorPredict P F t x = viStep hne hcl hc F t x :=
  ((isBregmanStep_iff_metricProjection hne hcl hc x _ _).mp (hp x hx (t • F x))).symm

/-- The quadratic correction is exactly the extragradient step. -/
theorem mirrorProx_eq_extragradient (hp : IsBregmanProx C C id P) (F : H → H) (t : ℝ)
    (hx : x ∈ C) : mirrorProx P F t x = extragradient hne hcl hc F t x := by
  rw [mirrorProx, mirrorPredict_eq_viStep hne hcl hc hp F t hx]
  exact ((isBregmanStep_iff_metricProjection hne hcl hc x _ _).mp (hp x hx _)).symm

end Quadratic

/-- The correction sequence never leaves the set of admissible centers. -/
theorem mirrorProx_mem (hp : IsBregmanProx C U g P) (F : H → H) (t : ℝ) (hx : x ∈ U) (k : ℕ) :
    (mirrorProx P F t)^[k] x ∈ U := by
  have hmap : Set.MapsTo (mirrorProx P F t) U U := fun z hz => (hp z hz _).1
  exact hmap.iterate k hx

/-- The two three-point bounds absorb the change in the field, including at `tL = σ`. -/
theorem mirrorProx_step_le (hb : IsBregmanOn C U h g σ) (hp : IsBregmanProx C U g P)
    (hl : LipschitzOnWith L F C) (ht : 0 < t) (hs : t * L ≤ σ) (hx : x ∈ U) (hu : u ∈ C) :
    t * ⟪F (mirrorPredict P F t x), mirrorPredict P F t x - u⟫ ≤
      bregman h g u x - bregman h g u (mirrorProx P F t x) := by
  let y := mirrorPredict P F t x
  let z := mirrorProx P F t x
  have hy : IsBregmanStep C U g x (t • F x) y := hp x hx _
  have hz : IsBregmanStep C U g x (t • F y) z := hp x hx _
  have hyC := hb.subset hy.1
  have hzC := hb.subset hz.1
  have hf : ‖F y - F x‖ ≤ L * ‖y - x‖ := by
    simpa only [dist_eq_norm] using hl.dist_le_mul y hyC x (hb.subset hx)
  have herr : t * ⟪F y - F x, y - z⟫ ≤ bregman h g y x + bregman h g z y := by
    calc
      _ ≤ t * (L * ‖y - x‖ * ‖y - z‖) := mul_le_mul_of_nonneg_left
        ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))) ht.le
      _ = t * L * (‖y - x‖ * ‖z - y‖) := by rw [norm_sub_rev y z]; ring
      _ ≤ σ * (‖y - x‖ * ‖z - y‖) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ ≤ _ := by
        linarith only [mul_nonneg hb.pos.le (sq_nonneg (‖y - x‖ - ‖z - y‖)),
          hb.support x hx y hyC, hb.support y hy.1 z hzC]
  have h₁ := hy.three_point h hzC
  have h₂ := hz.three_point h hu
  rw [real_inner_smul_left] at h₁ h₂
  rw [inner_sub_left] at herr
  rw [← sub_add_sub_cancel y z u, inner_add_right]
  linarith only [h₁, h₂, herr]

/-- Convexity is only needed to make the average feasible, not to preserve centers. -/
theorem mirrorProxAverage_mem (hc : Convex ℝ C) (hb : IsBregmanOn C U h g σ)
    (hp : IsBregmanProx C U g P) (F : H → H) (t : ℝ) (hx : x ∈ U) (hN : 0 < N) :
    mirrorProxAverage P F t x N ∈ C := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [mirrorProxAverage, iterateAverage, Finset.smul_sum]
  exact hc.sum_mem (fun _ _ => by positivity) (by simp [nsmul_eq_mul, hn.ne'])
    (fun k _ => hb.subset (hp _ (mirrorProx_mem hp F t hx k) _).1)

/-- The averaged weak inequality for a fixed feasible test point, without a diameter bound. -/
theorem mirrorProx_inner_le (hb : IsBregmanOn C U h g σ) (hp : IsBregmanProx C U g P)
    (hm : IsStronglyMonotoneOn C F 0) (hl : LipschitzOnWith L F C)
    (ht : 0 < t) (hs : t * L ≤ σ) (hx : x ∈ U) (hN : 0 < N) (hu : u ∈ C) :
    ⟪F u, mirrorProxAverage P F t x N - u⟫ ≤ bregman h g u x / (N * t) := by
  let X := fun k => (mirrorProx P F t)^[k] x
  let Y := fun k => mirrorPredict P F t (X k)
  have hX (k : ℕ) : X k ∈ U := mirrorProx_mem hp F t hx k
  have hstep (k : ℕ) (_ : k < N) : t * ⟪F u, Y k - u⟫ ≤
      bregman h g u (X k) - bregman h g u (X (k + 1)) := by
    have hmon := hm (Y k) (hb.subset (hp _ (hX k) _).1) u hu
    rw [zero_mul, inner_sub_left] at hmon
    refine (mul_le_mul_of_nonneg_left (sub_nonneg.mp hmon) ht.le).trans ?_
    rw [show X (k + 1) = mirrorProx P F t (X k) from Function.iterate_succ_apply' _ _ _]
    exact mirrorProx_step_le hb hp hl ht hs (hX k) hu
  have hsum := sum_range_le_of_telescope (v := fun k => bregman h g u (X k))
    (e := fun k => t * ⟪F u, Y k - u⟫) hstep
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [le_div_iff₀ (mul_pos hn ht)]
  calc
    _ = ∑ k ∈ range N, t * ⟪F u, Y k - u⟫ := by
      change ⟪F u, iterateAverage Y N - u⟫ * _ = _
      simp only [iterateAverage, inner_sub_right, real_inner_smul_right, inner_sum,
        ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      field_simp
    _ ≤ _ := hsum.trans (sub_le_self _ (hb.nonneg (hX N) hu))

/-- The average is feasible and its weak gap is at most `Ω / (N t)`. -/
theorem mirrorProx_gap_le (hc : Convex ℝ C) (hb : IsBregmanOn C U h g σ)
    (hp : IsBregmanProx C U g P) (hm : IsStronglyMonotoneOn C F 0) (hl : LipschitzOnWith L F C)
    (ht : 0 < t) (hs : t * L ≤ σ) (hx : x ∈ U)
    (hΩ : ∀ u ∈ C, bregman h g u x ≤ Ω) (hN : 0 < N) :
    mirrorProxAverage P F t x N ∈ C ∧ 0 ≤ weakVIGap C F (mirrorProxAverage P F t x N) ∧
      weakVIGap C F (mirrorProxAverage P F t x N) ≤ Ω / (N * t) := by
  let z := mirrorProxAverage P F t x N
  have hz : z ∈ C := mirrorProxAverage_mem hc hb hp F t hx hN
  have hzero : (0 : ℝ) ∈ (fun u => ⟪F u, z - u⟫) '' C := ⟨z, hz, by simp⟩
  have hbound : ∀ b ∈ (fun u => ⟪F u, z - u⟫) '' C, b ≤ Ω / (N * t) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (mirrorProx_inner_le hb hp hm hl ht hs hx hN hu).trans
      (div_le_div_of_nonneg_right (hΩ u hu) (by positivity))
  exact ⟨hz, le_csSup ⟨_, hbound⟩ hzero, csSup_le ⟨0, hzero⟩ hbound⟩

/-- It is the gap of the prediction average that tends to zero, not necessarily
that of the last corrected point. -/
theorem mirrorProx_gap_tendsto (hc : Convex ℝ C) (hb : IsBregmanOn C U h g σ)
    (hp : IsBregmanProx C U g P) (hm : IsStronglyMonotoneOn C F 0) (hl : LipschitzOnWith L F C)
    (ht : 0 < t) (hs : t * L ≤ σ) (hx : x ∈ U) (hΩ : ∀ u ∈ C, bregman h g u x ≤ Ω) :
    Tendsto (fun N => weakVIGap C F (mirrorProxAverage P F t x N)) atTop (𝓝 0) := by
  have hbnd (N : ℕ) (hN : 0 < N) := (mirrorProx_gap_le hc hb hp hm hl ht hs hx hΩ hN).2
  refine squeeze_zero' ((eventually_gt_atTop 0).mono fun N hN => (hbnd N hN).1)
    ((eventually_gt_atTop 0).mono fun N hN => ?_) (tendsto_const_div_atTop_nhds_zero_nat (Ω / t))
  rw [div_div, mul_comm t]
  exact (hbnd N hN).2

end Optimlib
