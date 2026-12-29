/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Optimality.CriticalCone
import Optimlib.Analysis.TangentSet
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Quadratic growth under second-order sufficient conditions

At a KKT point, positivity of the Lagrangian Hessian on nonzero critical directions
implies quadratic growth. No constraint qualification is required once a suitable
multiplier is given. Compactness of the unit sphere lets us pass from a sequence of
violations to a single nonzero critical direction.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib

variable {X : Type*} [NormedAddCommGroup X] {f : X → ℝ} {S : Set X} {x : X}

/-- The objective grows at least quadratically on the feasible set near `x`. -/
def HasQuadraticGrowthOn (f : X → ℝ) (S : Set X) (x : X) : Prop :=
  x ∈ S ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝[S] x, f x + c * ‖y - x‖ ^ 2 ≤ f y

/-- A feasible point with strictly smaller value than all other nearby feasible points. -/
def IsStrictLocalMinOn (f : X → ℝ) (S : Set X) (x : X) : Prop :=
  x ∈ S ∧ ∀ᶠ y in 𝓝[S] x, y ≠ x → f x < f y

theorem HasQuadraticGrowthOn.isStrictLocalMinOn (hg : HasQuadraticGrowthOn f S x) :
    IsStrictLocalMinOn f S x := by
  obtain ⟨hx, c, hc, h⟩ := hg
  refine ⟨hx, h.mono fun y hy hne => lt_of_lt_of_le ?_ hy⟩
  exact lt_add_of_pos_right _ (mul_pos hc (sq_pos_of_pos (norm_sub_pos_iff.mpr hne)))

theorem IsStrictLocalMinOn.isLocalMinOn (hm : IsStrictLocalMinOn f S x) : IsLocalMinOn f S x := by
  refine hm.2.mono fun y hy => ?_
  rcases eq_or_ne y x with rfl | hne
  · exact le_rfl
  · exact (hy hne).le

section Taylor

variable [NormedSpace ℝ X] {t : ℕ → ℝ} {u : ℕ → X} {d : X}

private theorem tendsto_secant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : X → F} (hp : DifferentiableAt ℝ p x) (ht : Tendsto t atTop (𝓝[>] 0))
    (hu : Tendsto u atTop (𝓝 d)) :
    Tendsto (fun n => (t n)⁻¹ • (p (x + t n • u n) - p x)) atTop (𝓝 (fderiv ℝ p x d)) := by
  obtain ⟨ht₀, hpos⟩ := tendsto_nhdsWithin_iff.mp ht
  refine hp.hasFDerivAt.hasFDerivWithinAt.lim (s := Set.univ) (by simpa using ht₀.smul hu)
    (.of_forall fun _ => Set.mem_univ _) (hu.congr' ?_)
  filter_upwards [hpos] with n hn
  exact (inv_smul_smul₀ (show 0 < t n from hn).ne' _).symm

/-- Second-order Taylor limit at a stationary point, allowing the directions to vary.
Cauchy's mean value theorem compares the increment with the squared step. The resulting
secant of the derivative converges by differentiability of the derivative in space. -/
theorem tendsto_second_quotient (hf : ContDiffAt ℝ 2 f x) (h₀ : fderiv ℝ f x = 0)
    (ht : Tendsto t atTop (𝓝[>] 0)) (hu : Tendsto u atTop (𝓝 d)) :
    Tendsto (fun n => 2 * (f (x + t n • u n) - f x) / t n ^ 2) atTop
      (𝓝 (directionalSecond f x d)) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by simp))
  have aux (n : ℕ) (hn : 0 < t n ∧ t n * ‖u n‖ < r) :
      ∃ s ∈ Set.Ioo 0 (t n), s⁻¹ * fderiv ℝ f (x + s • u n) (u n) =
        2 * (f (x + t n • u n) - f x) / t n ^ 2 := by
    have hd (z : ℝ) (hz : z ∈ Set.Icc 0 (t n)) :
        HasDerivAt (fun a : ℝ => f (x + a • u n)) (fderiv ℝ f (x + z • u n) (u n)) z := by
      have hdist : dist (x + z • u n) x < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hz.1]
        exact (mul_le_mul_of_nonneg_right hz.2 (norm_nonneg _)).trans_lt hn.2
      have hl : HasDerivAt (fun a : ℝ => x + a • u n) (u n) z := by
        simpa using ((hasDerivAt_id' z).smul_const (u n)).const_add x
      exact ((hball hdist).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z hl
    obtain ⟨s, hs, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ hn.1
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => hd z (Set.Ioo_subset_Icc_self hz)) (fun z => z ^ 2) (fun z => 2 * z)
      (by fun_prop) (fun z _ => by
        simpa [sq, two_mul] using (hasDerivAt_id' z).fun_mul (hasDerivAt_id' z))
    refine ⟨s, hs, ?_⟩
    simp at he
    have hs₀ := hs.1
    have ht₀ := hn.1
    field_simp
    linarith
  choose! s hs he using aux
  obtain ⟨ht₀, hpos⟩ := tendsto_nhdsWithin_iff.mp ht
  have hn : ∀ᶠ n in atTop, 0 < t n ∧ t n * ‖u n‖ < r :=
    hpos.and ((ht₀.mul hu.norm).eventually_lt_const (by simpa using hr))
  have hs₀ : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hn.mono fun n h => (hs n h).1⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht₀
      (hn.mono fun n h => (hs n h).1.le) (hn.mono fun n h => (hs n h).2.le)
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlim := tendsto_secant hdf hs₀ hu
  rw [h₀] at hlim
  have hc : Continuous fun p : (X →L[ℝ] ℝ) × X => p.1 p.2 := isBoundedBilinearMap_apply.continuous
  refine ((hc.tendsto _).comp (hlim.prodMk_nhds hu)).congr' ?_
  filter_upwards [hn] with n h
  simp only [Function.comp_apply, sub_zero]
  exact he n h

end Taylor

open NormedSpace in
/-- Normalize violating displacements and take a convergent subsequence on the sphere. -/
private theorem exists_bad_secants [NormedSpace ℝ X] [FiniteDimensional ℝ X] (hx : x ∈ S)
    (h : ¬ HasQuadraticGrowthOn f S x) :
    ∃ (d : X) (u : ℕ → X) (t c : ℕ → ℝ), d ≠ 0 ∧ Tendsto u atTop (𝓝 d) ∧
      Tendsto t atTop (𝓝[>] 0) ∧ Tendsto c atTop (𝓝 0) ∧
      ∀ n, x + t n • u n ∈ S ∧ f (x + t n • u n) < f x + c n * t n ^ 2 := by
  obtain ⟨ε, _, hp, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have bad (n : ℕ) : ∃ y ∈ S, ‖y - x‖ < ε n ∧ f y < f x + ε n * ‖y - x‖ ^ 2 := by
    by_contra hn
    refine h ⟨hx, ε n, hp n, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds x (hp n))] with y hy hdist
    rw [Metric.mem_ball, dist_eq_norm] at hdist
    exact le_of_not_gt fun hlt => hn ⟨y, hy, hdist, hlt⟩
  choose y hy hdist hbad using bad
  have hne (n : ℕ) : y n - x ≠ 0 := by
    intro he
    simpa [sub_eq_zero.mp he] using hbad n
  let u (n : ℕ) := normalize (y n - x)
  have hu (n : ℕ) : u n ∈ Metric.sphere (0 : X) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_normalize (hne n)
  obtain ⟨d, hd, φ, hφ, hlim⟩ := (isCompact_sphere (0 : X) 1).tendsto_subseq hu
  refine ⟨d, u ∘ φ, fun n => ‖y (φ n) - x‖, ε ∘ φ, ?_, hlim, ?_,
    hε.comp hφ.tendsto_atTop, fun n => ?_⟩
  · rintro rfl
    simp at hd
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n => norm_pos_iff.mpr (hne _)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hε.comp hφ.tendsto_atTop)
      (fun _ => norm_nonneg _) (fun _ => (hdist _).le)
  · simp only [Function.comp_apply, u, norm_smul_normalize, add_sub_cancel]
    exact ⟨hy _, hbad _⟩

namespace NLP

variable {ι κ : Type*} [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [Fintype ι] [Fintype κ]
  {g : ι → X → ℝ} {h : κ → X → ℝ} {μ : ι → ℝ} {ν : κ → ℝ}

/-- Second-order sufficiency for a finite-dimensional `C²` problem. Positivity is needed
only on nonzero critical directions, for one pair of KKT multipliers. -/
theorem KKT.hasQuadraticGrowthOn (hk : KKT f g h x μ ν) (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (hpos : ∀ d ∈ criticalCone f g h x, d ≠ 0 → 0 < lagrangianHessian f g h x μ ν d) :
    HasQuadraticGrowthOn f (feasibleSet g h) x := by
  by_contra hbad
  obtain ⟨d, u, t, c, hd, hu, ht, hc, hy⟩ := exists_bad_secants hk.feasible hbad
  have hdf := hf.differentiableAt (by simp)
  have hdg := fun i => (hg i).differentiableAt (by simp)
  have hdh := fun j => (hh j).differentiableAt (by simp)
  obtain ⟨ht₀, htp⟩ := tendsto_nhdsWithin_iff.mp ht
  -- Feasibility and the first-order limit put the unit direction in the critical cone.
  have hcrit : d ∈ criticalCone f g h x := by
    refine ⟨posTangentConeAt_subset_linearizedCone hk.feasible hdg hdh
      (mem_posTangentConeAt_of_tendsto ht hu (.of_forall fun n => (hy n).1)), ?_⟩
    rw [inner_gradient_left]
    have hct := hc.mul ht₀
    rw [zero_mul] at hct
    refine le_of_tendsto_of_tendsto (tendsto_secant hdf ht hu) hct ?_
    filter_upwards [htp] with n hn
    rw [smul_eq_mul, inv_mul_le_iff₀ (show 0 < t n from hn)]
    linarith [(hy n).2]
  -- The Lagrangian has the same value at `x` and is no larger at the feasible secants.
  have hL := tendsto_second_quotient (contDiffAt_lagrangian hf hg hh μ ν)
    (hk.fderiv_lagrangian hdf hdg hdh) ht hu
  have hc₂ := hc.const_mul 2
  rw [mul_zero] at hc₂
  refine (hpos d hcrit hd).not_ge (le_of_tendsto_of_tendsto hL hc₂ ?_)
  filter_upwards [htp] with n hn
  rw [hk.lagrangian_eq, div_le_iff₀ (sq_pos_of_pos (show 0 < t n from hn))]
  linarith [(hk.lagrangian_le (hy n).1).trans_lt (hy n).2]

/-- The same second-order condition gives strict local minimality. -/
theorem KKT.isStrictLocalMinOn (hk : KKT f g h x μ ν) (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (hpos : ∀ d ∈ criticalCone f g h x, d ≠ 0 → 0 < lagrangianHessian f g h x μ ν d) :
    IsStrictLocalMinOn f (feasibleSet g h) x :=
  (hk.hasQuadraticGrowthOn hf hg hh hpos).isStrictLocalMinOn

end NLP

end Optimlib
