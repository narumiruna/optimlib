/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples.Recession

/-- All directions preserve the whole space, including in dimension zero. -/
theorem univ_recession (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    recessionCone (univ : Set E) = univ :=
  eq_univ_of_forall fun _ _ _ _ _ => mem_univ _

/-- In dimension zero the full space is bounded and the only direction is zero. -/
theorem zero_dimension :
    recessionCone (univ : Set (Fin 0 → ℝ)) = {0} ∧
      Bornology.IsBounded (univ : Set (Fin 0 → ℝ)) := by
  have h : recessionCone (univ : Set (Fin 0 → ℝ)) = {0} := by
    rw [univ_recession]
    exact eq_singleton_iff_unique_mem.mpr ⟨mem_univ _, fun _ _ => Subsingleton.elim _ _⟩
  exact ⟨h, (isBounded_iff_recessionCone_eq_singleton univ_nonempty isClosed_univ
    convex_univ).mpr h⟩

/-- Testing the endpoint of a translated ray gives the unshifted ray. -/
theorem ray_recession (a : ℝ) : recessionCone (Ici a) = Ici 0 := by
  ext d
  rw [mem_recessionCone_iff_of_mem isClosed_Ici (convex_Ici a) self_mem_Ici]
  constructor
  · intro h
    simpa only [one_smul, mem_Ici, le_add_iff_nonneg_right] using h 1 zero_le_one
  · intro hd t ht
    exact le_add_of_nonneg_right (mul_nonneg ht hd)

/-- The nonzero direction `1` rules out boundedness. -/
theorem ray_unbounded (a : ℝ) : ¬ Bornology.IsBounded (Ici a) := by
  rw [isBounded_iff_recessionCone_eq_singleton nonempty_Ici isClosed_Ici (convex_Ici a),
    ray_recession]
  intro h
  have h1 : (1 : ℝ) ∈ Ici 0 := zero_le_one (α := ℝ)
  rw [h, mem_singleton_iff] at h1
  exact one_ne_zero h1

/-- The empty set is bounded but every direction passes its vacuous ray test. -/
theorem empty_counterexample :
    Bornology.IsBounded (∅ : Set ℝ) ∧ recessionCone (∅ : Set ℝ) ≠ {0} := by
  refine ⟨Bornology.isBounded_empty, fun h => ?_⟩
  have h1 : (1 : ℝ) ∈ recessionCone (∅ : Set ℝ) := fun _ hx => hx.elim
  rw [h, mem_singleton_iff] at h1
  exact one_ne_zero h1

/-- A convex half-plane with just one point of its boundary retained. -/
def puncturedBoundary : Set (ℝ × ℝ) := {p | 0 < p.1 ∨ p = 0}

/-- Without closedness a ray at an interior point need not extend from the boundary. -/
theorem single_ray_counterexample :
    Convex ℝ puncturedBoundary ∧ ¬ IsClosed puncturedBoundary ∧
    (∀ t : ℝ, 0 ≤ t → (1, 0) + t • (0, 1) ∈ puncturedBoundary) ∧
    (0, 1) ∉ recessionCone puncturedBoundary := by
  have hv : Convex ℝ puncturedBoundary := by
    rintro x (hx | rfl) y (hy | rfl) a b ha hb hab
    · exact Or.inl ((convex_Ioi (𝕜 := ℝ) (0 : ℝ)) hx hy ha hb hab)
    · by_cases h : a = 0
      · right; simp [h]
      · left; simpa using mul_pos (ha.lt_of_ne' h) hx
    · by_cases h : b = 0
      · right; simp [h]
      · left; simpa using mul_pos (hb.lt_of_ne' h) hy
    · right; simp
  have hr (t : ℝ) (_ : 0 ≤ t) : (1, 0) + t • (0, 1) ∈ puncturedBoundary := by
    left; simp
  have hn : (0, 1) ∉ recessionCone puncturedBoundary := by
    intro h
    have := h 0 (Or.inr rfl) 1 zero_le_one
    norm_num [puncturedBoundary] at this
  exact ⟨hv, fun hc => hn ((mem_recessionCone_iff_of_mem hc hv
    (show (1, 0) ∈ puncturedBoundary from Or.inl zero_lt_one)).mpr hr), hr, hn⟩

local notation "pr₁" => ContinuousLinearMap.fst ℝ ℝ ℝ

/-- A shifted half-plane with unrestricted vertical coordinates. -/
def halfPlane : Set (ℝ × ℝ) := Ici 2 ×ˢ univ

/-- Only the horizontal component is sign constrained. -/
theorem halfPlane_recession : recessionCone halfPlane = Ici 0 ×ˢ univ := by
  ext d
  constructor
  · intro hd
    have h : (2 : ℝ) ≤ 2 + 1 * d.1 := (hd (2, 0) ⟨self_mem_Ici, mem_univ _⟩ 1 zero_le_one).1
    exact ⟨by simpa only [one_mul, le_add_iff_nonneg_right, mem_Ici] using h, mem_univ _⟩
  · intro hd x hx t ht
    exact ⟨le_trans hx.1 (le_add_of_nonneg_right (mul_nonneg ht hd.1)), mem_univ _⟩

/-- The kernel contains a nonzero recession direction and every such direction reverses. -/
theorem reversible_kernel :
    (∃ d ∈ recessionCone halfPlane, pr₁ d = 0 ∧ d ≠ 0) ∧
    (∀ d ∈ recessionCone halfPlane, pr₁ d = 0 → -d ∈ recessionCone halfPlane) := by
  rw [halfPlane_recession]
  refine ⟨⟨(0, 1), ⟨self_mem_Ici, mem_univ _⟩, rfl, by simp⟩, ?_⟩
  intro d _ hd
  change d.1 = 0 at hd
  exact ⟨show 0 ≤ -d.1 by rw [hd, neg_zero], mem_univ _⟩

/-- Both image theorems apply even though the vertical fibers are unbounded. -/
theorem halfPlane_image : IsClosed (pr₁ '' halfPlane) ∧
    recessionCone (pr₁ '' halfPlane) = pr₁ '' recessionCone halfPlane ∧
    recessionCone (pr₁ '' halfPlane) = Ici 0 := by
  have hn : halfPlane.Nonempty := nonempty_Ici.prod univ_nonempty
  have hc : IsClosed halfPlane := isClosed_Ici.prod isClosed_univ
  have hv : Convex ℝ halfPlane := (convex_Ici _).prod convex_univ
  have h := recessionCone_linear_image pr₁ hn hc hv reversible_kernel.2
  refine ⟨isClosed_linear_image_of_recessionCone pr₁ hn hc hv reversible_kernel.2, h, ?_⟩
  rw [h, halfPlane_recession]
  exact fst_image_prod _ univ_nonempty

/-- The epigraph of the exponential with its coordinates interchanged. -/
def expRegion : Set (ℝ × ℝ) := {p | Real.exp p.2 ≤ p.1}

/-- The region meets the geometric hypotheses of the image theorem. -/
theorem expRegion_data : expRegion.Nonempty ∧ IsClosed expRegion ∧ Convex ℝ expRegion := by
  refine ⟨⟨(1, 0), Real.exp_zero.le⟩, isClosed_le continuous_snd.rexp continuous_fst, ?_⟩
  simpa [expRegion] using
    convexOn_exp.convex_epigraph.linear_preimage (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap

/-- Exactly the downward vertical ray lies in the kernel and the recession cone. -/
theorem expRegion_kernel (d : ℝ × ℝ) (hd : pr₁ d = 0) :
    d ∈ recessionCone expRegion ↔ d.2 ≤ 0 := by
  change d.1 = 0 at hd
  constructor
  · intro h
    have h1 : Real.exp (0 + 1 * d.2) ≤ 1 + 1 * d.1 :=
      h (1, 0) Real.exp_zero.le 1 zero_le_one
    simpa [hd, Real.exp_le_one_iff] using h1
  · intro h p hp t ht
    change Real.exp (p.2 + t * d.2) ≤ p.1 + t * d.1
    rw [hd, mul_zero, add_zero]
    have hle := add_le_of_nonpos_right (a := p.2) (mul_nonpos_of_nonneg_of_nonpos ht h)
    exact (Real.exp_le_exp.mpr hle).trans hp

/-- The reverse of the direction `(0, -1)` violates the recession test. -/
theorem expRegion_not_reversible :
    ¬ (∀ d ∈ recessionCone expRegion, pr₁ d = 0 → -d ∈ recessionCone expRegion) := by
  intro h
  have hd := (expRegion_kernel (0, -1) rfl).mpr (by norm_num)
  have hrev := (expRegion_kernel (-(0, -1)) (by change -(0 : ℝ) = 0; simp)).mp
    (h _ hd rfl)
  norm_num at hrev

/-- The projection misses the endpoint `0`, despite closedness and convexity upstairs. -/
theorem expRegion_projection : pr₁ '' expRegion = Ioi 0 ∧ ¬ IsClosed (pr₁ '' expRegion) := by
  have himg : pr₁ '' expRegion = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (Real.exp_pos p.2).trans_le hp
    · intro hx
      exact ⟨(x, Real.log x), (Real.exp_log hx).le, rfl⟩
  refine ⟨himg, ?_⟩
  rw [himg]
  intro hc
  have hzero : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact self_mem_Ici
  rw [hc.closure_eq] at hzero
  exact lt_irrefl (0 : ℝ) hzero

/-- Closedness of the image alone does not ensure that recession directions lift. -/
theorem parabola_strict_inclusion :
    let C : Set (ℝ × ℝ) := {p | p.1 ^ 2 ≤ p.2}
    C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ IsClosed (pr₁ '' C) ∧
      pr₁ '' recessionCone C ⊂ recessionCone (pr₁ '' C) := by
  intro C
  have h0 : (0 : ℝ × ℝ) ∈ C := by simp [C]
  have hc : IsClosed C := isClosed_le (continuous_fst.pow 2) continuous_snd
  have hv : Convex ℝ C := by
    have hsq : ConvexOn ℝ univ (fun x : ℝ => x ^ 2) := even_two.convexOn_pow
    simpa [C] using hsq.convex_epigraph
  have himg : pr₁ '' C = univ := eq_univ_of_forall fun x => ⟨(x, x ^ 2), le_refl (x ^ 2), rfl⟩
  refine ⟨⟨_, h0⟩, hc, hv, by rw [himg]; exact isClosed_univ, ?_⟩
  apply (ssubset_iff_of_subset (image_recessionCone_subset pr₁ C)).mpr
  refine ⟨1, by rw [himg, univ_recession]; exact mem_univ _, ?_⟩
  rintro ⟨d, hd, h1⟩
  change d.1 = 1 at h1
  let t := |d.2| + 1
  have ht : 0 < t := by unfold t; positivity
  have h : (0 + t * d.1) ^ 2 ≤ 0 + t * d.2 := hd 0 h0 t ht.le
  rw [h1, mul_one, zero_add, zero_add, pow_two] at h
  exact (mul_lt_mul_of_pos_left ((le_abs_self d.2).trans_lt (lt_add_one _)) ht).not_ge h

end Optimlib.Examples.Recession

#print axioms Optimlib.recessionCone
#print axioms Optimlib.mem_recessionCone
#print axioms Optimlib.zero_mem_recessionCone
#print axioms Optimlib.add_mem_recessionCone
#print axioms Optimlib.smul_mem_recessionCone
#print axioms Optimlib.convex_recessionCone
#print axioms Optimlib.isClosed_recessionCone
#print axioms Optimlib.mem_recessionCone_of_tendsto_smul
#print axioms Optimlib.mem_recessionCone_iff_of_mem
#print axioms Optimlib.recessionCone_mono
#print axioms Optimlib.recessionCone_eq_singleton_of_isBounded
#print axioms Optimlib.exists_unit_mem_recessionCone_of_unbounded
#print axioms Optimlib.isBounded_iff_recessionCone_eq_singleton
#print axioms Optimlib.image_recessionCone_subset
#print axioms Optimlib.isClosed_linear_image_of_recessionCone
#print axioms Optimlib.recessionCone_linear_image
#print axioms Optimlib.Examples.Recession.univ_recession
#print axioms Optimlib.Examples.Recession.zero_dimension
#print axioms Optimlib.Examples.Recession.ray_recession
#print axioms Optimlib.Examples.Recession.ray_unbounded
#print axioms Optimlib.Examples.Recession.empty_counterexample
#print axioms Optimlib.Examples.Recession.puncturedBoundary
#print axioms Optimlib.Examples.Recession.single_ray_counterexample
#print axioms Optimlib.Examples.Recession.halfPlane
#print axioms Optimlib.Examples.Recession.halfPlane_recession
#print axioms Optimlib.Examples.Recession.reversible_kernel
#print axioms Optimlib.Examples.Recession.halfPlane_image
#print axioms Optimlib.Examples.Recession.expRegion
#print axioms Optimlib.Examples.Recession.expRegion_data
#print axioms Optimlib.Examples.Recession.expRegion_kernel
#print axioms Optimlib.Examples.Recession.expRegion_not_reversible
#print axioms Optimlib.Examples.Recession.expRegion_projection
#print axioms Optimlib.Examples.Recession.parabola_strict_inclusion
