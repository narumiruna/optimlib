/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Recession directions of convex sets

For a closed convex set, one ray determines a recession direction. In finite
dimensions, an unbounded sequence yields a unit direction by normalization.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C D : Set E} {x d e : E}

/-- Directions along which every nonnegative step preserves membership in `C`. -/
def recessionCone (C : Set E) : Set E :=
  {d | ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → x + t • d ∈ C}

/-- Membership tests the ray from each point of the set. -/
theorem mem_recessionCone :
    d ∈ recessionCone C ↔ ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → x + t • d ∈ C := Iff.rfl

/-- The zero direction preserves every set. -/
theorem zero_mem_recessionCone (C : Set E) : (0 : E) ∈ recessionCone C := by
  intro x hx t _
  simpa using hx

/-- Two recession steps can be taken in succession. -/
theorem add_mem_recessionCone (hd : d ∈ recessionCone C) (he : e ∈ recessionCone C) :
    d + e ∈ recessionCone C := by
  intro x hx t ht
  rw [smul_add, ← add_assoc]
  exact he _ (hd x hx t ht) t ht

/-- Nonnegative multiples of recession directions are recession directions. -/
theorem smul_mem_recessionCone {a : ℝ} (ha : 0 ≤ a) (hd : d ∈ recessionCone C) :
    a • d ∈ recessionCone C := by
  intro x hx t ht
  rw [smul_smul]
  exact hd x hx _ (mul_nonneg ht ha)

/-- The recession cone is convex, even when the original set is not. -/
theorem convex_recessionCone (C : Set E) : Convex ℝ (recessionCone C) := by
  intro d hd e he a b ha hb _
  exact add_mem_recessionCone (smul_mem_recessionCone ha hd) (smul_mem_recessionCone hb he)

/-- Closedness of the set passes to its recession cone. -/
theorem isClosed_recessionCone (hc : IsClosed C) : IsClosed (recessionCone C) := by
  apply IsSeqClosed.isClosed
  intro u d hu hud x hx t ht
  exact hc.mem_of_tendsto ((hud.const_smul t).const_add x) (.of_forall fun n => hu n x hx t ht)

/-- Limits of feasible points scaled by nonnegative factors tending to zero
are recession directions of a closed convex set. -/
theorem mem_recessionCone_of_tendsto_smul (hc : IsClosed C) (hv : Convex ℝ C)
    {u : ℕ → E} {a : ℕ → ℝ} (hu : ∀ n, u n ∈ C) (ha : ∀ n, 0 ≤ a n)
    (ha₀ : Tendsto a atTop (𝓝 0)) (hd : Tendsto (fun n => a n • u n) atTop (𝓝 d)) :
    d ∈ recessionCone C := by
  intro x hx t ht
  have hta := ha₀.const_mul t
  rw [mul_zero] at hta
  have hlim := ((hta.const_sub 1).smul_const x).add (hd.const_smul t)
  rw [sub_zero, one_smul] at hlim
  apply hc.mem_of_tendsto hlim
  filter_upwards [hta.eventually_le_const zero_lt_one] with n hn
  rw [smul_smul]
  exact hv hx (hu n) (sub_nonneg.mpr hn) (mul_nonneg ht (ha n)) (sub_add_cancel _ _)

/-- For a closed convex set it suffices to test the ray from a single point. -/
theorem mem_recessionCone_iff_of_mem (hc : IsClosed C) (hv : Convex ℝ C) (hx : x ∈ C) :
    d ∈ recessionCone C ↔ ∀ t : ℝ, 0 ≤ t → x + t • d ∈ C := by
  refine ⟨fun hd => hd x hx, fun hr => ?_⟩
  have ha : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine mem_recessionCone_of_tendsto_smul hc hv (u := fun n => x + ((n : ℝ) + 1) • d)
    (fun n => hr _ (by positivity)) (fun n => by positivity) ha ?_
  have hlim := (ha.smul_const x).add_const d
  rw [zero_smul, zero_add] at hlim
  refine hlim.congr' (.of_forall fun n => ?_)
  simp only [smul_add, inv_smul_smul₀ (by positivity : (n : ℝ) + 1 ≠ 0)]

/-- A ray in a nonempty subset also supplies a direction for the closed convex superset. -/
theorem recessionCone_mono (hne : D.Nonempty) (hsub : D ⊆ C) (hc : IsClosed C)
    (hv : Convex ℝ C) : recessionCone D ⊆ recessionCone C := by
  obtain ⟨x, hx⟩ := hne
  intro d hd
  exact (mem_recessionCone_iff_of_mem hc hv (hsub hx)).mpr fun t ht => hsub (hd x hx t ht)

/-- A nonempty bounded set contains no ray with nonzero direction. -/
theorem recessionCone_eq_singleton_of_isBounded (hne : C.Nonempty) (hb : Bornology.IsBounded C) :
    recessionCone C = {0} := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.mp hb
  refine eq_singleton_iff_unique_mem.mpr ⟨zero_mem_recessionCone C, ?_⟩
  intro d hd
  by_contra hne'
  obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖d‖)
  have h := hR (hd x hx n (Nat.cast_nonneg n)) hx
  rw [add_comm, dist_add_self_left, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)] at h
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hne')).mp hn).not_ge h

/-- An unbounded closed convex set in finite dimensions has a unit recession direction. -/
theorem exists_unit_mem_recessionCone_of_unbounded [FiniteDimensional ℝ E]
    (hc : IsClosed C) (hv : Convex ℝ C) (hb : ¬ Bornology.IsBounded C) :
    ∃ d ∈ recessionCone C, ‖d‖ = 1 := by
  rw [isBounded_iff_forall_norm_le] at hb
  push Not at hb
  choose u hu hnorm using fun n : ℕ => hb n
  have htop : Tendsto (fun n => ‖u n‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (hnorm n).le) tendsto_natCast_atTop_atTop
  have hs (n : ℕ) : ‖u n‖⁻¹ • u n ∈ Metric.sphere (0 : E) 1 := by
    have hp : 0 < ‖u n‖ := (Nat.cast_nonneg n).trans_lt (hnorm n)
    exact mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hp))
  obtain ⟨d, hd, φ, hφ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hs
  refine ⟨d, ?_, mem_sphere_zero_iff_norm.mp hd⟩
  exact mem_recessionCone_of_tendsto_smul hc hv (u := u ∘ φ) (a := fun n => ‖u (φ n)‖⁻¹)
    (fun n => hu (φ n)) (fun _ => by positivity)
    (htop.inv_tendsto_atTop.comp hφ.tendsto_atTop) hlim

/-- Boundedness of a nonempty closed convex set in finite dimensions is equivalent
to triviality of its recession cone. -/
theorem isBounded_iff_recessionCone_eq_singleton [FiniteDimensional ℝ E]
    (hne : C.Nonempty) (hc : IsClosed C) (hv : Convex ℝ C) :
    Bornology.IsBounded C ↔ recessionCone C = {0} := by
  refine ⟨recessionCone_eq_singleton_of_isBounded hne, fun h => ?_⟩
  by_contra hb
  obtain ⟨d, hd, hnorm⟩ := exists_unit_mem_recessionCone_of_unbounded hc hv hb
  rw [h, mem_singleton_iff] at hd
  exact zero_ne_one (by simpa only [hd, norm_zero] using hnorm : (0 : ℝ) = 1)

end Optimlib
