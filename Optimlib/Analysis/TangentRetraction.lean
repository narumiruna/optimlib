/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.TangentSet

/-!
# Tangent sets of a retract

A retraction maps every point into the set and fixes its members. A joint limit of
its scaled increments identifies the feasible coefficients, at either order.
-/

public section

open Filter Topology

namespace Optimlib

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {S : Set F} {R : F → F}

private theorem feasible_sequence_iff (hR : ∀ z, R z ∈ S) (hfix : ∀ z ∈ S, R z = z)
    {a : ℝ → F} {s : ℝ → ℝ} {p b : F} (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), s t ≠ 0)
    (hl : Tendsto (fun u : ℝ × F => (s u.1)⁻¹ • (R (a u.1 + s u.1 • u.2) - a u.1))
      (𝓝[>] 0 ×ˢ 𝓝 p) (𝓝 b)) ⦃h : ℕ → ℝ⦄ (hh : Tendsto h atTop (𝓝[>] 0)) :
    (∃ v : ℕ → F, Tendsto v atTop (𝓝 p) ∧ ∀ᶠ i in atTop, a (h i) + s (h i) • v i ∈ S) ↔
      b = p := by
  constructor
  · rintro ⟨v, hv, hvS⟩
    apply tendsto_nhds_unique (hl.comp (hh.prodMk hv))
    apply hv.congr'
    filter_upwards [hvS, hh.eventually hs] with i hi hi'
    simp only [Function.comp_apply, hfix _ hi, add_sub_cancel_left, inv_smul_smul₀ hi']
  · rintro rfl
    refine ⟨_, hl.comp (hh.prodMk tendsto_const_nhds), ?_⟩
    filter_upwards [hh.eventually hs] with i hi
    simp only [Function.comp_apply, smul_inv_smul₀ hi, add_sub_cancel]
    apply hR

/-- A direction is tangent exactly when the directional derivative of the retraction
fixes it. This criterion also gives the inner tangent cone. -/
theorem tangentConeAt_iff_of_retraction (hR : ∀ z, R z ∈ S) (hfix : ∀ z ∈ S, R z = z)
    {x d b : F} (hx : x ∈ S)
    (hl : Tendsto (fun u : ℝ × F => u.1⁻¹ • (R (x + u.1 • u.2) - x))
      (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 b)) :
    (d ∈ posTangentConeAt S x ↔ b = d) ∧ (d ∈ innerTangentConeAt S x ↔ b = d) := by
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≠ 0 :=
    eventually_mem_nhdsWithin.mono fun _ ht => (show (0 : ℝ) < _ from ht).ne'
  have h := feasible_sequence_iff hR hfix (a := fun _ => x) (s := id) hs hl
  obtain ⟨t, ht⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  rw [mem_posTangentConeAt_iff_exists_tendsto hx]
  exact ⟨⟨fun ⟨_, hu, hv⟩ => (h hu).mp hv, fun he => ⟨t, ht, (h ht).mpr he⟩⟩,
    ⟨fun hi => (h ht).mp (hi t ht), fun he _ hu => (h hu).mpr he⟩⟩

/-- The same fixed-point criterion for the parabolic quotient, centered at `x + t • d`. -/
theorem secondOrderTangentSet_iff_of_retraction (hR : ∀ z, R z ∈ S) (hfix : ∀ z ∈ S, R z = z)
    {x d p b : F}
    (hl : Tendsto (fun u : ℝ × F => (u.1 ^ 2 / 2)⁻¹ •
      (R (x + u.1 • d + (u.1 ^ 2 / 2) • u.2) - (x + u.1 • d)))
      (𝓝[>] 0 ×ˢ 𝓝 p) (𝓝 b)) :
    (p ∈ secondOrderTangentSet S x d ↔ b = p) ∧ (p ∈ innerSecondOrderTangentSet S x d ↔ b = p) := by
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ 2 / 2 ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
    positivity
  have h := feasible_sequence_iff hR hfix (a := fun t => x + t • d) (s := fun t => t^2 / 2) hs hl
  obtain ⟨t, ht⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  exact ⟨⟨fun ⟨_, hu, hv⟩ => (h hu).mp hv, fun he => ⟨t, ht, (h ht).mpr he⟩⟩,
    ⟨fun hi => (h ht).mp (hi t ht), fun he _ hu => (h hu).mpr he⟩⟩

end Optimlib
