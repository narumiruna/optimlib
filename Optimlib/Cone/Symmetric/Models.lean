/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.Symmetric.JordanOrthant
public import Optimlib.Cone.Symmetric.JordanPSD
public import Optimlib.Cone.Symmetric.JordanSOC

/-!
# Complementary spectral parts in the concrete Jordan models

Apply the same test to coordinate, Lorentz and matrix positive parts.
Both parts belong to the square cone; the negative part is subtracted.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib.IsJordanProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {prod : E → E → E} {e : E} (h : IsJordanProduct prod e)

/-- Identify both spectral parts without choosing a common eigenbasis.
The product condition alone does not imply feasibility. -/
theorem spectralParts_iff {z x y : E} :
    h.spectralMap (fun t => max t 0) z = x ∧ h.spectralMap (fun t => max t 0) (-z) = y ↔
      z = x - y ∧ x ∈ h.squareCone ∧ y ∈ h.squareCone ∧ prod x y = 0 := by
  rw [← h.coneProjection_squareCone, ← h.coneProjection_squareCone]
  constructor
  · rintro ⟨rfl, rfl⟩
    have he := (moreau_decomposition h.squareCone z).1
    rw [h.innerDual_squareCone] at he
    exact ⟨he, (h.coneProjection_squareCone_sub_eq_iff _ _).mp (by rw [← he])⟩
  · rintro ⟨rfl, hx, hy, hp⟩
    rw [neg_sub]
    exact ⟨(h.coneProjection_squareCone_sub_eq_iff _ _).mpr ⟨hx, hy, hp⟩,
      (h.coneProjection_squareCone_sub_eq_iff _ _).mpr ⟨hy, hx, by rw [h.comm, hp]⟩⟩

end Optimlib.IsJordanProduct
