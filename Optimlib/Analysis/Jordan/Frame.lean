/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.Primitive
public import Optimlib.Analysis.Jordan.Spectral

/-!
# Spectral decomposition in a Jordan frame
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.IsJordanProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {prod : E → E → E} {e : E} (h : IsJordanProduct prod e)

variable [FiniteDimensional ℝ E] {c : E}

/-- A primitive support has no directions except its own multiples. -/
theorem Primitive.peirce_one_eq {h : IsJordanProduct prod e} (hc : h.Primitive c) :
    h.peirce c 1 = Submodule.span ℝ {c} := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr (h.mem_peirce_one.mpr hc.idem))
  intro x hx
  obtain ⟨n, u, a, hu, he⟩ := (h.peirceJordan hc.idem).exists_spectralIdempotents ⟨x, hx⟩
  have hsum := congrArg (h.peirce c 1).subtype he
  rw [map_sum] at hsum
  change x = _ at hsum
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hn : (u i : E) ≠ 0 := fun h0 => hu.ne_zero i (Subtype.ext h0)
  have hi : prod (u i) (u i) = u i :=
    congrArg (h.peirce c 1).subtype (hu.idem i)
  refine Submodule.mem_span_singleton.mpr ⟨a i, ?_⟩
  change a i • c = a i • (u i : E)
  rw [hc.eq_of_peirce_one hi hn (u i).property]

theorem primitive_iff_peirce_one_eq (hn : c ≠ 0) (hi : prod c c = c) :
    h.Primitive c ↔ h.peirce c 1 = Submodule.span ℝ {c} :=
  ⟨fun hc => hc.peirce_one_eq, fun hp => h.primitive_of_peirce_one_le hn hi hp.le⟩

/-- The empty frame suffices when the underlying space is zero. -/
theorem exists_jordanFrame (x : E) :
    ∃ (n : ℕ) (u : Fin n → E) (a : Fin n → ℝ), h.JordanFrame u ∧ x = ∑ i, a i • u i := by
  obtain ⟨_, _, a, hu, hx⟩ := h.exists_spectralIdempotents x
  obtain ⟨n, u, b, hf, he⟩ := hu.refine a
  exact ⟨n, u, b, hf, hx.trans he⟩

end Optimlib.IsJordanProduct
