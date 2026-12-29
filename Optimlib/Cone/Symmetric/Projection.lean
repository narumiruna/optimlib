/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.Symmetric.Squares
public import Optimlib.Cone.Moreau

/-!
# Projection and complementarity for Jordan squares

The positive and negative spectral parts give the Moreau decomposition.
For squares, orthogonality forces the Jordan product to vanish: a square
root of the second point has Peirce weight zero at the support of the first.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.IsJordanProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {prod : E → E → E} {e : E} (h : IsJordanProduct prod e) [FiniteDimensional ℝ E]
  {x y : E} {ι : Type*} [Fintype ι] {c : ι → E} {a : ι → ℝ}

/-- Projection replaces each spectral coefficient by its positive part. -/
theorem coneProjection_squareCone_eq_sum (hc : h.SpectralIdempotents c)
    (hx : x = ∑ i, a i • c i) :
    coneProjection h.squareCone x = ∑ i, max (a i) 0 • c i := by
  let p := fun i => (a i)⁺
  let n := fun i => (a i)⁻
  have hz : x = (∑ i, p i • c i) - ∑ i, n i • c i := by
    rw [hx, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← sub_smul, show p i - n i = a i from
      posPart_sub_negPart (a i)]
  have hp := (h.mem_squareCone_iff_nonneg (a := p) hc rfl).mpr fun i => posPart_nonneg (a i)
  have hn : (∑ i, n i • c i) ∈ ProperCone.innerDual (h.squareCone : Set E) := by
    rw [h.innerDual_squareCone]
    exact (h.mem_squareCone_iff_nonneg (a := n) hc rfl).mpr fun i => negPart_nonneg (a i)
  have ho : ⟪∑ i, p i • c i, ∑ i, n i • c i⟫ = 0 := by
    rw [← h.inner_unit, hc.prod_sum_sum, Finset.sum_eq_zero, inner_zero_left]
    intro i _
    rcases le_total (a i) 0 with hi | hi
    · rw [show p i = 0 from posPart_eq_zero.mpr hi, zero_mul, zero_smul]
    · rw [show n i = 0 from negPart_eq_zero.mpr hi, mul_zero, zero_smul]
  exact (moreau_decomposition_unique h.squareCone hz hp hn ho).1

/-- The square-cone projection is the spectral positive-part map. -/
theorem coneProjection_squareCone (x : E) :
    coneProjection h.squareCone x = h.spectralMap (fun t => max t 0) x := by
  obtain ⟨n, c, a, hc, hx⟩ := h.exists_spectralIdempotents x
  rw [h.coneProjection_squareCone_eq_sum hc hx, h.spectralMap_eq_sum _ hc hx]

/-- The sum of the idempotents with positive coefficient is itself idempotent. -/
theorem idempotent_spectralMap_pos (x : E) :
    prod (h.spectralMap (fun t => if 0 < t then 1 else 0) x)
      (h.spectralMap (fun t => if 0 < t then 1 else 0) x) =
        h.spectralMap (fun t => if 0 < t then 1 else 0) x := by
  obtain ⟨n, c, a, hc, hx⟩ := h.exists_spectralIdempotents x
  rw [h.spectralMap_eq_sum _ hc hx, hc.prod_sum_sum]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

/-- A square has Peirce weight one at its support idempotent. -/
theorem prod_spectralMap_pos_eq_self (hx : x ∈ h.squareCone) :
    prod (h.spectralMap (fun t => if 0 < t then 1 else 0) x) x = x := by
  obtain ⟨n, c, a, hc, he⟩ := h.exists_spectralIdempotents x
  have ha := (h.mem_squareCone_iff_nonneg hc he).mp hx
  rw [h.spectralMap_eq_sum _ hc he, he, hc.prod_sum_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (ha i).eq_or_lt with hi | hi
  · simp [← hi]
  · simp [hi]

/-- If a square is orthogonal to `x`, its root has Peirce weight zero at the support of `x`. -/
theorem mem_peirce_zero_spectralMap_pos (hx : x ∈ h.squareCone) {u : E}
    (hu : ⟪x, prod u u⟫ = 0) :
    u ∈ h.peirce (h.spectralMap (fun t => if 0 < t then 1 else 0) x) 0 := by
  apply h.mem_peirce_zero_of_inner_square_eq_zero (h.idempotent_spectralMap_pos x)
  obtain ⟨n, c, a, hc, he⟩ := h.exists_spectralIdempotents x
  have ha := (h.mem_squareCone_iff_nonneg hc he).mp hx
  have hn (i : Fin n) : 0 ≤ ⟪c i, prod u u⟫ :=
    h.mem_squareCone_iff_inner_nonneg.mp (h.mem_squareCone.mpr ⟨c i, hc.idem i⟩) u
  rw [he, sum_inner] at hu
  simp_rw [real_inner_smul_left] at hu
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (ha i) (hn i)).mp hu
  rw [h.spectralMap_eq_sum _ hc he, sum_inner]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [real_inner_smul_left]
  split
  · rename_i hpos
    rw [(mul_eq_zero.mp (hz i hi)).resolve_left hpos.ne', mul_zero]
  · rw [zero_mul]

/-- For two members of the cone, orthogonality is equivalent to a zero Jordan product. -/
theorem inner_eq_zero_iff_prod_eq_zero (hx : x ∈ h.squareCone) (hy : y ∈ h.squareCone) :
    ⟪x, y⟫ = 0 ↔ prod x y = 0 := by
  constructor
  · obtain ⟨u, rfl⟩ := h.mem_squareCone.mp hy
    intro hu
    have hi := h.idempotent_spectralMap_pos x
    have hz := h.mem_peirce_zero_spectralMap_pos hx hu
    have ho := h.mem_peirce_one.mpr (h.prod_spectralMap_pos_eq_self hx)
    rw [h.comm]
    exact h.prod_peirce_zero_one hi (h.prod_mem_peirce hi (Or.inl rfl) hz hz) ho
  · intro hp
    rw [← h.inner_unit, hp, inner_zero_left]

/-- The projection identity tests both feasibility and the complementarity equation. -/
theorem coneProjection_squareCone_sub_eq_iff (x y : E) :
    coneProjection h.squareCone (x - y) = x ↔ x ∈ h.squareCone ∧ y ∈ h.squareCone ∧ prod x y = 0 := by
  rw [coneProjection_sub_eq_iff, h.innerDual_squareCone]
  exact and_congr_right fun hx => and_congr_right fun hy => h.inner_eq_zero_iff_prod_eq_zero hx hy

end Optimlib.IsJordanProduct
