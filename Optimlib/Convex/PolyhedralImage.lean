/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.Polyhedron

/-!
# Linear images of polyhedra

Fourier–Motzkin elimination removes one scalar at a time. A projection eliminates
all the directions of a basis. Applying it to a restricted linear graph gives the
image theorem without any condition on recession directions in the kernel.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib.IsPolyhedralSet

/-- If there are no lower bounds, take the least upper bound in the finite list,
or zero if both lists are empty. Otherwise take the largest lower bound. -/
private theorem exists_between_bounds {ι κ : Type*} [Finite ι] [Finite κ]
    (lo : ι → ℝ) (hi : κ → ℝ) (h : ∀ i j, lo i ≤ hi j) :
    ∃ t : ℝ, (∀ i, lo i ≤ t) ∧ ∀ j, t ≤ hi j := by
  cases isEmpty_or_nonempty ι with
  | inl =>
    cases isEmpty_or_nonempty κ with
    | inl => exact ⟨0, isEmptyElim, isEmptyElim⟩
    | inr =>
      obtain ⟨j, hj⟩ := Finite.exists_min hi
      exact ⟨hi j, isEmptyElim, hj⟩
  | inr =>
    obtain ⟨i, hi⟩ := Finite.exists_max lo
    exact ⟨lo i, hi, h i⟩

/-- Zero coefficients impose constraints independent of the variable. Every negative
coefficient gives a lower bound to compare with all the upper bounds. -/
private theorem exists_scalar_iff {ι : Type*} [Finite ι] (a c : ι → ℝ) :
    (∃ t : ℝ, ∀ i, t * a i ≤ c i) ↔
      (∀ i : {i // a i = 0}, 0 ≤ c i) ∧
      ∀ (i : {i // a i < 0}) (j : {j // 0 < a j}), c i / a i ≤ c j / a j := by
  constructor
  · rintro ⟨t, ht⟩
    constructor
    · intro i
      simpa [i.property] using ht i
    · intro i j
      exact ((div_le_iff_of_neg i.property).mpr (ht i)).trans
        ((le_div_iff₀ j.property).mpr (ht j))
  · rintro ⟨hz, hb⟩
    obtain ⟨t, hl, hu⟩ := exists_between_bounds
      (fun i : {i // a i < 0} => c i / a i) (fun j : {j // 0 < a j} => c j / a j) hb
    refine ⟨t, fun i => ?_⟩
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · exact (div_le_iff_of_neg hi).mp (hl ⟨i, hi⟩)
    · rw [hi, mul_zero]
      exact hz ⟨i, hi⟩
    · exact (le_div_iff₀ hi).mp (hu ⟨i, hi⟩)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Eliminate one scalar translation along `v` from a polyhedral system. -/
theorem exists_add_smul {C : Set E} (hC : IsPolyhedralSet C) (v : E) :
    IsPolyhedralSet {x | ∃ t : ℝ, x + t • v ∈ C} := by
  obtain ⟨ι, _, a, b, rfl⟩ := hC
  let k : ι → ℝ := fun i => a i v
  let pairs := {i // k i < 0} × {j // 0 < k j}
  let row : ι → E →L[ℝ] ℝ := fun i => (k i)⁻¹ • a i
  let rhs : ι → ℝ := fun i => b i / k i
  have hz := of_forall (fun i : {i // k i = 0} => a i) (fun i => b i)
  have hp := of_forall (fun p : pairs => row p.2 - row p.1) (fun p => rhs p.2 - rhs p.1)
  convert hz.inter hp using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, map_add, map_smul, smul_eq_mul,
    ← le_sub_iff_add_le', exists_scalar_iff, sub_nonneg, pairs, Prod.forall]
  refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j => ?_)
  change (b i - a i x) / k i ≤ (b j - a j x) / k j ↔
    (k j)⁻¹ * a j x - (k i)⁻¹ * a i x ≤ b j / k j - b i / k i
  simp only [div_eq_inv_mul, mul_sub, sub_le_sub_iff]
  rw [add_comm]

/-- Project away a finite-dimensional first factor by eliminating its basis directions. -/
theorem snd [FiniteDimensional ℝ E] {C : Set (E × F)} (hC : IsPolyhedralSet C) :
    IsPolyhedralSet (Prod.snd '' C) := by
  let S (s : Set E) := {p : E × F | ∃ v ∈ Submodule.span ℝ s, (p.1 + v, p.2) ∈ C}
  have hp (s : Set E) (hs : s.Finite) : IsPolyhedralSet (S s) := by
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      have he : S ∅ = C := by ext p; simp [S]
      rwa [he]
    | @insert v s _ _ ih =>
      have he : S (insert v s) = {p | ∃ t : ℝ, p + t • (v, (0 : F)) ∈ S s} := by
        ext p
        simp [S, Submodule.mem_span_insert, add_assoc]
      rw [he]
      exact ih.exists_add_smul _
  let b := Module.finBasis ℝ E
  convert (hp _ (Set.finite_range b)).preimage (ContinuousLinearMap.inr ℝ E F) using 1
  ext y
  change y ∈ Prod.snd '' C ↔ ∃ v ∈ Submodule.span ℝ (Set.range b), (0 + v, y) ∈ C
  simp [b.span_eq, Set.mem_image, Prod.exists]

/-- Project away a finite-dimensional second factor. -/
theorem fst [FiniteDimensional ℝ F] {C : Set (E × F)} (hC : IsPolyhedralSet C) :
    IsPolyhedralSet (Prod.fst '' C) := by
  let swap := (ContinuousLinearMap.snd ℝ F E).prod (ContinuousLinearMap.fst ℝ F E)
  convert (hC.preimage swap).snd using 1
  change Prod.fst '' C = Prod.snd '' (Prod.swap ⁻¹' C)
  rw [← Set.image_swap_eq_preimage_swap, Set.image_image]
  rfl

/-- The graph of a continuous linear map into a finite-dimensional space is polyhedral. -/
theorem graph [FiniteDimensional ℝ F] (L : E →L[ℝ] F) :
    IsPolyhedralSet {p : E × F | L p.1 = p.2} := by
  convert eq (L.comp (ContinuousLinearMap.fst ℝ E F) - ContinuousLinearMap.snd ℝ E F) 0 using 1
  ext p
  exact sub_eq_zero.symm

/-- Linear images of polyhedral sets in finite dimensions are polyhedral. -/
theorem image [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {C : Set E}
    (hC : IsPolyhedralSet C) (L : E →L[ℝ] F) : IsPolyhedralSet (L '' C) := by
  convert ((hC.preimage (ContinuousLinearMap.fst ℝ E F)).inter (graph L)).snd using 1
  ext y
  change y ∈ L '' C ↔ y ∈ Prod.snd '' {p : E × F | p.1 ∈ C ∧ L p.1 = p.2}
  simp [Set.mem_image, Prod.exists]

end Optimlib.IsPolyhedralSet
