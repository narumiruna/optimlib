module

public import Optimlib.Analysis.IntervalCover
import Optimlib.Analysis.HeightPivot
import Optimlib.Analysis.IntegerLift
import Optimlib.Analysis.MinorResidues
import Optimlib.Analysis.TranslationBox
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Finset Matrix Module

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {E : Submodule ℝ (ι → ℝ)}
  {D : ℝ} {t H : ℕ} {s : Finset (ι → ℤ)}

local notation "p" => (Fintype.card ι : ℝ)

private theorem exists_row_shift (hE : IsRational E) (hc : RowCover E D)
    (b : Basis κ ℤ (integerLattice E)) (l : κ → ι) (q : κ → ℤ)
    (u : κ → ℝ) (hu : ∀ i, |u i| ≤ (t : ℝ))
    (hq : (of fun i j => (b i).val (l j)).map (Int.castRingHom ℝ) *ᵥ u = integerPoint q) :
    ∃ (z : ι → ℤ) (r : ι → ℝ), (∀ i, |(z i : ℝ)| ≤ D + p * t) ∧
      (∀ i, |r i| ≤ p * t) ∧ (∀ x ∈ E, integerPoint z ⬝ᵥ x = r ⬝ᵥ x) ∧
      ∀ i, integerPoint z ⬝ᵥ integerPoint (b i).val = (q i : ℝ) := by
  classical
  obtain ⟨y, hy⟩ := exists_integer_lift b q
  let r : ι → ℝ := ∑ j, u j • Pi.single (l j) 1
  have hr (i) : |r i| ≤ p * t := by
    have hle : Fintype.card κ ≤ Fintype.card ι := by
      simpa only [finrank_pi] using (basis_linearIndependent b).fintype_card_le_finrank
    rw [show r i = _ from Finset.sum_apply _ _ _]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (t : ℝ) fun j _ => ?_).trans ?_
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by simp [Pi.single_apply]; split <;> simp)).trans (hu j)
    rw [card_univ, nsmul_eq_mul]
    gcongr
  have hy' (i) : integerPoint y ⬝ᵥ integerPoint (b i).val = (q i : ℝ) := by
    rw [dotProduct_comm, ← hy]; simp [dotProduct, integerPoint]
  have he (x) (hx : x ∈ E) : integerPoint y ⬝ᵥ x = r ⬝ᵥ x := by
    rw [← hE.span_basis b] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [hy', dotProduct_comm]
      unfold r
      rw [dotProduct_sum]
      simp only [dotProduct_smul, smul_eq_mul, dotProduct_single_one]
      have he := congrFun hq i
      simp only [mulVec, dotProduct, Matrix.map_apply, of_apply, Int.coe_castRingHom, integerPoint] at he
      simpa only [integerPoint, mul_comm] using he.symm
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, dotProduct_add, hx, hy]
    | smul a x _ hx => rw [dotProduct_smul, dotProduct_smul, hx]
  obtain ⟨z, hz, hz'⟩ := hc y r he
  refine ⟨z, r, ?_, hr, fun x hx => (hz x hx).trans (he x hx), fun i =>
    (hz _ (mem_integerLattice.mp (b i).property)).trans (hy' i)⟩
  intro i
  simpa only [sub_zero] using (abs_sub_le (z i : ℝ) (r i) 0).trans
    (add_le_add (hz' i) (by simpa only [sub_zero] using hr i))

private theorem row_shift_count (b : Basis κ ℤ (integerLattice E))
    (hE : IsRational E) (ht : 0 < t) (hc : RowCover E D) (hd : 0 ≤ D)
    (h : RowSeparated E s (2 * (p * t)))
    (hs : ∀ a ∈ s, ∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ (H : ℝ) - 1) :
    (t : ℝ) ^ Fintype.card κ * height E * s.card ≤
      p ^ Fintype.card κ * ((H : ℝ) + 2 * (D + p * t)) ^ Fintype.card ι := by
  classical
  obtain ⟨l, hl, hsize⟩ := exists_height_pivot b
  obtain ⟨T, hT, hres⟩ := exists_minor_residues _ hl ht
  choose! u hu hur using hres
  have hshift (q) (hq : q ∈ T) :=
    exists_row_shift hE hc b l q (u q) (hu q hq) (hur q hq)
  choose! z r hz hr he hq using hshift
  let f := fun a : (κ → ℤ) × (ι → ℤ) => a.2 + z a.1
  have hinj : Set.InjOn f (↑(T ×ˢ s)) := by
    rintro ⟨q, a⟩ hqa ⟨q', a'⟩ hqa' hf
    obtain ⟨h₁, ha⟩ := mem_product.mp hqa
    obtain ⟨h₂, ha'⟩ := mem_product.mp hqa'
    change a + z q = a' + z q' at hf
    have heq : a - a' = z q' - z q := by rw [sub_eq_sub_iff_add_eq_add, hf, add_comm a']
    have hg (x) : integerPoint (a - a') ⬝ᵥ x =
        integerPoint (z q') ⬝ᵥ x - integerPoint (z q) ⬝ᵥ x := by
      rw [heq, show integerPoint (z q' - z q) = integerPoint (z q') - integerPoint (z q)
        by ext; simp [integerPoint], sub_dotProduct]
    have hu (i) : |(r q' - r q) i| ≤ 2 * (p * t) := by
      rw [Pi.sub_apply, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hr q' h₂ i) (hr q h₁ i))
    have he' := h a ha a' ha' (r q' - r q) hu (by
      intro x hx
      rw [hg, he q' h₂ x hx, he q h₁ x hx, sub_dotProduct])
    have hq' : q' = q := by
      funext i
      have hi := he' _ (mem_integerLattice.mp (b i).property)
      rwa [hg, hq q' h₂, hq q h₁, sub_eq_zero, Int.cast_inj] at hi
    subst q'
    exact Prod.ext rfl (add_right_cancel hf)
  have hbox := TranslationCount.card_le_box (W := H)
    (show 0 ≤ D + p * t by positivity) ((T ×ˢ s).image f) (by
      intro x hx i
      obtain ⟨⟨q, a⟩, hqa, rfl⟩ := mem_image.mp hx
      obtain ⟨h₁, ha⟩ := mem_product.mp hqa
      obtain ⟨h₀, h₃⟩ := hs a ha i
      obtain ⟨h₄, h₅⟩ := abs_le.mp (hz q h₁ i)
      simp only [f, Pi.add_apply, Int.cast_add]
      constructor <;> linarith only [h₀, h₃, h₄, h₅])
  rw [card_image_of_injOn hinj, card_product, hT, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    show ∀ z : ℤ, (z.natAbs : ℝ) = |(z : ℝ)| from fun z => by simp] at hbox
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsize (by positivity)) (by positivity)) ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbox (by positivity)

/-- Tang and Lim, arXiv:2612.27844, Lemma 12, p. 19. -/
theorem RowSeparated.card_mul_le (h : RowSeparated E s (2 * (p * t)))
    (hE : IsRational E) (ht : 0 < t) (hc : RowCover E (p * (2 * (p * t))))
    (hs : ∀ a ∈ s, ∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ (H : ℝ) - 1) :
    (t : ℝ) ^ finrank ℝ E * height E * s.card ≤
      p ^ finrank ℝ E * ((H : ℝ) + 2 * ((2 * p + 1) * p * t)) ^ Fintype.card ι := by
  have hcard := row_shift_count (finBasis ℤ (integerLattice E)) hE ht hc (by positivity) h hs
  rw [Fintype.card_fin, hE.finrank_integerLattice,
    show p * (2 * (p * t)) + p * t = (2 * p + 1) * p * t by ring] at hcard
  exact hcard

end Optimlib.RationalSubspace
