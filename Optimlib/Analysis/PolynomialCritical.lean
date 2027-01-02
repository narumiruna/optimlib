module

public import Optimlib.Analysis.PolynomialWeight
import Optimlib.Analysis.PolynomialFiber
import Optimlib.Analysis.PolynomialRegular
import Optimlib.Analysis.GenericShifts

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.PolynomialCount

open Finset MvPolynomial
open scoped Classical

variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ]

def blockWeight (S : Finset σ) (D : ℕ) (i : σ) : ℕ := if i ∈ S then 1 else D

private def critical (g : ι → MvPolynomial σ ℝ) (a : Finset ι) :
    σ ⊕ ↥a → MvPolynomial (σ ⊕ ↥a) ℝ :=
  Sum.elim (fun j => ∑ i : ↥a, X (.inr i) * rename Sum.inl (pderiv j (g i.val)))
    (fun i => rename Sum.inl (g i.val))

omit [Fintype σ] [Fintype ι] in
private theorem critical_weight (S : Finset σ) {D C : ℕ} (g : ι → MvPolynomial σ ℝ)
    (hd : ∀ i, weightedTotalDegree (blockWeight S D) (g i) ≤ D * C)
    (a : Finset ι) (i : σ ⊕ ↥a) :
    weightedTotalDegree (blockWeight (S.map (Function.Embedding.inl : σ ↪ σ ⊕ ↥a)) D)
      (critical g a i) ≤ D * (C + 1) := by
  let w := blockWeight (S.map (Function.Embedding.inl : σ ↪ σ ⊕ ↥a)) D
  have hw : w ∘ Sum.inl = blockWeight S D := by
    ext j
    simp [blockWeight, w]
  rw [Nat.mul_add, Nat.mul_one]
  rcases i with j | i
  · apply wt_sum
    intro i _
    refine (wt_mul w _ _).trans ?_
    rw [Nat.add_comm (D*C)]
    refine Nat.add_le_add ((wt_X _ _).trans ?_) ((wt_rename w _ Sum.inl_injective _).trans ?_)
    · simp [w, blockWeight]
    rw [hw]
    exact (wt_pderiv ..).trans (hd _)
  · refine (wt_rename w _ Sum.inl_injective _).trans ?_
    rw [hw]
    exact (hd _).trans (Nat.le_add_right _ _)

private def coeffs (p : ι → MvPolynomial σ ℝ) : Finset ℝ :=
  univ.biUnion fun i => (p i).support.image (fun a => (p i).coeff a)

private theorem regular_subsystem {α τ : Type} (p : ι → MvPolynomial τ ℝ) [Fintype τ]
    {b : α → ℝ} {s : Finset ℝ}
    (hb : ∀ v : α → ℝ, ∃ D : Derivation ℚ ℝ ℝ, (∀ t ∈ s, D t = 0) ∧ ∀ i, D (b i) = v i)
    (hs : coeffs p ⊆ s) {f : ι → α} (hf : Function.Injective f)
    {x : τ → ℝ} (hx : ∀ i, eval x (p i) = b (f i)) :
    Function.Surjective (fun u : τ → ℝ => fun i => ∑ j, eval x (pderiv j (p i)) * u j) := by
  apply jacobian_surjective
  intro v
  obtain ⟨D, hD, h⟩ := hb (Function.extend f v 0)
  refine ⟨D, fun i a => ?_, fun i => by rw [hx, h, hf.extend_apply]⟩
  by_cases ha : a ∈ (p i).support
  · exact hD _ (hs (mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ ha⟩))
  rw [notMem_support_iff.mp ha, map_zero]

/-- Tang and Lim, arXiv:2612.27844, Appendix D, (122). -/
theorem exists_perturbed_lists (S : Finset σ) {D C : ℕ} (hD : 1 ≤ D)
    (g : ι → MvPolynomial σ ℝ) (hd : ∀ i, weightedTotalDegree (blockWeight S D) (g i) ≤ D * C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ι → ℝ) (u : σ → ℝ) (f : Finset ι → Finset (σ → ℝ)),
      (∀ i, 0 < c i ∧ c i < ε) ∧
      (∀ a, (f a).card ≤ 2 ^ ((C + 2) * (Fintype.card σ + a.card)) * D ^ S.card) ∧
      ∀ (a : Finset ι) (x : σ → ℝ), (∀ i ∈ a, eval x (g i) = c i) →
        Function.Surjective (fun v : σ → ℝ => fun i : ↥a =>
          ∑ j, eval x (pderiv j (g i.val)) * v j) ∧
        ((∃ z : ↥a → ℝ, ∀ j, (∑ i : ↥a, z i * eval x (pderiv j (g i.val))) = u j) → x ∈ f a) := by
  let cs := coeffs g ∪ univ.biUnion (fun a => coeffs (critical g a))
  obtain ⟨b, hb, hdv⟩ := exists_generic_shifts (α := σ ⊕ ι) cs hε
  let j (a : Finset ι) : σ ⊕ ↥a → σ ⊕ ι := Sum.map id Subtype.val
  have hroot (a : Finset ι) :=
    exists_regular_fiber (S.map (Function.Embedding.inl : σ ↪ σ ⊕ ↥a)) hD
      (critical g a) (b ∘ j a) (critical_weight S g hd a)
      fun _ h => regular_subsystem (critical g a) (s := cs) hdv
        (fun _ ht => mem_union_right _ (mem_biUnion.mpr ⟨a, mem_univ _, ht⟩))
        (f := j a) (Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩) h
  choose t ht hr using hroot
  refine ⟨b ∘ Sum.inr, b ∘ Sum.inl, fun a => (t a).image (fun w => w ∘ Sum.inl),
    fun i => hb _, ?_, ?_⟩
  · intro a
    refine card_image_le.trans ?_
    simpa only [card_map, Fintype.card_sum, Fintype.card_coe] using ht a
  · intro a x hx
    constructor
    · apply regular_subsystem (fun i : ↥a => g i.val) hdv _
        (Sum.inr_injective.comp Subtype.val_injective) (x := x) (fun i => hx _ i.property)
      intro z hz
      obtain ⟨i, -, h⟩ := mem_biUnion.mp hz
      exact mem_union_left _ (mem_biUnion.mpr ⟨i.val, mem_univ _, h⟩)
    · rintro ⟨z, hz⟩
      refine mem_image.mpr ⟨Sum.elim x z, (hr _ _).mpr ?_, rfl⟩
      rintro (l | i)
      · simp only [critical, Sum.elim_inl, map_sum, map_mul, eval_X, Sum.elim_inr, eval_rename]
        exact hz l
      · rw [critical, Sum.elim_inr, eval_rename]
        exact hx _ i.property

end Optimlib.PolynomialCount
