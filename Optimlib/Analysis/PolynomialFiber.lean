module

public import Optimlib.Analysis.PolynomialWeight
import Optimlib.Analysis.PolynomialDifference
import Optimlib.Analysis.BlockMonomials
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PolynomialCount

open Finset MvPolynomial Matrix

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem separate (w : σ → ℕ) (p : σ → MvPolynomial σ ℝ) {B : ℕ}
    (hd : ∀ i, weightedTotalDegree w (p i) ≤ B) (x : σ → ℝ)
    (hx : Function.Surjective (fun u : σ → ℝ => fun i => ∑ j, eval x (pderiv j (p i)) * u j)) :
    ∃ f : MvPolynomial σ ℝ, weightedTotalDegree w f ≤ Fintype.card σ * B ∧ eval x f ≠ 0 ∧
      ∀ y : σ → ℝ, y ≠ x → (∀ i, eval y (p i) = eval x (p i)) → eval y f = 0 := by
  choose q hq he hs using fun i => exists_secant w (p i) x
  let A := Matrix.of q
  refine ⟨A.det, wt_det w A (fun i j => (hq i j).trans (hd i)), ?_, ?_⟩
  · rw [RingHom.map_det]
    apply IsUnit.ne_zero
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
    have hm : (eval x).mapMatrix A = Matrix.of (fun i j => eval x (pderiv j (p i))) := by
      ext i j
      exact he i j
    rw [hm]
    exact hx
  · intro y hy hc
    rw [RingHom.map_det]
    by_contra h
    have hu := (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)))
    apply hy
    apply sub_eq_zero.mp
    apply hu
    rw [mulVec_zero]
    funext i
    exact (hs i y).symm.trans (sub_eq_zero.mpr (hc i))

private theorem weight_bound (S : Finset σ) {D C : ℕ} (hD : 1 ≤ D)
    (s : Finset (σ → ℝ)) (f : ↥s → MvPolynomial σ ℝ)
    (hd : ∀ x, weightedTotalDegree (fun i => if i ∈ S then 1 else D) (f x) ≤
      Fintype.card σ * (D * C))
    (hn : ∀ x, eval x.val (f x) ≠ 0)
    (hz : ∀ x y : ↥s, y ≠ x → eval y.val (f x) = 0) :
    s.card ≤ 2 ^ ((C + 1) * Fintype.card σ) * D ^ S.card := by
  classical
  let t := univ.biUnion fun x => (f x).support
  have ht := card_le_of_weights S (C := C) hD t fun a ha => by
    obtain ⟨x, -, h⟩ := mem_biUnion.mp ha
    exact (le_weightedTotalDegree _ h).trans (hd x)
  let b (x : ↥s) (a : ↥t) := (f x).coeff a.val
  have hind : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hzero : (∑ x, g x • f x) = 0 := by
      ext a
      rw [AddMonoidAlgebra.coeff_sum, sum_apply, AddMonoidAlgebra.coeff_zero, zero_apply]
      by_cases h : a ∈ t
      · have hs := congrFun hg ⟨a, h⟩
        rw [Finset.sum_apply] at hs
        simpa only [AddMonoidAlgebra.coeff_smul, Pi.smul_apply, smul_apply, b, Pi.zero_apply] using hs
      · refine sum_eq_zero fun x _ => ?_
        have hx : a ∉ (f x).support := fun hx => h (mem_biUnion.mpr ⟨x, mem_univ _, hx⟩)
        simp [notMem_support_iff.mp hx]
    intro x
    have h := congrArg (eval x.val) hzero
    rw [map_sum, sum_eq_single x, map_zero] at h
    · rw [smul_eq_C_mul, map_mul, eval_C] at h
      exact (mul_eq_zero.mp h).resolve_right (hn x)
    · intro y _ hne
      rw [smul_eq_C_mul, map_mul, hz y x hne.symm, mul_zero]
    · simp
  apply le_trans _ ht
  simpa only [Module.finrank_pi, Fintype.card_coe] using hind.fintype_card_le_finrank

/-- Tang and Lim, arXiv:2612.27844, Appendix D (122);
Brazelton, McKean and Pauli, Bézoutians and the A¹-degree, Proposition 3.3. -/
theorem exists_regular_fiber (S : Finset σ) {D C : ℕ} (hD : 1 ≤ D)
    (p : σ → MvPolynomial σ ℝ) (z : σ → ℝ)
    (hd : ∀ i, weightedTotalDegree (fun j => if j ∈ S then 1 else D) (p i) ≤ D * C)
    (hr : ∀ x : σ → ℝ, (∀ i, eval x (p i) = z i) →
      Function.Surjective (fun u : σ → ℝ => fun i => ∑ j, eval x (pderiv j (p i)) * u j)) :
    ∃ s : Finset (σ → ℝ), s.card ≤ 2 ^ ((C + 1) * Fintype.card σ) * D ^ S.card ∧
      ∀ x, x ∈ s ↔ ∀ i, eval x (p i) = z i := by
  let A := { x : σ → ℝ | ∀ i, eval x (p i) = z i }
  have bound (s : Finset (σ → ℝ)) (h : (s : Set (σ → ℝ)) ⊆ A) :
      s.card ≤ 2 ^ ((C + 1) * Fintype.card σ) * D ^ S.card := by
    choose f hf hn hz using fun x : ↥s => separate _ _ hd x.val (hr _ (h x.property))
    exact weight_bound S hD s f hf hn fun x y hy =>
      hz x y.val (fun he => hy (Subtype.ext he)) fun i => (h y.property i).trans (h x.property i).symm
  have hfin : A.Finite := by
    by_contra hinf
    obtain ⟨s, hs, he⟩ := Set.Infinite.exists_subset_card_eq hinf
      (2 ^ ((C + 1) * Fintype.card σ) * D ^ S.card + 1)
    exact (Nat.not_succ_le_self _) (he ▸ bound s hs)
  exact ⟨hfin.toFinset, bound _ hfin.coe_toFinset.subset, fun _ => hfin.mem_toFinset⟩

end Optimlib.PolynomialCount
