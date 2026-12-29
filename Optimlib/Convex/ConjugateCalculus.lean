module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Optimlib.Convex.Conjugate

import Mathlib.Data.EReal.Inv

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

theorem fenchelConjugate_mul (f : H → EReal) {c : ℝ} (hc : 0 < c) (u : H) :
    fenchelConjugate (fun x => (c : EReal) * f x) u =
      (c : EReal) * fenchelConjugate f (c⁻¹ • u) := by
  have gc : GaloisConnection (fun r : EReal => r * c) (fun r : EReal => r / c) :=
    fun _ _ => (EReal.le_div_iff_mul_le (EReal.coe_pos.mpr hc) (EReal.coe_ne_top c)).symm
  unfold fenchelConjugate
  rw [mul_comm (c : EReal) (⨆ _, _), gc.l_iSup]
  refine iSup_congr fun x => ?_
  rw [mul_comm, EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc.le)
    (EReal.coe_ne_top c), real_inner_smul_left, ← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne']

theorem fenchelConjugate_comp_smul (f : H → EReal) {c : ℝ} (hc : c ≠ 0) (u : H) :
    fenchelConjugate (fun x => f (c • x)) u = fenchelConjugate f (c⁻¹ • u) := by
  have hs : Function.Surjective (fun x : H => c • x) :=
    fun x => ⟨c⁻¹ • x, smul_inv_smul₀ hc x⟩
  unfold fenchelConjugate
  rw [← hs.iSup_comp (fun x => (⟪c⁻¹ • u, x⟫ : EReal) - f x)]
  refine iSup_congr fun x => ?_
  rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hc]

private theorem iSup_add_coe {α : Type*} (g : α → EReal) (b : ℝ) :
    (⨆ x, g x) + (b : EReal) = ⨆ x, g x + (b : EReal) := by
  have gc : GaloisConnection (fun r : EReal => r + b) (fun r : EReal => r - b) :=
    fun _ _ => (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot b))
      (.inl (EReal.coe_ne_top b))).symm
  exact gc.l_iSup

theorem fenchelConjugate_translate (f : H → EReal) (a u : H) :
    fenchelConjugate (fun x => f (x - a)) u = fenchelConjugate f u + (⟪u, a⟫ : EReal) := by
  have hs : Function.Surjective (fun x : H => x + a) := fun x => ⟨x - a, sub_add_cancel _ _⟩
  unfold fenchelConjugate
  rw [iSup_add_coe, ← hs.iSup_comp (fun x => (⟪u, x⟫ : EReal) - f (x - a))]
  refine iSup_congr fun x => ?_
  rw [add_sub_cancel_right, inner_add_right, EReal.coe_add, sub_eq_add_neg, sub_eq_add_neg,
    add_right_comm]

theorem fenchelConjugate_add_affine (f : H → EReal) (a : H) (b : ℝ) (u : H) :
    fenchelConjugate (fun x => f x + ↑(⟪a, x⟫ + b)) u =
      fenchelConjugate f (u - a) - (b : EReal) := by
  unfold fenchelConjugate
  rw [sub_eq_add_neg (⨆ _, _), ← EReal.coe_neg, iSup_add_coe]
  refine iSup_congr fun x => ?_
  have h : ⟪u, x⟫ = ⟪u - a, x⟫ + ⟪a, x⟫ := by rw [inner_sub_left, sub_add_cancel]
  rw [h, EReal.coe_add,
    EReal.add_sub_add_comm (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)),
    EReal.coe_add, EReal.sub_add_cancel_left, EReal.coe_neg]

theorem fenchelConjugate_separable_prod {f : H → EReal} {g : K → EReal}
    (hf : IsProperFunction f) (hg : IsProperFunction g) (u : WithLp 2 (H × K)) :
    fenchelConjugate (fun x : WithLp 2 (H × K) => f x.fst + g x.snd) u =
      fenchelConjugate f u.fst + fenchelConjugate g u.snd := by
  have he (x : WithLp 2 (H × K)) :
      (⟪u, x⟫ : EReal) - (f x.fst + g x.snd) =
        ((⟪u.fst, x.fst⟫ : EReal) - f x.fst) + ((⟪u.snd, x.snd⟫ : EReal) - g x.snd) := by
    rw [WithLp.prod_inner_apply, EReal.coe_add,
      EReal.add_sub_add_comm (.inl (hf.ne_bot _)) (.inr (hg.ne_bot _))]
    rfl
  apply le_antisymm
  · refine iSup_le fun x => ?_
    rw [he]
    exact add_le_add (inner_sub_le_fenchelConjugate f _ _) (inner_sub_le_fenchelConjugate g _ _)
  · apply EReal.add_le_of_forall_lt
    intro a ha b hb
    obtain ⟨x, hx⟩ := lt_iSup_iff.mp ha
    obtain ⟨y, hy⟩ := lt_iSup_iff.mp hb
    refine le_iSup_of_le (WithLp.toLp 2 (x, y)) ?_
    rw [he]
    exact add_le_add hx.le hy.le

private theorem coe_sum_sub_sum {ι : Type*} (a : ι → ℝ) (b : ι → EReal)
    (hb : ∀ i, b i ≠ ⊥) (s : Finset ι) :
    (↑(∑ i ∈ s, a i) : EReal) - ∑ i ∈ s, b i = ∑ i ∈ s, ((a i : EReal) - b i) := by
  classical
  have hsum (t : Finset ι) : ∑ i ∈ t, b i ≠ ⊥ := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => rw [Finset.sum_insert hi]; exact EReal.add_ne_bot_iff.mpr ⟨hb i, ih⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add,
      EReal.add_sub_add_comm (.inl (hb i)) (.inr (hsum s)), ih]

theorem fenchelConjugate_separable_sum {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {f : ∀ i, E i → EReal} (hf : ∀ i, IsProperFunction (f i)) (u : PiLp 2 E) :
    fenchelConjugate (fun x : PiLp 2 E => ∑ i, f i (x i)) u =
      ∑ i, fenchelConjugate (f i) (u i) := by
  classical
  let g (i : ι) (x : E i) := (⟪u i, x⟫ : EReal) - f i x
  have he (x : PiLp 2 E) : (⟪u, x⟫ : EReal) - ∑ i, f i (x i) = ∑ i, g i (x i) := by
    rw [PiLp.inner_apply]
    exact coe_sum_sub_sum _ _ (fun i => (hf i).ne_bot (x i)) _
  unfold fenchelConjugate
  simp_rw [he]
  apply le_antisymm
  · exact iSup_le fun x => Finset.sum_le_sum fun i _ => le_iSup (g i) (x i)
  suffices h : ∀ s : Finset ι, ∑ i ∈ s, ⨆ y, g i y ≤
      ⨆ x : PiLp 2 E, ∑ i ∈ s, g i (x i) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (add_le_add le_rfl ih).trans ?_
    apply EReal.add_le_of_forall_lt
    intro a ha b hb
    obtain ⟨y, hy⟩ := lt_iSup_iff.mp ha
    obtain ⟨x, hx⟩ := lt_iSup_iff.mp hb
    refine le_iSup_of_le (WithLp.toLp 2 (Function.update x.ofLp i y)) ?_
    rw [Finset.sum_insert hi, WithLp.ofLp_toLp, Function.update_self]
    refine add_le_add hy.le (hx.le.trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)))
    rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

end Optimlib
