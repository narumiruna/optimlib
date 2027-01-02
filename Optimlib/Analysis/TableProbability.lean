module

public import Optimlib.Analysis.RowProbability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false

namespace Optimlib.AuxiliaryRows

open Finset Real
open scoped Classical BigOperators

variable {M L : ℕ} {W : ℝ}

theorem alphabet_product (hW : 0 < W) {q : ℕ → ℝ} (h0 : q 0 = 0) (M L : ℕ)
    (d : ℕ → ℕ) :
    (W ^ q L) ^ M * (∏ i ∈ Icc 1 L, (W ^ (-q i) / W ^ (-q (i-1))) ^ (M - d i)) =
      W ^ (∑ i ∈ Icc 1 L, (q i - q (i-1)) * (min M (d i) : ℕ)) := by
  induction L with
  | zero => simp [h0]
  | succ L ih =>
    rw [prod_Icc_succ_top (Nat.succ_pos L), sum_Icc_succ_top (Nat.succ_pos L),
      rpow_add hW, ← ih, Nat.add_sub_cancel, ← rpow_sub hW,
      ← rpow_mul_natCast hW.le, ← rpow_mul_natCast hW.le, ← rpow_mul_natCast hW.le,
      mul_left_comm, mul_assoc (W ^ (q L * (M : ℝ))),
      mul_left_comm (W ^ (q L * (M : ℝ))), ← rpow_add hW, ← rpow_add hW]
    have h : ((M - d (L+1) : ℕ) : ℝ) + (min M (d (L+1)) : ℕ) = M := by
      exact_mod_cast Nat.sub_add_min_cancel _ _
    congr 2
    rw [show ((M - d (L+1) : ℕ) : ℝ) = M - (min M (d (L+1)) : ℕ) by linarith only [h]]
    ring

theorem restriction_card_le {I Q : Type} [Fintype Q] [Nonempty Q]
    (T : Finset (I → Q)) (s : Finset I) (e : Fin M ≃ ↥s) (event : (Fin M → Q) → Prop)
    [DecidablePred event] {B : ℝ} (h : ∀ y ∈ T, event (fun j => y (e j).val))
    (hp : (𝔼 x, if event x then (1 : ℝ) else 0) ≤ B) :
    ((T.image fun y (i : ↥s) => y i.val).card : ℝ) ≤ B * (Fintype.card Q : ℝ) ^ M := by
  have hQ := Fintype.card_pos (α := Q)
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    sum_boole, div_le_iff₀ (by positivity)] at hp
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (fun x => x ∘ e) ?_ ?_)) hp
  · rintro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _, h y hy⟩
  · exact (fun _ _ _ _ h => funext fun i => by simpa using congrFun h (e.symm i))

theorem restriction_card_le_of_savings {I Q : Type} [Fintype Q] [Nonempty Q]
    (T : Finset (I → Q)) (s : Finset I) (e : Fin M ≃ ↥s) (event : (Fin M → Q) → Prop)
    [DecidablePred event] {B : ℝ} (h : ∀ y ∈ T, event (fun j => y (e j).val))
    (hW : 1 < W) {q : ℕ → ℝ} (h0 : q 0 = 0) (hL : W ^ q L = Fintype.card Q)
    (d : ℕ → ℕ) (hp : (𝔼 x, if event x then (1 : ℝ) else 0) ≤ B *
      ∏ i ∈ Icc 1 L, (W ^ (-q i) / W ^ (-q (i-1))) ^ (M - d i)) :
    ((T.image fun y (i : ↥s) => y i.val).card : ℝ) ≤
      B * W ^ (∑ i ∈ Icc 1 L, (q i - q (i-1)) * (min M (d i) : ℕ)) := by
  refine (restriction_card_le T s e event h hp).trans_eq ?_
  rw [mul_assoc, mul_comm (∏ _ ∈ Icc 1 L, _), ← hL, alphabet_product (zero_lt_one.trans hW) h0]

theorem RationalFamily.label_count {σ κ I Q : Type} [Fintype σ] [DecidableEq σ]
    [Fintype κ] [Fintype Q] [Nonempty Q] [NeZero M] {S : Finset σ} {U : ℕ → Finset σ}
    {c D m : ℕ} {R : ℝ} {q ρ : ℕ → ℝ} {z : Fin M → Q → EuclideanSpace ℝ κ}
    (a : RationalFamily σ κ S U M L D c) (T : Finset (I → Q)) (s : Finset I) (e : Fin M ≃ ↥s)
    (hD : 1 ≤ D) (hW : 2 ≤ W) (hm : 1 ≤ m) (hR : W ^ m ≤ R)
    (hL : 1 ≤ L) (hL' : (L : ℝ) ≤ W ^ m)
    (h0 : q 0 = 0) (hq : W ^ q L = Fintype.card Q)
    (hp : Schedule L (fun i => W ^ (-q i))) (hmin : (W ^ m)⁻¹ ≤ W ^ (-q L))
    (hρ : ∀ h ∈ Icc 1 L, 0 < ρ h) (hmono : AntitoneOn ρ (Set.Icc 1 L))
    (hz : ∀ j x, ‖z j x‖ ≤ R)
    (h : ∀ y ∈ T, Target L R (fun i => W ^ (-q i)) ρ a.coefficients z (fun j => y (e j).val)) :
    ((T.image fun y (i : ↥s) => y i.val).card : ℝ) ≤
      (RationalFamily.candidateCount M L D c S.card (Fintype.card σ) : ℝ) ^ L * exp (38 * M * L) *
        W ^ (∑ i ∈ Icc 1 L, (q i - q (i-1)) * (min M (U i).card : ℕ)) :=
  restriction_card_le_of_savings T s e _ h (one_lt_two.trans_le hW) h0 hq (fun i => (U i).card)
    (a.target_le hD hW hm hR hL hL' hp hmin hρ hmono hz)

end Optimlib.AuxiliaryRows
