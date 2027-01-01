module

public import Optimlib.Analysis.RationalPrediction
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

open Finset MvPolynomial
open scoped BigOperators

namespace Optimlib.PolynomialCount

variable {Ω I R : Type*} {n m W D C gap K : ℕ}

def HasPredictions (grid : Ω → I → Fin W) (S : Finset I) (d D : ℕ)
    (event : Ω → Prop) : Prop :=
  ∀ z : {i // i ∉ S} → Fin W,
    ∃ a b : S → MvPolynomial (Fin d) ℝ,
      (∀ i, (a i).totalDegree ≤ D) ∧ (∀ i, (b i).totalDegree ≤ D) ∧
      ∀ u, event u → (∀ i : {i // i ∉ S}, grid u i = z i) →
        ∃ x : Fin d → ℝ, ∀ i : S, eval x (b i) ≠ 0 ∧
          |eval x (a i) / eval x (b i) - (grid u i).val| < 1 / 2

variable [Fintype Ω] [Fintype I] [DecidableEq I] [NeZero W]

theorem HasPredictions.expect_le (grid : Ω ≃ (I → Fin W))
    {S : Finset I} {d : ℕ} (event : Ω → Prop) [DecidablePred event]
    (hfit : HasPredictions grid S d D event)
    (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (hp : S.card ≤ C * m)
    (hd : d + gap ≤ S.card) (hD : D ≤ C * n) :
    (𝔼 u, if event u then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ ((4 * C ^ 2 + 6) * C * m) / (W : ℝ) ^ gap := by
  let e := grid.trans ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin W)).trans
    (Equiv.prodComm _ _))
  rw [Fintype.expect_equiv e _ (fun v => if event (e.symm v) then (1 : ℝ) else 0)
    (fun u => by simp), ← univ_product_univ, expect_product]
  refine Finset.expect_le univ_nonempty fun z _ => ?_
  obtain ⟨a, b, ha, hb, h⟩ := hfit z
  have hfit' (v : S → Fin W) (hv : event (e.symm (z, v))) :
      ∃ x : Fin d → ℝ, ∀ i : S, eval x (b i) ≠ 0 ∧
        |eval x (a i) / eval x (b i) - (v i).val| < 1 / 2 := by
    have h₁ : (fun i : {i // i ∉ S} => grid (e.symm (z, v)) i) = z :=
      congrArg Prod.fst (e.apply_symm_apply (z, v))
    have h₂ : (fun i : S => grid (e.symm (z, v)) i) = v :=
      congrArg Prod.snd (e.apply_symm_apply (z, v))
    obtain ⟨x, hx⟩ := h _ hv (congrFun h₁)
    refine ⟨x, fun i => ?_⟩
    rw [← congrFun h₂ i]
    exact hx i
  have hd' : Fintype.card (Fin d) ≤ Fintype.card S := by
    rw [Fintype.card_fin, Fintype.card_coe]; omega
  refine (expect_le_of_rational_predictions_of_size (fun v => event (e.symm (z, v)))
    a b ha hb hd' hfit' hn hm (by rwa [Fintype.card_coe]) hD).trans ?_
  have hW : (1 : ℝ) ≤ W := by exact_mod_cast NeZero.pos W
  refine div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hW ?_)
  rw [Fintype.card_fin, Fintype.card_coe]
  omega

theorem expect_le_of_prediction_cover [Fintype R] (grid : Ω ≃ (I → Fin W))
    (bad : Ω → Prop) [DecidablePred bad] (event : R → Ω → Prop)
    (S : R → Finset I) (d : R → ℕ)
    (hcover : ∀ u, bad u → ∃ r, event r u)
    (hfit : ∀ r, HasPredictions grid (S r) (d r) D (event r))
    (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (hp : ∀ r, (S r).card ≤ C * m)
    (hd : ∀ r, d r + gap ≤ (S r).card) (hD : D ≤ C * n)
    (hR : Fintype.card R ≤ n ^ (K * m)) :
    (𝔼 u, if bad u then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ ((K + (4 * C ^ 2 + 6) * C) * m) / (W : ℝ) ^ gap := by
  classical
  let E (u : Ω) (r : R) := if event r u then (1 : ℝ) else 0
  have hE (u : Ω) (r : R) : 0 ≤ E u r := by unfold E; split <;> norm_num
  have hu (u : Ω) : (if bad u then (1 : ℝ) else 0) ≤ ∑ r, E u r := by
    split
    · rename_i h
      obtain ⟨r, hr⟩ := hcover u h
      simpa only [E, ite_eq_left hr] using
        (single_le_sum (f := E u) (fun i _ => hE u i) (mem_univ r))
    · exact sum_nonneg fun r _ => hE u r
  refine (expect_le_expect fun u _ => hu u).trans ?_
  rw [expect_sum_comm]
  refine (sum_le_card_nsmul _ _ _ fun r _ =>
    (hfit r).expect_le grid (event r) hn hm (hp r) (hd r) hD).trans ?_
  rw [card_univ, nsmul_eq_mul, add_mul K, pow_add, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hR) (by positivity)

end Optimlib.PolynomialCount
