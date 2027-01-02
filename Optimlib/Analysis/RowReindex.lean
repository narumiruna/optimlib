module

public import Optimlib.Analysis.RowFamily

@[expose] public section

set_option autoImplicit false

namespace Optimlib.AuxiliaryRows.RationalFamily

open Finset MvPolynomial PolynomialCount

variable {σ κ : Type} [DecidableEq σ] {S : Finset σ} {U : ℕ → Finset σ} {M L D c r : ℕ}
  (a : RationalFamily σ κ S U M L D c) {t : ℕ → ℕ}

private theorem wt_reindex (r : ℕ) {B : ℕ} {p : MvPolynomial σ ℝ}
    (h : weightedTotalDegree (blockWeight S D) p ≤ B) :
    weightedTotalDegree (blockWeight S ((r + 1) * D)) p ≤ (r + 1) * B := by
  refine Finset.sup_le fun d hd => ?_
  refine le_trans ?_ (Nat.mul_le_mul_left _ ((le_weightedTotalDegree _ hd).trans h))
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Nat.mul_left_comm (r + 1)]
  apply Nat.mul_le_mul_left
  unfold blockWeight
  split <;> simp

def reindex (hr : r ≤ L) (ht : ∀ i ∈ Icc 1 r, t i ∈ Icc 1 L) :
    RationalFamily σ κ S (U ∘ t) M r ((L+1)*D) c where
  num := a.num ∘ t
  den := a.den ∘ t
  num_degree i hi j k := by
    rw [Nat.mul_assoc (r + 1)]
    exact wt_reindex r (a.num_degree _ (ht i hi) j k)
  den_degree i hi j := by
    exact (wt_reindex r (a.den_degree _ (ht i hi) j)).trans
      (Nat.mul_le_mul_right D (Nat.succ_le_succ hr))
  num_vars i hi := a.num_vars _ (ht i hi)
  den_vars i hi := a.den_vars _ (ht i hi)

theorem valid_reindex (hr : r ≤ L) (ht : ∀ i ∈ Icc 1 r, t i ∈ Icc 1 L) {x : σ → ℝ}
    (h : a.Valid x) : (a.reindex hr ht).Valid x :=
  fun i hi => h _ (ht i hi)

end Optimlib.AuxiliaryRows.RationalFamily
