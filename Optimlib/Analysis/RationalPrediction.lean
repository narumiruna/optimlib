module

public import Optimlib.Analysis.PolynomialSigns
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Finset MvPolynomial
open scoped BigOperators

namespace Optimlib.PolynomialCount

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

private noncomputable def threshold (a b : MvPolynomial σ ℝ) (r : ℕ) : MvPolynomial σ ℝ :=
  b * (a - C ((r : ℝ) + 1 / 2) * b)

omit [Fintype σ] in
private theorem threshold_degree {a b : MvPolynomial σ ℝ} {D : ℕ}
    (ha : a.totalDegree ≤ D) (hb : b.totalDegree ≤ D) (r : ℕ) :
    (threshold a b r).totalDegree ≤ 2 * D := by
  rw [two_mul]
  refine (totalDegree_mul _ _).trans (add_le_add hb ?_)
  apply (totalDegree_sub _ _).trans
  refine max_le ha ((totalDegree_mul _ _).trans ?_)
  simpa only [totalDegree_C, zero_add] using hb

omit [Fintype σ] in
private theorem threshold_sign {a b : MvPolynomial σ ℝ} {x : σ → ℝ} {u : ℕ}
    (hb : eval x b ≠ 0) (h : |eval x a / eval x b - u| < 1 / 2) (r : ℕ) :
    (u ≤ r → eval x (threshold a b r) < 0) ∧
    (r < u → 0 < eval x (threshold a b r)) := by
  have he : eval x (threshold a b r) =
      (eval x a / eval x b - (r + 1 / 2 : ℝ)) * eval x b ^ 2 := by
    simp only [threshold, map_mul, map_sub, eval_C]
    field_simp
  rw [he]
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  constructor
  · intro hle
    exact mul_neg_of_neg_of_pos (by linarith only [hu, (Nat.cast_le.mpr hle : (u : ℝ) ≤ r)])
      (sq_pos_of_ne_zero hb)
  · intro hlt
    have hnext : (r : ℝ) + 1 ≤ u := by exact_mod_cast hlt
    exact mul_pos (by linarith only [hl, hnext]) (sq_pos_of_ne_zero hb)

variable {I : Type*} [Fintype I] {W D : ℕ}

theorem card_le_of_rational_predictions (a b : I → MvPolynomial σ ℝ)
    (ha : ∀ i, (a i).totalDegree ≤ D) (hb : ∀ i, (b i).totalDegree ≤ D)
    (u : ι → I → Fin W) (hu : Function.Injective u)
    (hfit : ∀ t, ∃ x : σ → ℝ, ∀ i, eval x (b i) ≠ 0 ∧
      |eval x (a i) / eval x (b i) - (u t i).val| < 1 / 2) :
    Fintype.card ι ≤ (4 * D * Fintype.card I * (W - 1) + 3) ^ Fintype.card σ := by
  classical
  choose x hx using hfit
  let f (j : I × Fin (W - 1)) := threshold (a j.1) (b j.1) j.2.val
  have hd (j : I × Fin (W - 1)) : (f j).totalDegree ≤ 2 * D :=
    threshold_degree (ha _) (hb _) _
  have hs (t : ι) (i : I) (r : Fin (W - 1)) :=
    threshold_sign (hx t i).1 (hx t i).2 r.val
  have hn (t : ι) (j : I × Fin (W - 1)) : eval (x t) (f j) ≠ 0 := by
    rcases le_or_gt (u t j.1).val j.2.val with h | h
    · exact ((hs t j.1 j.2).1 h).ne
    · exact ((hs t j.1 j.2).2 h).ne'
  have hle (t v : ι) (hp : ∀ j, 0 < eval (x t) (f j) * eval (x v) (f j)) (i : I) :
      (u v i).val ≤ (u t i).val := by
    by_contra! hlt
    let r : Fin (W - 1) := ⟨(u t i).val, by have := (u v i).isLt; omega⟩
    exact (hp (i, r)).not_ge (mul_nonpos_of_nonpos_of_nonneg
      ((hs t i r).1 le_rfl).le ((hs v i r).2 hlt).le)
  have hsep (t v : ι) (hp : ∀ j, 0 < eval (x t) (f j) * eval (x v) (f j)) : t = v := by
    refine hu (funext fun i => Fin.ext (le_antisymm ?_ (hle t v hp i)))
    exact hle v t (fun j => by rw [mul_comm]; exact hp j) i
  have hc := card_le_of_strict_signs f hd x hn hsep
  rw [Fintype.card_prod, Fintype.card_fin, show
    2 * (Fintype.card I * (W - 1) * (2 * D)) = 4 * D * Fintype.card I * (W - 1) by ring] at hc
  exact hc

theorem expect_le_of_rational_predictions [DecidableEq I] [NeZero W] (bad : (I → Fin W) → Prop)
    [DecidablePred bad] (a b : I → MvPolynomial σ ℝ)
    (ha : ∀ i, (a i).totalDegree ≤ D) (hb : ∀ i, (b i).totalDegree ≤ D)
    (hd : Fintype.card σ ≤ Fintype.card I)
    (hfit : ∀ u, bad u → ∃ x : σ → ℝ, ∀ i, eval x (b i) ≠ 0 ∧
      |eval x (a i) / eval x (b i) - (u i).val| < 1 / 2) :
    (𝔼 u, if bad u then (1 : ℝ) else 0) ≤
      (4 * (D : ℝ) * Fintype.card I + 3) ^ Fintype.card σ /
        (W : ℝ) ^ (Fintype.card I - Fintype.card σ) := by
  classical
  have hW : 0 < (W : ℝ) := Nat.cast_pos.mpr (NeZero.pos W)
  have hc := card_le_of_rational_predictions a b ha hb
    (fun u : Subtype bad => u.val) Subtype.val_injective (fun u => hfit u u.property)
  have hb' : 4 * D * Fintype.card I * (W - 1) + 3 ≤ (4 * D * Fintype.card I + 3) * W := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      (Nat.le_mul_of_pos_right _ (NeZero.pos W))
  have h := hc.trans (Nat.pow_le_pow_left hb' _)
  rw [mul_pow, Fintype.card_subtype] at h
  rw [expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_one, card_univ,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have he : (W : ℝ) ^ Fintype.card I =
      (W : ℝ) ^ Fintype.card σ * (W : ℝ) ^ (Fintype.card I - Fintype.card σ) := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  rw [he, div_mul_eq_div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) (by positivity)
  exact_mod_cast h

private theorem coefficient_le_pow {n m C p d D : ℕ}
    (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (hp : p ≤ C * m)
    (hd : d ≤ p) (hD : D ≤ C * n) :
    (4 * D * p + 3) ^ d ≤ n ^ ((4 * C ^ 2 + 6) * C * m) := by
  have hpow : 4 * C ^ 2 + 3 ≤ n ^ (4 * C ^ 2 + 3) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn _)
  have h : 4 * D * p + 3 ≤ n ^ (4 * C ^ 2 + 6) := by
    calc
      _ ≤ 4 * (C * n) * (C * n ^ 2) + 3 * n ^ 3 := by
        have hp' := hp.trans (Nat.mul_le_mul_left C hm)
        exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hD) hp')
          (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
      _ = (4 * C ^ 2 + 3) * n ^ 3 := by ring
      _ ≤ n ^ (4 * C ^ 2 + 3) * n ^ 3 := Nat.mul_le_mul_right _ hpow
      _ = _ := by rw [← pow_add]
  apply (Nat.pow_le_pow_left h d).trans
  rw [← pow_mul, mul_assoc (4 * C ^ 2 + 6)]
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (hd.trans hp))

theorem expect_le_of_rational_predictions_of_size [DecidableEq I] [NeZero W]
    (bad : (I → Fin W) → Prop) [DecidablePred bad] (a b : I → MvPolynomial σ ℝ)
    (ha : ∀ i, (a i).totalDegree ≤ D) (hb : ∀ i, (b i).totalDegree ≤ D)
    (hd : Fintype.card σ ≤ Fintype.card I)
    (hfit : ∀ u, bad u → ∃ x : σ → ℝ, ∀ i, eval x (b i) ≠ 0 ∧
      |eval x (a i) / eval x (b i) - (u i).val| < 1 / 2)
    {n m C : ℕ} (hn : 2 ≤ n) (hm : m ≤ n ^ 2)
    (hp : Fintype.card I ≤ C * m) (hD : D ≤ C * n) :
    (𝔼 u, if bad u then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ ((4 * C ^ 2 + 6) * C * m) / (W : ℝ) ^ (Fintype.card I - Fintype.card σ) := by
  apply (expect_le_of_rational_predictions bad a b ha hb hd hfit).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast coefficient_le_pow hn hm hp hd hD

end Optimlib.PolynomialCount
