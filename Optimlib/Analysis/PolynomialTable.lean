module

public import Optimlib.Analysis.TableCompression
import Optimlib.Analysis.PolynomialRestriction
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PolynomialCount

open Finset MvPolynomial
open scoped Classical

variable {σ I Q : Type} [Fintype σ] [Fintype I] [Fintype Q] [DecidableEq σ]
  {D n M A : ℕ} {ρ : ℝ}

private theorem size_bound {d q b e : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hd : d ≤ n^2)
    (hm : 1 ≤ M) (hb : b ≤ M) (hD : D ≤ n^A) :
    (d + 1)^M * (q^2 + 1)^e * listBound ((d + 1)*D) 6 b b 4 ≤
      n ^ ((26 + A)*M) * q ^ (3*e) := by
  have h3 {x : ℕ} (hx : 2 ≤ x) : x^2 + 1 ≤ x^3 := by
    rw [pow_succ]
    exact (show x^2 + 1 ≤ x^2 * 2 by rw [mul_two]; gcongr; exact Nat.one_le_pow _ _ (by omega)).trans
      (Nat.mul_le_mul_left _ hx)
  have hd' := (Nat.add_le_add_right hd 1).trans (h3 hn)
  have ht : listBound ((d+1)*D) 6 b b 4 ≤
      n^(4*M) * (n^(16*M) * n^((3 + A)*M)) := by
    unfold listBound
    refine Nat.mul_le_mul ((Nat.pow_le_pow_left hn 4).trans (Nat.pow_le_pow_right (by omega)
      (Nat.le_mul_of_pos_right _ hm))) (Nat.mul_le_mul ?_ ?_)
    · exact (Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [pow_mul, pow_add]
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul hd' hD) b).trans (Nat.pow_le_pow_right (by positivity) hb)
  calc
    _ ≤ (n^3)^M * (q^3)^e * (n^(4*M) * (n^(16*M) * n^((3 + A)*M))) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hd' M) (Nat.pow_le_pow_left (h3 hq) e)) ht
    _ = _ := by
      rw [mul_right_comm, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      ring_nf

theorem table_count_of_polynomials (E : Finset σ) (v : Q → MvPolynomial σ ℝ)
    (g q : I → MvPolynomial σ ℝ)
    (hn : 2 ≤ n) (halph : 2 ≤ Fintype.card Q) (hd : Fintype.card I ≤ n^2)
    (hD : 1 ≤ D) (hdeg : D ≤ n^A)
    (hv : ∀ a, (v a).totalDegree ≤ D) (he : ∀ a, (v a).vars ⊆ E)
    (hg : ∀ i, (g i).totalDegree ≤ D) (hq : ∀ i, (q i).totalDegree ≤ D)
    (hρ : 0 < ρ) (hm : 1 ≤ M) (hM : M ≤ Fintype.card I)
    (hsize : min (Fintype.card σ) (Fintype.card I) ≤ M)
    (T : Finset (I → Q)) (hT : ∀ y ∈ T, ∃ x : σ → ℝ, (∀ i, eval x (q i) ≠ 0) ∧
      Matches (fun a u => eval u (v a)) (fun i u => eval u (g i) / eval u (q i)) ρ x y) :
    ∃ s : Finset I, s.card = M ∧ T.card ≤ n ^ ((26 + A)*M) * Fintype.card Q ^ (3*E.card) *
        (T.image fun y (i : ↥s) => y i.val).card := by
  by_cases hall : Fintype.card I = M
  · refine ⟨univ, card_univ.trans hall, ?_⟩
    rw [card_image_of_injective _ (by
      intro y z h
      exact funext fun i => congrFun h ⟨i, mem_univ i⟩)]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  let B := (Fintype.card I + 1)*D
  have hB : D ≤ B := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hwt (f : MvPolynomial σ ℝ) :
      weightedTotalDegree (blockWeight univ B) f = f.totalDegree := by
    have : blockWeight (univ : Finset σ) B = 1 := by ext; simp [blockWeight]
    rw [this, weightedTotalDegree_one]
  let q' := ∏ i, q i
  have hwq : weightedTotalDegree (blockWeight univ B) q' ≤ B := by
    refine (AddMonoidAlgebra.supDegree_prod_le (map_zero _) (map_add _)).trans ?_
    refine (sum_le_card_nsmul univ _ D (fun i _ => (hwt _).trans_le (hq i))).trans ?_
    rw [card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have heq (x : σ → ℝ) : eval x q' ≠ 0 ↔ ∀ i, eval x (q i) ≠ 0 := by
    simp only [q', map_prod, prod_ne_zero_iff, mem_univ, forall_true_left]
  choose x hx hy using fun y : ↥T => hT y.val y.property
  obtain ⟨K, c, hc, hsub, hvalid⟩ := exists_restriction univ (hD.trans hB) (le_refl 2)
    (fun _ : Unit => 0) (fun _ => q') (by simp [weightedTotalDegree_zero]) (fun _ => hwq)
    (Set.finite_range x) (by rintro _ ⟨y, rfl⟩ _; exact ⟨by simp, (heq _).mpr (hx y)⟩)
  let V (a : Q) (θ : ↥K) := eval θ.val (v a)
  let G (i : I) (θ : ↥K) := eval θ.val (g i) / eval θ.val (q i)
  have hv' a b : c.Ratio E (fun θ => V a θ - V b θ) := by
    refine ⟨v a - v b, 1, ?_, ?_, (vars_sub_subset _).trans (union_subset (he a) (he b)),
      by simp, ?_⟩
    · rw [hwt]
      exact (totalDegree_sub _ _).trans ((max_le (hv a) (hv b)).trans (by omega))
    · rw [hwt, totalDegree_one]; exact Nat.zero_le _
    · simp [hc, V]
  have hg' i a : c.Ratio univ (fun θ => V a θ - G i θ) := by
    refine ⟨v a * q i - g i, q i, ?_, ?_, subset_univ _, subset_univ _, ?_⟩
    · rw [hwt]
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
      · have := hv a; have := hq i; omega
      · have := hg i; omega
    · rw [hwt]
      exact (hq i).trans (by omega)
    · intro θ
      rw [hc]
      have hnz := (heq _).mp (hvalid _ θ.property ()).2 i
      exact ⟨hnz, by simp [V, G, sub_div, mul_div_cancel_right₀ _ hnz]⟩
  obtain ⟨s, hs, hcount⟩ := c.table_count (hD.trans hB) E V G hρ hv' hg' hM hsize T
    fun y h => ⟨⟨_, hsub ⟨⟨y, h⟩, rfl⟩⟩, hy ⟨y, h⟩⟩
  refine ⟨s, hs, hcount.trans (Nat.mul_le_mul_right _ ?_)⟩
  simpa only [Chart.slots, card_univ, Fintype.card_option, Fintype.card_sum, Fintype.card_unit,
    B] using size_bound (e := E.card) hn halph hd hm (by omega : Fintype.card σ ≤ M) hdeg

end Optimlib.PolynomialCount
