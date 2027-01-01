module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

set_option autoImplicit false

open MvPolynomial

namespace Optimlib.PolynomialCount

variable {ι σ : Type*}

private theorem exists_eval_basisFun [Fintype ι] (x : ι → σ → ℝ) (hx : Function.Injective x)
    (a : ι) : ∃ p : MvPolynomial σ ℝ, (fun b => eval (x b) p) = Pi.basisFun ℝ ι a := by
  classical
  have h : ∀ b : {b // b ≠ a}, ∃ i, x a i ≠ x b i :=
    fun b => Function.ne_iff.mp (hx.ne b.property.symm)
  choose i hi using h
  refine ⟨∏ b : {b // b ≠ a}, (X (i b) - C (x b (i b))) * C (x a (i b) - x b (i b))⁻¹, ?_⟩
  funext c
  rw [eval_prod, Pi.basisFun_apply]
  by_cases hc : c = a
  · subst c
    rw [Pi.single_eq_same]
    apply Finset.prod_eq_one
    intro b _
    rw [map_mul, map_sub, eval_X, eval_C, eval_C, mul_inv_cancel₀ (sub_ne_zero.mpr (hi b))]
  · rw [Pi.single_eq_of_ne hc]
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨c, hc⟩ : {b // b ≠ a}))
    simp

private theorem eval_mem_of_diagonal_system {k : ℕ} (P : σ → MvPolynomial σ ℝ)
    (hdeg : ∀ i, (P i).totalDegree ≤ k) (x : ι → σ → ℝ)
    (hs : ∀ a i, (x a i) ^ (k + 1) = eval (x a) (P i)) (V : Submodule ℝ (ι → ℝ))
    (hV : ∀ d : σ →₀ ℕ, (∀ i, d i ≤ k) → (fun a => eval (x a) (monomial d 1)) ∈ V)
    (p : MvPolynomial σ ℝ) : (fun a => eval (x a) p) ∈ V := by
  classical
  induction hn : p.totalDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    have he : (fun a => eval (x a) p) =
        ∑ d ∈ p.support, fun a => eval (x a) (monomial d (p.coeff d)) := by
      funext a
      rw [Finset.sum_apply, ← eval_sum, ← p.as_sum]
    rw [he]
    apply V.sum_mem
    intro d hd
    by_cases hb : ∀ i, d i ≤ k
    · simpa only [Pi.smul_def, smul_eq_mul, eval_monomial, one_mul] using
        V.smul_mem (p.coeff d) (hV d hb)
    obtain ⟨i, hi⟩ := not_forall.mp hb
    have hi' : Finsupp.single i (k + 1) ≤ d := Finsupp.single_le_iff.mpr (lt_of_not_ge hi)
    obtain ⟨e, rfl⟩ := exists_add_of_le hi'
    let c := p.coeff (Finsupp.single i (k + 1) + e)
    have hd' : (Finsupp.single i (k + 1) + e).degree ≤ n := hn ▸ le_totalDegree hd
    rw [map_add, Finsupp.degree_single] at hd'
    have hlt : (P i * monomial e c).totalDegree < n := by
      refine (totalDegree_mul _ _).trans_lt (lt_of_lt_of_le ?_ hd')
      exact Nat.add_lt_add_of_lt_of_le (Nat.lt_succ_of_le (hdeg i)) (totalDegree_monomial_le e c)
    simpa only [monomial_single_add, map_mul, map_pow, eval_X, hs] using
      ih _ hlt (P i * monomial e c) rfl

theorem card_le_of_diagonal_system [Fintype ι] [Fintype σ] {k : ℕ} (hk : 0 < k)
    (P : σ → MvPolynomial σ ℝ) (hdeg : ∀ i, (P i).totalDegree < k)
    (x : ι → σ → ℝ) (hx : Function.Injective x)
    (hs : ∀ a i, (x a i) ^ k = eval (x a) (P i)) :
    Fintype.card ι ≤ k ^ Fintype.card σ := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let v (d : σ → Fin (k + 1)) (a : ι) :=
    eval (x a) (monomial (Finsupp.equivFunOnFinite.symm fun i => (d i).val) 1)
  let V := Submodule.span ℝ (Set.range v)
  have hV : ∀ d : σ →₀ ℕ, (∀ i, d i ≤ k) → (fun a => eval (x a) (monomial d 1)) ∈ V := by
    intro d hd
    apply Submodule.subset_span
    refine ⟨fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩, ?_⟩
    simp [v]
  have htop : V = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℝ ι).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    obtain ⟨p, hp⟩ := exists_eval_basisFun x hx a
    rw [← hp]
    exact eval_mem_of_diagonal_system P (fun i => Nat.le_of_lt_succ (hdeg i)) x hs V hV p
  simpa only [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin] using
    finrank_le_of_span_eq_top (v := v) htop

end Optimlib.PolynomialCount
