/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.Operators
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section

set_option autoImplicit false

open Polynomial

namespace Optimlib.IsJordanProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {prod : E → E → E} {e : E} (h : IsJordanProduct prod e)

noncomputable def jordanPow (x : E) (n : ℕ) : E := (h.leftMul x ^ n) e

@[simp] theorem jordanPow_zero (x : E) : h.jordanPow x 0 = e := by
  rw [jordanPow, pow_zero, one_apply_eq_self]

@[simp] theorem jordanPow_one (x : E) : h.jordanPow x 1 = x := by
  rw [jordanPow, pow_one, leftMul_apply, h.unit_right]

theorem jordanPow_succ (x : E) (n : ℕ) :
    h.jordanPow x (n + 1) = prod x (h.jordanPow x n) := by
  rw [jordanPow, pow_succ', mul_apply_eq_comp, leftMul_apply, jordanPow]

private theorem commutator_step (x : E) (n : ℕ)
    (ih : ∀ i j : ℕ, i + j = n → h.jordanPow x n = prod (h.jordanPow x i) (h.jordanPow x j))
    (i j : ℕ) (hij : i + j = n + 1) :
    ⁅h.leftMul (h.jordanPow x i), h.leftMul (h.jordanPow x j)⁆ = 0 := by
  let A := ⁅h.leftMul x, h.leftMul (h.jordanPow x n)⁆
  have multiple (k l : ℕ) (hkl : k + l = n + 1) :
      ⁅h.leftMul (h.jordanPow x k), h.leftMul (h.jordanPow x l)⁆ = k • A := by
    induction k generalizing l with
    | zero => simp [h.leftMul_unit, LieRing.of_associative_ring_bracket]
    | succ k hk =>
      have hc := h.cyclic_commutator x (h.jordanPow x k) (h.jordanPow x l)
      rw [← ih k l (by omega), h.comm _ x, ← h.jordanPow_succ, ← h.jordanPow_succ,
        hk (l + 1) (by omega), add_eq_zero_iff_eq_neg] at hc
      rw [succ_nsmul, add_comm _ A, hc]
      rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket, neg_sub]
  have hz := multiple (n + 1) 0 rfl
  rw [jordanPow_zero, leftMul_unit, LieRing.of_associative_ring_bracket, mul_one, one_mul,
    sub_self, ← Nat.cast_smul_eq_nsmul ℝ] at hz
  have hA := (smul_eq_zero.mp hz.symm).resolve_left (by positivity)
  rw [multiple i j hij, hA, smul_zero]

private theorem jordanPow_induction (x : E) (n : ℕ) (i j : ℕ) (hij : i + j ≤ n) :
    ⁅h.leftMul (h.jordanPow x i), h.leftMul (h.jordanPow x j)⁆ = 0 ∧
    h.jordanPow x (i + j) = prod (h.jordanPow x i) (h.jordanPow x j) := by
  induction n generalizing i j with
  | zero =>
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simp [h.unit_right, LieRing.of_associative_ring_bracket]
  | succ n ih =>
    have comm (k l : ℕ) (hkl : k + l ≤ n + 1) :
        ⁅h.leftMul (h.jordanPow x k), h.leftMul (h.jordanPow x l)⁆ = 0 := by
      rcases hkl.eq_or_lt with hkl | hkl
      · apply h.commutator_step x n _ k l hkl
        intro a b hab
        rw [← hab]
        exact (ih a b hab.le).2
      · exact (ih k l (by omega)).1
    refine ⟨comm i j hij, ?_⟩
    cases j with
    | zero => simp [h.unit_right]
    | succ j =>
      have hc := comm i 1 (by omega)
      rw [jordanPow_one, LieRing.of_associative_ring_bracket, sub_eq_zero] at hc
      rw [← Nat.add_assoc, h.jordanPow_succ, (ih i j (by omega)).2, h.jordanPow_succ]
      exact LinearMap.congr_fun hc.symm (h.jordanPow x j)

theorem jordanPow_commute (x : E) (m n : ℕ) :
    Commute (h.leftMul (h.jordanPow x m)) (h.leftMul (h.jordanPow x n)) := by
  have hc := (h.jordanPow_induction x (m + n) m n le_rfl).1
  rwa [LieRing.of_associative_ring_bracket, sub_eq_zero] at hc

theorem jordanPow_add (x : E) (m n : ℕ) :
    h.jordanPow x (m + n) = prod (h.jordanPow x m) (h.jordanPow x n) :=
  (h.jordanPow_induction x (m + n) m n le_rfl).2

noncomputable def jordanSpan (x : E) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (h.jordanPow x))

theorem jordanPow_mem (x : E) (n : ℕ) : h.jordanPow x n ∈ h.jordanSpan x :=
  Submodule.subset_span (Set.mem_range_self n)

noncomputable def jordanEval (x : E) (p : ℝ[X]) : E := aeval (h.leftMul x) p e

theorem jordanEval_mem (x : E) (p : ℝ[X]) : h.jordanEval x p ∈ h.jordanSpan x := by
  unfold jordanEval
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact (h.jordanSpan x).add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
    exact (h.jordanSpan x).smul_mem a (h.jordanPow_mem x n)

theorem mem_jordanSpan_iff {x y : E} :
    y ∈ h.jordanSpan x ↔ ∃ p : ℝ[X], h.jordanEval x p = y := by
  refine ⟨fun hy => ?_, fun ⟨p, hp⟩ => hp ▸ h.jordanEval_mem x p⟩
  unfold jordanSpan at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := hy
    exact ⟨X ^ n, by rw [jordanEval, map_pow, aeval_X, jordanPow]⟩
  | zero => exact ⟨0, by simp [jordanEval]⟩
  | add _ _ _ _ hp hq =>
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨q, rfl⟩ := hq
    exact ⟨p + q, by simp [jordanEval]⟩
  | smul a _ _ hp =>
    obtain ⟨p, rfl⟩ := hp
    exact ⟨a • p, by simp [jordanEval]⟩

theorem jordanEval_prod {x y : E} (p : ℝ[X]) (hy : y ∈ h.jordanSpan x) :
    prod (h.jordanEval x p) y = aeval (h.leftMul x) p y := by
  unfold jordanEval
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, h.add_left, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, mul_apply_eq_comp,
      Module.algebraMap_end_apply, h.smul_left]
    congr 1
    unfold jordanSpan at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, rfl⟩ := hy
      rw [← jordanPow, ← h.jordanPow_add, jordanPow, pow_add, mul_apply_eq_comp, jordanPow]
    | zero => rw [h.zero_right, map_zero]
    | add _ _ _ _ ha hb => rw [h.add_right, ha, hb, map_add]
    | smul _ _ _ ha => rw [h.smul_right, ha, map_smul]

theorem jordanEval_mul (x : E) (p q : ℝ[X]) :
    h.jordanEval x (p * q) = prod (h.jordanEval x p) (h.jordanEval x q) := by
  rw [h.jordanEval_prod p (h.jordanEval_mem x q), jordanEval, map_mul, mul_apply_eq_comp]
  rfl

theorem prod_mem_jordanSpan {x y z : E} (hy : y ∈ h.jordanSpan x) (hz : z ∈ h.jordanSpan x) :
    prod y z ∈ h.jordanSpan x := by
  obtain ⟨p, rfl⟩ := h.mem_jordanSpan_iff.mp hy
  obtain ⟨q, rfl⟩ := h.mem_jordanSpan_iff.mp hz
  rw [← h.jordanEval_mul]
  exact h.jordanEval_mem x _

theorem assoc_of_mem_jordanSpan {x u v w : E} (hu : u ∈ h.jordanSpan x)
    (hv : v ∈ h.jordanSpan x) (hw : w ∈ h.jordanSpan x) :
    prod (prod u v) w = prod u (prod v w) := by
  obtain ⟨p, rfl⟩ := h.mem_jordanSpan_iff.mp hu
  obtain ⟨q, rfl⟩ := h.mem_jordanSpan_iff.mp hv
  obtain ⟨r, rfl⟩ := h.mem_jordanSpan_iff.mp hw
  simp only [← h.jordanEval_mul, mul_assoc]

end Optimlib.IsJordanProduct
