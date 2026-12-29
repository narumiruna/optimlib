/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.SpectralIdempotents
public import Optimlib.Analysis.Jordan.SpectralPowers
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Spectral decomposition in a Euclidean Jordan algebra

Only the restriction of `L(x)` to the span of the powers of `x` determines the
Jordan spectrum. Lagrange interpolation on its distinct eigenvalues gives a
complete system of idempotents, without any primitivity assumption. Interpolating
on the union of two sets of coefficients proves independence of the system.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial

namespace Optimlib.IsJordanProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {prod : E → E → E} {e : E} (h : IsJordanProduct prod e)

section Cyclic

variable [FiniteDimensional ℝ E]

/-- Polynomials have the same Jordan value precisely when their scalar values agree
on the distinct eigenvalues of `L(x)` restricted to the cyclic subspace. -/
private theorem exists_eval_nodes (x : E) :
    ∃ (n : ℕ) (a : Fin n → ℝ), Function.Injective a ∧
      ∀ p q : ℝ[X], h.jordanEval x p = h.jordanEval x q ↔ ∀ i, p.eval (a i) = q.eval (a i) := by
  have hx : x ∈ h.jordanSpan x := by simpa using h.jordanPow_mem x 1
  have hinv (y : E) (hy : y ∈ h.jordanSpan x) : h.leftMul x y ∈ h.jordanSpan x :=
    h.prod_mem_jordanSpan hx hy
  have hs := (h.leftMul_isSymmetric x).restrict_invariant hinv
  let n := Module.finrank ℝ (h.jordanSpan x)
  let b := hs.eigenvectorBasis (n := n) rfl
  let μ := hs.eigenvalues (n := n) rfl
  have hev (i : Fin n) : h.leftMul x (b i : E) = μ i • (b i : E) := by
    exact congrArg (fun z : h.jordanSpan x => (z : E)) (hs.apply_eigenvectorBasis rfl i)
  let s := Finset.univ.image μ
  let a := s.orderEmbOfFin rfl
  have hrange : Set.range a = Set.range μ := by
    rw [Finset.range_orderEmbOfFin, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine ⟨s.card, a, a.injective, fun p q => ?_⟩
  rw [← Set.forall_mem_range (f := a) (p := fun t => p.eval t = q.eval t), hrange,
    Set.forall_mem_range]
  constructor
  · intro hpq i
    have hne : (b i : E) ≠ 0 := fun hz =>
      (hs.hasEigenvector_eigenvectorBasis rfl i).2 (Submodule.coe_eq_zero.mp hz)
    apply smul_left_injective ℝ hne
    exact calc
      p.eval (μ i) • (b i : E) = prod (h.jordanEval x p) (b i) := by
        rw [h.jordanEval_prod p (b i).property, Module.End.aeval_apply_of_mem_apply_eq_smul (hev i)]
      _ = prod (h.jordanEval x q) (b i) := by rw [hpq]
      _ = q.eval (μ i) • (b i : E) := by
        rw [h.jordanEval_prod q (b i).property, Module.End.aeval_apply_of_mem_apply_eq_smul (hev i)]
  · intro hpq
    have heq (z : h.jordanSpan x) :
        aeval (h.leftMul x) p (z : E) = aeval (h.leftMul x) q (z : E) := by
      rw [← b.sum_repr z, Submodule.coe_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_smul, map_smul, map_smul,
        Module.End.aeval_apply_of_mem_apply_eq_smul (hev i),
        Module.End.aeval_apply_of_mem_apply_eq_smul (hev i), hpq]
    exact heq ⟨e, by simpa using h.jordanPow_mem x 0⟩

/-- The distinct Jordan eigenvalues give a decomposition by idempotents in the
span of the powers of `x`. An empty family is allowed in dimension zero. -/
theorem exists_spectralIdempotents_in_span (x : E) :
    ∃ (n : ℕ) (c : Fin n → E) (a : Fin n → ℝ), h.SpectralIdempotents c ∧
      x = ∑ i, a i • c i ∧ Function.Injective a ∧ ∀ i, c i ∈ h.jordanSpan x := by
  obtain ⟨n, a, ha, heq⟩ := h.exists_eval_nodes x
  let p := Lagrange.basis Finset.univ a
  let c := fun i => h.jordanEval x (p i)
  have hself (i : Fin n) : (p i).eval (a i) = 1 :=
    Lagrange.eval_basis_self ha.injOn (Finset.mem_univ i)
  have hother {i j : Fin n} (hij : i ≠ j) : (p i).eval (a j) = 0 :=
    Lagrange.eval_basis_of_ne hij (Finset.mem_univ j)
  have expand (q : ℝ[X]) : h.jordanEval x q = ∑ i, q.eval (a i) • c i := by
    let b := fun i => q.eval (a i)
    have hq : h.jordanEval x q = h.jordanEval x (Lagrange.interpolate Finset.univ a b) :=
      (heq _ _).mpr fun i => (Lagrange.eval_interpolate_at_node b ha.injOn (Finset.mem_univ i)).symm
    rw [hq, jordanEval, Lagrange.interpolate_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, mul_apply_eq_comp, Module.algebraMap_end_apply]
    rfl
  refine ⟨n, c, a, ⟨?_, ?_, ?_, ?_⟩, ?_, ha, fun i => h.jordanEval_mem x (p i)⟩
  · intro i hi
    have hz : h.jordanEval x (p i) = h.jordanEval x 0 := by
      change c i = _
      simp [hi, jordanEval]
    have := (heq _ _).mp hz i
    rw [hself, eval_zero] at this
    exact one_ne_zero this
  · intro i
    dsimp only [c]
    rw [← h.jordanEval_mul, heq]
    intro j
    by_cases hij : i = j
    · subst j
      rw [eval_mul, hself, one_mul]
    · rw [eval_mul, hother hij, zero_mul]
  · intro i j hij
    dsimp only [c]
    rw [← h.jordanEval_mul]
    have hz : (0 : E) = h.jordanEval x 0 := by simp [jordanEval]
    rw [hz, heq]
    intro k
    rw [eval_mul, eval_zero]
    by_cases hik : i = k
    · subst k
      rw [hother hij.symm, mul_zero]
    · rw [hother hik, zero_mul]
  · simpa [jordanEval] using (expand 1).symm
  · simpa [jordanEval, h.unit_right] using expand X

/-- Every element is a real linear combination of a complete system of
orthogonal idempotents. The members need not be primitive. -/
theorem exists_spectralIdempotents (x : E) :
    ∃ (n : ℕ) (c : Fin n → E) (a : Fin n → ℝ), h.SpectralIdempotents c ∧ x = ∑ i, a i • c i := by
  obtain ⟨n, c, a, hc, hx, _⟩ := h.exists_spectralIdempotents_in_span x
  exact ⟨n, c, a, hc, hx⟩

end Cyclic

section Evaluation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ι → E} {a : ι → ℝ}
  {d : κ → E} {b : κ → ℝ} {x : E}

/-- Polynomial evaluation in any complete system, including one with repeated coefficients. -/
theorem SpectralIdempotents.jordanEval_eq_sum {h : IsJordanProduct prod e}
    (hc : h.SpectralIdempotents c) (hx : x = ∑ i, a i • c i) (p : ℝ[X]) :
    h.jordanEval x p = ∑ i, p.eval (a i) • c i := by
  have hev (i : ι) : h.leftMul x (c i) = a i • c i := by
    rw [leftMul_apply, h.comm, hx, hc.prod_sum]
  refine (congrArg (aeval (h.leftMul x) p) hc.sum_eq.symm).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => Module.End.aeval_apply_of_mem_apply_eq_smul (hev i)

/-- Interpolation on the union of the two spectra proves agreement for every
scalar function. The two systems may have different index types and sizes. -/
theorem SpectralIdempotents.spectralSum_eq {h : IsJordanProduct prod e}
    (hc : h.SpectralIdempotents c) (hd : h.SpectralIdempotents d)
    (hx : ∑ i, a i • c i = ∑ j, b j • d j) (f : ℝ → ℝ) :
    ∑ i, f (a i) • c i = ∑ j, f (b j) • d j := by
  let s := Finset.univ.image a ∪ Finset.univ.image b
  let p := Lagrange.interpolate s id f
  have hval (t : ℝ) (ht : t ∈ s) : p.eval t = f t :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have ha (i : ι) : p.eval (a i) = f (a i) :=
    hval _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hb (j : κ) : p.eval (b j) = f (b j) :=
    hval _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  simpa only [ha, hb] using
    (hc.jordanEval_eq_sum (a := a) rfl p).symm.trans (hd.jordanEval_eq_sum hx p)

variable [FiniteDimensional ℝ E]

/-- Apply a scalar function to the Jordan eigenvalues of `x`. -/
noncomputable def spectralMap (f : ℝ → ℝ) (x : E) : E :=
  let H := (h.exists_spectralIdempotents x).choose_spec
  ∑ i, f (H.choose_spec.choose i) • H.choose i

/-- Compute `spectralMap` in any complete system representing `x`. -/
theorem spectralMap_eq_sum (f : ℝ → ℝ) (hc : h.SpectralIdempotents c)
    (hx : x = ∑ i, a i • c i) : h.spectralMap f x = ∑ i, f (a i) • c i := by
  have H := (h.exists_spectralIdempotents x).choose_spec.choose_spec.choose_spec
  exact H.1.spectralSum_eq hc (H.2.symm.trans hx) f

end Evaluation

end Optimlib.IsJordanProduct
