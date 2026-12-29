/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Checks for the Jordan spectral calculus

The ambient multiplication operator can have eigenvalues absent from the
cyclic subspace. A scalar function must ignore these but not zero coefficients
in a complete expansion.
-/

set_option autoImplicit false

namespace Optimlib.Examples.JordanSpectral

section Cyclic

local notation "D" => WithLp 2 (ℝ × ℝ)
local notation "V" => WithLp 2 (ℝ × D)
local notation "J" => socJordanProduct_isJordanProduct D

noncomputable def u : V := WithLp.toLp 2 (0, WithLp.toLp 2 (1, 0))
noncomputable def v : V := WithLp.toLp 2 (0, WithLp.toLp 2 (0, 1))

theorem square_unit : socJordanProduct u u = socUnit D := by
  apply WithLp.ofLp_injective 2
  norm_num [u, socJordanProduct, socUnit, WithLp.prod_inner_apply, Real.inner_apply]

/-- Every positive even power, and the zeroth power, equals the unit. -/
theorem even_powers (n : ℕ) : (J).jordanPow u (2 * n) = socUnit D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, (J).jordanPow_add, ih, (J).unit_left,
      (J).jordanPow_succ u 1, (J).jordanPow_one, square_unit]

/-- The ambient operator has eigenvalue zero on the transverse axis. -/
theorem ambient_zero_eigenvalue : ((J).leftMul u).HasEigenvector 0 v := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · rw [IsJordanProduct.leftMul_apply, zero_smul]
    apply WithLp.ofLp_injective 2
    norm_num [u, v, socJordanProduct, WithLp.prod_inner_apply, Real.inner_apply]
  · intro hv
    have := congrArg (fun z : V => z.snd.snd) hv
    norm_num [v] at this

/-- Within the cyclic span, multiplication by `u` is an involution. -/
theorem cyclic_involution {w : V} (hw : w ∈ (J).jordanSpan u) :
    socJordanProduct u (socJordanProduct u w) = w := by
  have hu : u ∈ (J).jordanSpan u := by simpa using (J).jordanPow_mem u 1
  rw [← (J).assoc_of_mem_jordanSpan hu hu hw, square_unit, (J).unit_left]

/-- Associativity cannot be extended to the transverse direction. -/
theorem outside_cyclic_span : v ∉ (J).jordanSpan u ∧
    socJordanProduct (socJordanProduct u u) v ≠ socJordanProduct u (socJordanProduct u v) := by
  have hv : socJordanProduct u v = 0 := by
    simpa using Module.End.mem_eigenspace_iff.mp ambient_zero_eigenvalue.1
  have hne : socJordanProduct u (socJordanProduct u v) ≠ v := by
    rw [hv, (J).zero_right]
    exact ambient_zero_eigenvalue.2.symm
  exact ⟨fun h => hne (cyclic_involution h), by rw [square_unit, (J).unit_left]; exact hne.symm⟩

/-- The indicator of zero evaluates to zero, despite the ambient zero eigenvalue. -/
theorem no_zero_spectral_term :
    (J).spectralMap (fun t => if t = 0 then 1 else 0) u = 0 := by
  obtain ⟨n, c, a, hc, hu, _, hmem⟩ := (J).exists_spectralIdempotents_in_span u
  rw [(J).spectralMap_eq_sum _ hc hu]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hai : a i ≠ 0 := by
    intro heq
    have hzero : socJordanProduct u (c i) = 0 := by
      rw [(J).comm, hu, hc.prod_sum, heq, zero_smul]
    have := cyclic_involution (hmem i)
    rw [hzero, (J).zero_right] at this
    exact hc.ne_zero i this.symm
  simp [hai]

end Cyclic

section Systems

local notation "J" => socJordanProduct_isJordanProduct ℝ
local notation "C" => ![socFrameMin (1 : ℝ), socFrameMax (1 : ℝ)]

/-- A complete system consisting of a single, non-primitive idempotent. -/
theorem singleton_system : (J).SpectralIdempotents (fun _ : Unit => socUnit ℝ) := by
  refine ⟨fun _ => ?_, fun _ => (J).unit_right _, fun hij => (hij (Subsingleton.elim _ _)).elim,
    by simp⟩
  intro h0
  have := congrArg (fun z : WithLp 2 (ℝ × ℝ) => z.fst) h0
  norm_num [socUnit] at this

/-- The same unit also splits into two nonzero orthogonal idempotents. -/
theorem split_system : (J).SpectralIdempotents C := by
  have hw : ‖(1 : ℝ)‖ = 1 := norm_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have := congrArg (fun z : WithLp 2 (ℝ × ℝ) => z.fst) hi
    fin_cases i <;> norm_num [socFrameMin, socFrameMax] at this
  · intro i
    fin_cases i
    · exact socSquare_socFrameMin hw
    · exact socSquare_socFrameMax hw
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact socJordanProduct_socFrameMin_socFrameMax hw
    · rw [(J).comm]
      exact socJordanProduct_socFrameMin_socFrameMax hw
    · exact (hij rfl).elim
  · rw [Fin.sum_univ_two]
    exact socFrameMin_add_socFrameMax 1

/-- Repeating a scalar on the split system gives the same value as the singleton. -/
theorem split_evaluation (f : ℝ → ℝ) (t : ℝ) :
    (J).spectralMap f (t • socUnit ℝ) = f t • socUnit ℝ ∧
      f t • socUnit ℝ = ∑ i : Fin 2, f t • C i := by
  have ht : t • socUnit ℝ = ∑ _ : Unit, t • socUnit ℝ := by simp
  constructor
  · simpa using (J).spectralMap_eq_sum f (a := fun _ => t) singleton_system ht
  · have hsum : (∑ _ : Unit, t • socUnit ℝ) = ∑ i : Fin 2, t • C i := by
      rw [← ht, ← Finset.smul_sum, split_system.sum_eq]
    simpa using singleton_system.spectralSum_eq split_system
      (a := fun _ => t) (b := fun _ => t) hsum f

/-- Omitting zero coefficients loses the constant term: the empty sum fails here. -/
theorem incomplete_expansion_fails :
    (J).spectralMap (fun _ => 1) 0 ≠ ∑ _ : Fin 0, socUnit ℝ := by
  simpa using ((split_evaluation (fun _ => 1) 0).1.trans_ne (by
    simpa using singleton_system.ne_zero ()))

end Systems

section Empty

local notation "Z" => EuclideanSpace ℝ (Fin 0)

theorem zero_product : IsJordanProduct (fun _ _ : Z => (0 : Z)) 0 := by
  constructor <;> intros <;> first | exact Subsingleton.elim _ _ | simp

/-- In dimension zero the complete system is empty, even for `f 0 ≠ 0`. -/
theorem empty_spectral_map (f : ℝ → ℝ) : zero_product.spectralMap f 0 = 0 := by
  have hc : zero_product.SpectralIdempotents (fun _ : Fin 0 => (0 : Z)) :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun {i} => Fin.elim0 i, by simp⟩
  simpa using zero_product.spectralMap_eq_sum f (a := fun _ => 0) (x := 0) hc (by simp)

end Empty

end Optimlib.Examples.JordanSpectral

#print axioms Optimlib.IsJordanProduct.SpectralIdempotents
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.ne_zero
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.idem
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.orthogonal
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.sum_eq
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.prod_sum
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.prod_sum_sum
#print axioms Optimlib.IsJordanProduct.jordanPow
#print axioms Optimlib.IsJordanProduct.jordanPow_zero
#print axioms Optimlib.IsJordanProduct.jordanPow_one
#print axioms Optimlib.IsJordanProduct.jordanPow_succ
#print axioms Optimlib.IsJordanProduct.jordanPow_commute
#print axioms Optimlib.IsJordanProduct.jordanPow_add
#print axioms Optimlib.IsJordanProduct.jordanSpan
#print axioms Optimlib.IsJordanProduct.jordanPow_mem
#print axioms Optimlib.IsJordanProduct.jordanEval
#print axioms Optimlib.IsJordanProduct.jordanEval_mem
#print axioms Optimlib.IsJordanProduct.mem_jordanSpan_iff
#print axioms Optimlib.IsJordanProduct.jordanEval_prod
#print axioms Optimlib.IsJordanProduct.jordanEval_mul
#print axioms Optimlib.IsJordanProduct.prod_mem_jordanSpan
#print axioms Optimlib.IsJordanProduct.assoc_of_mem_jordanSpan
#print axioms Optimlib.IsJordanProduct.exists_spectralIdempotents_in_span
#print axioms Optimlib.IsJordanProduct.exists_spectralIdempotents
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.jordanEval_eq_sum
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.spectralSum_eq
#print axioms Optimlib.IsJordanProduct.spectralMap
#print axioms Optimlib.IsJordanProduct.spectralMap_eq_sum
#print axioms Optimlib.Examples.JordanSpectral.u
#print axioms Optimlib.Examples.JordanSpectral.v
#print axioms Optimlib.Examples.JordanSpectral.square_unit
#print axioms Optimlib.Examples.JordanSpectral.even_powers
#print axioms Optimlib.Examples.JordanSpectral.ambient_zero_eigenvalue
#print axioms Optimlib.Examples.JordanSpectral.cyclic_involution
#print axioms Optimlib.Examples.JordanSpectral.outside_cyclic_span
#print axioms Optimlib.Examples.JordanSpectral.no_zero_spectral_term
#print axioms Optimlib.Examples.JordanSpectral.singleton_system
#print axioms Optimlib.Examples.JordanSpectral.split_system
#print axioms Optimlib.Examples.JordanSpectral.split_evaluation
#print axioms Optimlib.Examples.JordanSpectral.incomplete_expansion_fails
#print axioms Optimlib.Examples.JordanSpectral.zero_product
#print axioms Optimlib.Examples.JordanSpectral.empty_spectral_map
