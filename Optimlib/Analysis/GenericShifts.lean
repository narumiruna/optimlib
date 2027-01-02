module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Analysis.Real.Cardinality
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Etale.Field
import Mathlib.SetTheory.Cardinal.Subfield

@[expose] public section

set_option autoImplicit false

open Cardinal MvPolynomial TrivSqZeroExt

namespace Optimlib.PolynomialCount

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem basis_smooth {F : Subfield ℝ} {ι : Type} {x : ι → ℝ}
    (hx : IsTranscendenceBasis F x) :
    Algebra.FormallySmooth (Algebra.adjoin F (Set.range x)) ℝ := by
  let E := IntermediateField.adjoin F (Set.range x)
  have : Algebra.IsAlgebraic E ℝ := hx.isAlgebraic_field
  have : Algebra.FormallyEtale E ℝ := .of_isSeparable E ℝ
  have : Algebra.FormallySmooth (Algebra.adjoin F (Set.range x)) E :=
    .of_isLocalization (nonZeroDivisors _)
  exact .comp _ E _

private theorem lift_derivation {A : Type} [CommRing A] [Algebra A ℝ]
    [Algebra.FormallySmooth A ℝ] (f : A →+* DualNumber ℝ)
    (hf : ∀ a, (f a).fst = algebraMap A ℝ a) :
    ∃ D : Derivation ℚ ℝ ℝ, ∀ a, D (algebraMap A ℝ a) = (f a).snd := by
  let := f.toAlgebra
  let π : DualNumber ℝ →ₐ[A] ℝ := { (fstHom ℝ ℝ ℝ).toRingHom with commutes' := hf }
  have hp : Function.Surjective π := fun x => ⟨⟨x, 0⟩, rfl⟩
  have hk : IsNilpotent π.ker := ⟨2, kerIdeal_sq ℝ ℝ⟩
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A ℝ) π hp hk
  have hg (x : ℝ) : (g x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A ℝ) π hp hk x
  let d := (sndHom ℝ ℝ).toAddMonoidHom.comp g.toRingHom.toAddMonoidHom
  refine ⟨Derivation.mk' d.toRatLinearMap ?_, fun a => congrArg snd (g.commutes a)⟩
  intro x y
  change (g (x * y)).snd = x * (g y).snd + y * (g x).snd
  rw [map_mul, DualNumber.snd_mul, hg, hg, mul_comm _ y]

/-- Tang and Lim, SmoothedSDP.Roots.prescribe_derivation,
TTYmath/SDPFeasibility_Lean@0c41fec, SmoothedSDP/Derive.lean:68. -/
private theorem basis_derivation {F : Subfield ℝ} {ι : Type} {x : ι → ℝ}
    (hx : IsTranscendenceBasis F x) (v : ι → ℝ) :
    ∃ D : Derivation ℚ ℝ ℝ, (∀ a : F, D a = 0) ∧ ∀ i, D (x i) = v i := by
  let A := Algebra.adjoin F (Set.range x)
  have : Algebra.FormallySmooth A ℝ := basis_smooth hx
  let y : ι → DualNumber ℝ := fun i => ⟨x i, v i⟩
  let f : A →ₐ[F] DualNumber ℝ := (aeval y).comp hx.1.repr
  have hf (a : A) : (f a).fst = algebraMap A ℝ a :=
    (comp_aeval_apply y (fstHom F ℝ ℝ) (hx.1.repr a)).trans (hx.1.aeval_repr a)
  obtain ⟨D, hD⟩ := lift_derivation f.toRingHom hf
  refine ⟨D, ?_, ?_⟩
  · intro a
    change D (algebraMap A ℝ (algebraMap F A a)) = 0
    rw [hD, AlgHom.coe_toRingHom, f.commutes]
    rfl
  · intro i
    rw [← aeval_X (R := F) x i, ← hx.1.algebraMap_aevalEquiv, hD]
    change (aeval y (hx.1.aevalEquiv.symm (hx.1.aevalEquiv (X i)))).snd = v i
    rw [AlgEquiv.symm_apply_apply, aeval_X]
    rfl

private theorem basis_uncountable {F : Subfield ℝ} (hF : #F ≤ ℵ₀) {ι : Type} {x : ι → ℝ}
    (hx : IsTranscendenceBasis F x) : ℵ₀ < #ι := by
  have := hx.isAlgebraic_field
  refine lt_of_not_ge fun h => (aleph0_lt_mk (α := ℝ)).not_ge ?_
  apply (Algebra.IsAlgebraic.cardinalMk_le_max (IntermediateField.adjoin F (Set.range x)) ℝ).trans
  refine max_le ((IntermediateField.cardinalMk_adjoin_le F _).trans ?_) le_rfl
  exact max_le (max_le hF (mk_range_le.trans h)) le_rfl

/-- Tang and Lim, SmoothedSDP.Roots.generic_unit,
TTYmath/SDPFeasibility_Lean@0c41fec, SmoothedSDP/Generic.lean:59. -/
theorem exists_generic_shifts {α : Type} [Fintype α] (S : Finset ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : α → ℝ, (∀ i, 0 < b i ∧ b i < ε) ∧ ∀ v : α → ℝ,
      ∃ D : Derivation ℚ ℝ ℝ, (∀ x ∈ S, D x = 0) ∧ ∀ i, D (b i) = v i := by
  let F := Subfield.closure (S : Set ℝ)
  have hF : #F ≤ ℵ₀ := (Subfield.cardinalMk_closure_le_max _).trans (max_le mk_le_aleph0 le_rfl)
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' F ℝ
  obtain ⟨e⟩ : Nonempty (α ↪ ι) := mk_le_aleph0.trans (basis_uncountable hF hx).le
  choose q hq hq' using fun i => exists_rat_btwn (sub_lt_self (x (e i)) hε)
  refine ⟨fun i => x (e i) - q i, fun i => ⟨sub_pos.mpr (hq' i), sub_lt_comm.mp (hq i)⟩, ?_⟩
  intro v
  obtain ⟨D, hD, hv⟩ := basis_derivation hx (Function.extend e v 0)
  refine ⟨D, fun a ha => hD ⟨a, Subfield.subset_closure ha⟩, ?_⟩
  intro i
  have hzero : D (q i : ℝ) = 0 := D.map_algebraMap (q i)
  rw [map_sub, hzero, sub_zero, hv, e.injective.extend_apply]

end Optimlib.PolynomialCount
