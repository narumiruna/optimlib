module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Optimlib.Analysis.RationalSubspace

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Module

variable {ι κ : Type*} [Fintype κ] {E : Submodule ℝ (ι → ℝ)}
variable (b : Basis κ ℤ (integerLattice E)) (p : κ → ι) (q : κ → ℤ)

/-- Tang and Lim, arXiv:2612.27844, Lemma 9, (123). -/
def IsLabel : Prop :=
  ∃ t : κ → ℝ, (∀ j, |t j| ≤ 1) ∧ ∀ i, (q i : ℝ) = ∑ j, t j * integerPoint (b i).val (p j)

noncomputable def labelForm : (ι → ℝ) →ₗ[ℝ] ℝ := by
  classical
  exact if h : IsLabel b p q then ∑ j, h.choose j • LinearMap.proj (p j) else 0

variable {b p q}

private theorem IsLabel.apply_eq (h : IsLabel b p q) (x : ι → ℝ) :
    labelForm b p q x = ∑ j, h.choose j * x (p j) := by
  simp only [labelForm, dite_eq_left h, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]

theorem IsLabel.basis_apply (h : IsLabel b p q) (i : κ) :
    labelForm b p q (integerPoint (b i).val) = (q i : ℝ) :=
  (h.apply_eq _).trans (h.choose_spec.2 i).symm

theorem IsLabel.apply_sum (h : IsLabel b p q) (θ : κ → ℝ) :
    labelForm b p q (∑ i, θ i • integerPoint (b i).val) = ∑ i, θ i * (q i : ℝ) := by
  simp only [map_sum, map_smul, h.basis_apply, smul_eq_mul]

theorem IsLabel.integral (h : IsLabel b p q) (z : ι → ℤ) (hz : integerPoint z ∈ E) :
    ∃ j : ℤ, labelForm b p q (integerPoint z) = (j : ℝ) := by
  let v : integerLattice E := ⟨z, mem_integerLattice.mpr hz⟩
  let f := ((Int.castAddHom ℝ).toIntLinearMap.compLeft ι).comp (integerLattice E).subtype
  have hv : ∑ i, (b.repr v i : ℝ) • integerPoint (b i).val = integerPoint z := by
    simpa only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul] using! congrArg f (b.sum_repr v)
  refine ⟨∑ i, b.repr v i * q i, ?_⟩
  rw [← hv, h.apply_sum]
  simp only [Int.cast_sum, Int.cast_mul]

theorem IsLabel.bound [Fintype ι] (h : IsLabel b p q) (x : ι → ℝ) :
    |labelForm b p q x| ≤ (Fintype.card κ : ℝ) * ‖WithLp.toLp 2 x‖ := by
  rw [h.apply_eq, ← nsmul_eq_mul, ← Finset.card_univ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (h.choose_spec.1 j)).trans ?_
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (WithLp.toLp 2 x) (p j)

theorem IsLabel.eq_of_eqOn (h : IsLabel b p q) {q' : κ → ℤ} (h' : IsLabel b p q')
    (he : Set.EqOn (labelForm b p q) (labelForm b p q') (E : Set (ι → ℝ))) : q = q' := by
  funext i
  have hi := he (mem_integerLattice.mp (b i).property)
  rwa [h.basis_apply, h'.basis_apply, Int.cast_inj] at hi

end Optimlib.RationalSubspace
