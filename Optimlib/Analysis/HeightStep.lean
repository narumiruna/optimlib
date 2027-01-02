module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Optimlib.Analysis.RationalSubspace
import Optimlib.Analysis.GramExtension
import Optimlib.Analysis.HeightRange
import Optimlib.Analysis.IntegerBasisExtension

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Matrix Module

private theorem det_gram_basis {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {E : Submodule ℝ (ι → ℝ)} (b : Basis α ℤ (integerLattice E)) :
    (gram ℝ ((EuclideanSpace.equiv ι ℝ).symm.toLinearMap ∘
      fun i => integerPoint (b i).val)).det = height E ^ 2 := by
  rw [height_sq b, cast_gramDet, gram_eq_conjTranspose_mul (EuclideanSpace.basisFun ι ℝ),
    conjTranspose_eq_transpose_of_trivial]
  rfl

theorem exists_transverse {ι : Type*} [Fintype ι] {E F : Submodule ℝ (ι → ℝ)}
    (hE : IsRational E) (hF : IsRational F) (hle : F ≤ E)
    (hr : finrank ℝ F + 1 = finrank ℝ E) :
    ∃ z : ι → ℤ, integerPoint z ∈ E ∧ integerPoint z ∉ F ∧
      ∃ y ∈ F, ‖WithLp.toLp 2 (integerPoint z - y)‖ = height E / height F := by
  let b := finBasis ℤ (integerLattice F)
  obtain ⟨k, c, hc⟩ := exists_basis_extension hle b
  have hk := finrank_eq_card_basis c
  rw [hE.finrank_integerLattice, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    hF.finrank_integerLattice, ← hr] at hk
  obtain rfl := Nat.add_left_cancel hk
  let d := c.reindex (Equiv.sumCongr (Equiv.refl _) finOneEquiv)
  let z := (d (Sum.inr ())).val
  let f := (EuclideanSpace.equiv ι ℝ).symm.toLinearMap
  have hd : f ∘ (fun i => integerPoint (d i).val) =
      Sum.elim (f ∘ fun i => integerPoint (b i).val) (fun _ : Unit => f (integerPoint z)) := by
    funext i
    rcases i with i | ⟨⟩
    · simp [d, hc]
    · rfl
  have hg := det_gram_basis d
  rw [hd, gram_det_append, det_gram_basis b, Set.range_comp, ← Submodule.map_span,
    hF.span_basis b] at hg
  have h₁ := zero_lt_one.trans_le (one_le_height F)
  have hp := div_pos (zero_lt_one.trans_le (one_le_height E)) h₁
  have hv : PenalizedMinimizer.distance (WithLp.toLp 2 (integerPoint z)) F =
      height E / height F := by
    apply (sq_eq_sq₀ Metric.infDist_nonneg hp.le).mp
    rw [div_pow, eq_div_iff (pow_ne_zero 2 h₁.ne'), mul_comm]
    exact hg
  obtain ⟨y, hy, h⟩ := HeightRange.approximates_iff_distance_le.mpr hv.le
  refine ⟨z, mem_integerLattice.mp (d (Sum.inr ())).property, ?_, y, hy, h.antisymm ?_⟩
  · intro hz
    exact hp.ne' (hv.symm.trans (Metric.infDist_zero_of_mem ⟨_, hz, rfl⟩))
  · exact hv.ge.trans (HeightRange.approximates_iff_distance_le.mp ⟨y, hy, le_rfl⟩)

end Optimlib.RationalSubspace
