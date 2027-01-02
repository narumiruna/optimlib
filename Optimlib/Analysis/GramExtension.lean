module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped InnerProductSpace

namespace Optimlib

universe z

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β : Type*} {γ : Type z}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

theorem gram_det_append (u : α → E) (x : E) :
    (gram ℝ (Sum.elim u (fun _ : Unit => x))).det =
      (gram ℝ u).det * Metric.infDist x (Submodule.span ℝ (Set.range u) : Set E) ^ 2 := by
  let U := Submodule.span ℝ (Set.range u)
  have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (U.starProjection_apply_mem x)
  let v := Sum.elim u (fun _ : Unit => x)
  let A := gram ℝ v
  let k := Sum.elim (-c) (fun _ : Unit => (1 : ℝ))
  have hrow (j : α ⊕ Unit) : (∑ i, k i • A i) j = ⟪x - U.starProjection x, v j⟫_ℝ := by
    rw [← hc, inner_sub_left, sum_inner]
    simp [Fintype.sum_sum_type, Finset.sum_apply, A, k, v, real_inner_smul_left,
      sub_eq_add_neg, add_comm]
  have hblock : A.updateRow (.inr ()) (∑ i, k i • A i) =
      fromBlocks (gram ℝ u) (of fun i _ => ⟪u i, x⟫_ℝ) 0
        (of fun _ _ => Metric.infDist x (U : Set E) ^ 2) := by
    ext i j
    rcases i with i | ⟨⟩
    · rw [updateRow_ne (by simp)]
      cases j <;> rfl
    rw [updateRow_self, hrow]
    rcases j with j | ⟨⟩
    · exact Submodule.starProjection_inner_eq_zero x (u j)
        (show u j ∈ U from Submodule.subset_span (Set.mem_range_self j))
    · change ⟪x - U.starProjection x, x⟫_ℝ = Metric.infDist x (U : Set E) ^ 2
      rw [← U.dist_starProjection_eq_infDist, dist_eq_norm, ← real_inner_self_eq_norm_sq,
        inner_sub_right, Submodule.starProjection_inner_eq_zero x _ (U.starProjection_apply_mem x),
        sub_zero]
  have hdet := det_updateRow_sum A (.inr ()) k
  rw [hblock, det_fromBlocks_zero₂₁, det_unique (n := Unit), of_apply,
    show k (.inr ()) = 1 from rfl, one_smul] at hdet
  exact hdet.symm

private theorem gram_det_sum_empty [IsEmpty γ] (u : α → E) (w : γ → E) :
    (gram ℝ (Sum.elim u w)).det = (gram ℝ u).det := by
  rw [← det_submatrix_equiv_self (Equiv.sumEmpty α γ).symm]
  rfl

private theorem gram_det_sum_split (u : α → E) (w : γ → E) (e : β ⊕ Unit ≃ γ) :
    (gram ℝ (Sum.elim u w)).det =
      (gram ℝ (Sum.elim (Sum.elim u (fun i => w (e (.inl i))))
        (fun _ : Unit => w (e (.inr ()))))).det := by
  let f := (Equiv.sumAssoc α β Unit).trans (Equiv.sumCongr (Equiv.refl α) e)
  rw [← det_submatrix_equiv_self f, submatrix_gram]
  congr 2
  funext i
  rcases i with (i | i) | ⟨⟩ <;> rfl

theorem gram_det_extension_le (u : α → E) (v : β → E) (w : γ → E)
    (hle : Submodule.span ℝ (Set.range u) ≤ Submodule.span ℝ (Set.range v)) :
    (gram ℝ u).det * (gram ℝ (Sum.elim v w)).det ≤
      (gram ℝ v).det * (gram ℝ (Sum.elim u w)).det := by
  induction hn : Fintype.card γ generalizing γ with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [gram_det_sum_empty, gram_det_sum_empty, mul_comm]
  | succ n ih =>
    let δ := ULift.{z} (Fin n)
    have hδ : Fintype.card δ = n := by simp [δ]
    let e : δ ⊕ Unit ≃ γ := Fintype.equivOfCardEq (by simp [hδ, hn])
    let w' := fun i => w (e (.inl i))
    have hs : Submodule.span ℝ (Set.range (Sum.elim u w')) ≤
        Submodule.span ℝ (Set.range (Sum.elim v w')) := by
      rw [Set.Sum.elim_range, Set.Sum.elim_range, Submodule.span_union, Submodule.span_union]
      exact sup_le_sup_right hle _
    rw [gram_det_sum_split v w e, gram_det_sum_split u w e, gram_det_append, gram_det_append,
      ← mul_assoc, ← mul_assoc]
    refine mul_le_mul (ih w' hδ) (pow_le_pow_left₀ Metric.infDist_nonneg ?_ 2) (sq_nonneg _)
      (mul_nonneg (posSemidef_gram ℝ v).det_nonneg (posSemidef_gram ℝ _).det_nonneg)
    exact Metric.infDist_le_infDist_of_subset hs ⟨0, Submodule.zero_mem _⟩

end Optimlib
