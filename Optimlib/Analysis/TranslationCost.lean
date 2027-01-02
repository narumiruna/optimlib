module

public import Optimlib.Analysis.TranslationProjection
public import Optimlib.Analysis.TranslationClass
import Optimlib.Analysis.ApproximationProfile
import Optimlib.Analysis.HeightRange
import Optimlib.Analysis.HeightGram
import Optimlib.Analysis.GramExtension
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open RationalSubspace Matrix Module PenalizedMinimizer Real

variable {ι : Type*} [Fintype ι]

def Stable (w : ℝ) (E : Submodule ℝ (ι → ℝ)) : Prop :=
  ∀ F, E ≤ F → IsRational F → cost w E ≤ cost w F

/-- Tang and Lim, arXiv:2612.27844, §4.1, before (23). -/
theorem exists_stable {w : ℝ} (hw : 1 < w) {E : Submodule ℝ (ι → ℝ)} (hE : IsRational E) :
    ∃ F, E ≤ F ∧ IsRational F ∧ cost w F ≤ cost w E ∧ Stable w F := by
  let S := {F | IsRational F ∧ cost w F ≤ cost w E ∧ E ≤ F}
  have hfin : S.Finite := (ApproximationProfile.finite_cost_le hw (cost w E)).subset
    fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨F, ⟨hF, hc, hle⟩, hmin⟩ := Set.exists_min_image S (cost w) hfin ⟨E, hE, le_rfl, le_rfl⟩
  refine ⟨F, hle, hF, hc, ?_⟩
  intro U hFU hU
  rcases le_total (cost w U) (cost w E) with h | h
  · exact hmin U ⟨hU, h, hle.trans hFU⟩
  · exact hc.trans h

variable {E : Submodule ℝ (ι → ℝ)} {W : ℝ}

private theorem gram_eq {α : Type*} [Fintype α] [DecidableEq α] (b : α → ι → ℤ) :
    (gram ℝ ((EuclideanSpace.equiv ι ℝ).symm.toLinearMap ∘ integerPoint ∘ b)).det =
      ((columnGram b).det : ℝ) := by
  have h : gram ℝ ((EuclideanSpace.equiv ι ℝ).symm.toLinearMap ∘ integerPoint ∘ b) =
      (columnGram b).map (Int.castRingHom ℝ) := by
    ext i j
    simp [gram_apply, PiLp.inner_apply, columnGram, Matrix.mul_apply, integerPoint, mul_comm]
  rw [h, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Int.coe_castRingHom]

/-- Tang and Lim, arXiv:2612.27844, Appendix C.1, (105). -/
theorem height_add_direction (hE : IsRational E) {z : ι → ℤ} (hz : integerPoint z ∉ E) :
    IsRational (E ⊔ Submodule.span ℝ {integerPoint z}) ∧
    height (E ⊔ Submodule.span ℝ {integerPoint z}) ≤
      height E * ‖residual E (WithLp.toLp 2 (integerPoint z))‖ := by
  let b := finBasis ℤ (integerLattice E)
  let u := fun i => (b i).val
  let v := Sum.elim u (fun _ : Unit => z)
  have hs : Submodule.span ℝ (Set.range (integerPoint ∘ u)) = E := hE.span_basis b
  have hv : Submodule.span ℝ (Set.range (integerPoint ∘ v)) =
      E ⊔ Submodule.span ℝ {integerPoint z} := by
    rw [show integerPoint ∘ v = Sum.elim (integerPoint ∘ u) (fun _ => integerPoint z)
      from Sum.comp_elim .., Set.Sum.elim_range, Submodule.span_union, hs, Set.range_const]
  have hcard : Fintype.card (Fin (finrank ℤ (integerLattice E)) ⊕ Unit) =
      finrank ℝ ↥(E ⊔ Submodule.span ℝ {integerPoint z}) := by
    rw [Submodule.finrank_sup_span_singleton hz, Fintype.card_sum, Fintype.card_fin,
      hE.finrank_integerLattice, Fintype.card_unit]
  have hd := height_sq_le_det_columnGram v hv hcard
  let f := (EuclideanSpace.equiv ι ℝ).symm.toLinearMap
  have hsplit : f ∘ integerPoint ∘ v =
      Sum.elim (f ∘ integerPoint ∘ u) (fun _ : Unit => f (integerPoint z)) := by
    funext i
    cases i <;> rfl
  rw [← gram_eq, hsplit, gram_det_append, gram_eq, Set.range_comp, ← Submodule.map_span, hs] at hd
  refine ⟨isRational_of_span v hv, (sq_le_sq₀ (zero_le_one.trans (one_le_height _))
    (mul_nonneg (zero_le_one.trans (one_le_height _)) (norm_nonneg _))).mp ?_⟩
  rw [mul_pow, norm_residual, height_sq b]
  exact hd

theorem cost_add_direction (hW : 1 < W) (hE : IsRational E) {z : ι → ℤ} (hz : integerPoint z ∉ E) :
    cost W (E ⊔ Submodule.span ℝ {integerPoint z}) ≤ cost W E +
      logb W ‖residual E (WithLp.toLp 2 (integerPoint z))‖ + 0.03 := by
  have h₁ := zero_lt_one.trans_le (one_le_height (E ⊔ Submodule.span ℝ {integerPoint z}))
  have h₂ := zero_lt_one.trans_le (one_le_height E)
  have ht := (height_add_direction hE hz).2
  have hp := pos_of_mul_pos_right (h₁.trans_le ht) h₂.le
  have hl := logb_le_logb_of_le hW h₁ ht
  rw [logb_mul h₂.ne' hp.ne'] at hl
  rw [cost, cost, Submodule.finrank_sup_span_singleton hz, Nat.cast_add_one]
  linarith only [hl]

/-- Tang and Lim, arXiv:2612.27844, Appendix C.1, (106). -/
theorem Stable.projected_lower (h : Stable W E) (hW : 1 < W) (hE : IsRational E)
    {z : ι → ℤ} (hz : residual E (WithLp.toLp 2 (integerPoint z)) ≠ 0) :
    W ^ (-0.03 : ℝ) ≤ ‖residual E (WithLp.toLp 2 (integerPoint z))‖ := by
  have hn : integerPoint z ∉ E := by
    intro hc
    have hp := norm_pos_iff.mpr hz
    rw [norm_residual] at hp
    exact hp.ne' (Metric.infDist_zero_of_mem ⟨_, hc, rfl⟩)
  have hle := (h _ le_sup_left (height_add_direction hE hn).1).trans (cost_add_direction hW hE hn)
  apply (le_logb_iff_rpow_le hW (norm_pos_iff.mpr hz)).mp
  linarith only [hle]

/-- Tang and Lim, arXiv:2612.27844, (28), (106). -/
theorem Stable.center_separation (h : Stable W E) (hW : 1 < W) (hE : IsRational E)
    {z z' : ι → ℤ} {q : ℝ} (hq : 0 < q) {c c' : EuclideanSpace ℝ ι}
    (hc : q • c = residual E (WithLp.toLp 2 (integerPoint z)))
    (hc' : q • c' = residual E (WithLp.toLp 2 (integerPoint z'))) (hne : c ≠ c') :
    ((W ^ (1 / 100 : ℝ)) ^ (3 : ℕ))⁻¹ / q ≤ ‖c - c'‖ := by
  have he : q • (c - c') = residual E (WithLp.toLp 2 (integerPoint (z - z'))) := by
    have hz : integerPoint (z - z') = integerPoint z - integerPoint z' := by
      ext; simp [integerPoint]
    rw [smul_sub, hc, hc', hz, WithLp.toLp_sub, residual, residual, residual, map_sub]
  have hl := h.projected_lower hW hE (z := z - z')
    (he ▸ smul_ne_zero hq.ne' (sub_ne_zero.mpr hne))
  rw [← he, norm_smul, Real.norm_eq_abs, abs_of_pos hq, rpow_neg (zero_lt_one.trans hW).le] at hl
  rw [div_le_iff₀' hq, ← rpow_mul_natCast (zero_lt_one.trans hW).le]
  norm_num at hl ⊢
  exact hl

/-- Tang and Lim, arXiv:2612.27844, cost and distance for the two extensions in (30). -/
theorem extend_projected (hW : 1 < W) (hE : IsRational E) {q : ℕ} (hq : 1 ≤ q)
    (z : ι → ℤ) (hz : ‖residual E (WithLp.toLp 2 (integerPoint z))‖ ≤
      q * (W ^ (1 / 100 : ℝ)) ^ (15 : ℕ)) :
    let F := E ⊔ Submodule.span ℝ {integerPoint z}
    IsRational F ∧ cost W F ≤ cost W E + weight W q ∧
      ∀ (x : EuclideanSpace ℝ ι) (t : ℝ),
        distance x F ≤ ‖x - t • residual E (WithLp.toLp 2 (integerPoint z))‖ := by
  intro F
  have hp : 0 < W := zero_lt_one.trans hW
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : integerPoint z ∈ E
    · rwa [show F = E from sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)]
    · exact (height_add_direction hE h).1
  · by_cases h : integerPoint z ∈ E
    · rw [show F = E from sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)]
      exact le_add_of_nonneg_right (add_nonneg (logb_nonneg hW (by exact_mod_cast hq)) (by norm_num))
    have ht := (height_add_direction hE h).2
    have hn := pos_of_mul_pos_right ((zero_lt_one.trans_le (one_le_height _)).trans_le ht)
      (zero_le_one.trans (one_le_height _))
    have hl := logb_le_logb_of_le hW hn hz
    rw [← rpow_mul_natCast hp.le, logb_mul hq'.ne' (by positivity), logb_rpow hp hW.ne'] at hl
    norm_num at hl
    refine (cost_add_direction hW hE h).trans ?_
    unfold weight
    linarith only [hl]
  · intro x t
    let y := WithLp.toLp 2 (integerPoint z)
    have hle : E ≤ F := le_sup_left
    have hy : y.ofLp ∈ F :=
      (show Submodule.span ℝ {integerPoint z} ≤ F from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton_self _))
    have hm := F.sub_mem hy (hle (sub_residual_mem E y))
    rw [← WithLp.ofLp_sub, sub_sub_cancel] at hm
    refine HeightRange.approximates_iff_distance_le.mp ⟨_, F.smul_mem t hm, ?_⟩
    rw [← WithLp.ofLp_smul, WithLp.toLp_ofLp]

end Optimlib.TranslationCount
