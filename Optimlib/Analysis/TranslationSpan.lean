module

public import Optimlib.Analysis.TranslationProjection
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.TranslationCount

open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

local notation "X" => EuclideanSpace ℝ ι
local notation "Z" => WithLp 2 ((EuclideanSpace ℝ ι) × ℝ)

/-- Dadush and Ducas, Introduction to transference, Lecture 6, Claim 3 and Theorem 4. -/
private theorem le_of_sphere_cover {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {V W : Submodule ℝ U} [W.HasOrthogonalProjection] {R : ℝ} (hle : W ≤ V) (hR : 0 < R)
    (h : ∀ x ∈ V, ‖x‖ = R → ∃ y ∈ W, ‖x - y‖ < R) : V ≤ W := by
  rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle]
  refine sup_le le_rfl ?_
  intro z hz
  by_cases h0 : z = 0
  · simp [h0]
  let t := R / ‖z‖
  have ht : ‖t • z‖ = R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR.le (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0)]
  obtain ⟨y, hy, he⟩ := h _ (V.smul_mem t hz.2) ht
  have hc := (Wᗮ.norm_starProjection_apply_le _).trans_lt he
  rw [map_sub, Submodule.starProjection_eq_self_iff.mpr (Wᗮ.smul_mem t hz.1),
    Submodule.starProjection_orthogonal_apply_eq_zero hy, sub_zero, ht] at hc
  exact (lt_irrefl _ hc).elim

private theorem span_family {S : Set X} (h0 : (0 : X) ∈ S) :
    ∃ v : ι → X, (∀ i, v i ∈ S) ∧
      ∀ u ∈ Submodule.span ℝ S, ∃ b : ι → ℝ, u = ∑ i, b i • v i := by
  obtain ⟨B, hB, hspan, hli⟩ := exists_linearIndependent ℝ S
  let := hli.setFinite.fintype
  obtain ⟨e⟩ : Nonempty (B ↪ ι) := Function.Embedding.nonempty_of_card_le
    (hli.fintype_card_le_finrank.trans_eq finrank_euclideanSpace)
  let v : ι → S := Function.extend e (Set.inclusion hB) (fun _ => ⟨0, h0⟩)
  have hv (x : B) : v (e x) = Set.inclusion hB x := e.injective.extend_apply _ _ _
  have hsub : B ⊆ Set.range (fun i => (v i).val) :=
    fun x hx => ⟨e ⟨x, hx⟩, congrArg Subtype.val (hv ⟨x, hx⟩)⟩
  refine ⟨fun i => (v i).val, fun i => (v i).property, fun u hu => ?_⟩
  rw [← hspan] at hu
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (Submodule.span_mono hsub hu)
  exact ⟨b, hb.symm⟩

/-- Tang and Lim, arXiv:2612.27844, Appendix C.2, (107). -/
theorem bounded_span {E : Submodule ℝ (ι → ℝ)} {r s D : ℝ} {a : X}
    (hr : 0 < r) (hs : 0 ≤ s) (hD : 0 < D)
    (h : ∀ x : X, residual E x = x → ∃ y : X, residual E y = y ∧
      (∀ i, ∃ k : ℤ, y i = k) ∧ r * ‖x - y‖ ≤ D ∧ s * |⟪a, x - y⟫| ≤ D) :
    ∃ v : ι → X, (∀ i, residual E (v i) = v i ∧ (∀ j, ∃ k : ℤ, v i j = k) ∧
      r * ‖v i‖ ≤ 5 * D ∧ s * |⟪a, v i⟫| ≤ 5 * D) ∧
      ∀ u : X, residual E u = u → ∃ b : ι → ℝ, u = ∑ i, b i • v i := by
  let V := (E.map (EuclideanSpace.equiv ι ℝ).symm.toLinearMap)ᗮ
  let J : X →ₗ[ℝ] Z := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    ((r • LinearMap.id).prod (s • innerₗ _ a))
  have hj : Function.Injective J := by
    intro u v he
    have h : r • u = r • v := congrArg (fun w : Z => w.fst) he
    exact smul_right_injective _ hr.ne' h
  have hfst (x : X) : ‖(J x).fst‖ = r * ‖x‖ := by
    change ‖r • x‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hsnd (x : X) : ‖(J x).snd‖ = s * |⟪a, x⟫| := by
    change ‖s * ⟪a, x⟫‖ = _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs]
  let S : Set X := {v | v ∈ V ∧ (∀ i, ∃ k : ℤ, v i = k) ∧ ‖J v‖ ≤ 5 * D}
  have h0 : (0 : X) ∈ S := by
    refine ⟨V.zero_mem, fun _ => ⟨0, by simp⟩, ?_⟩
    rw [map_zero, norm_zero]
    positivity
  have hSV : Submodule.span ℝ S ≤ V := Submodule.span_le.mpr fun _ hy => hy.1
  have hspan : V ≤ Submodule.span ℝ S := by
    apply (Submodule.map_le_map_iff_of_injective hj _ _).mp
    apply le_of_sphere_cover (Submodule.map_mono hSV) (show 0 < 3 * D by positivity)
    rintro _ ⟨x, hx, rfl⟩ hnorm
    obtain ⟨y, hy, hi, hrx, hsx⟩ := h x (Submodule.starProjection_eq_self_iff.mpr hx)
    have he : ‖J x - J y‖ ≤ 2 * D := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [← map_sub, WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd]
      linarith only [(sq_le_sq₀ (by positivity) hD.le).mpr hrx,
        (sq_le_sq₀ (by positivity) hD.le).mpr hsx, sq_nonneg D]
    have hyS : y ∈ S := by
      refine ⟨Submodule.starProjection_eq_self_iff.mp hy, hi, ?_⟩
      exact (norm_le_norm_add_norm_sub (J x) (J y)).trans (by linarith only [hnorm, he])
    exact ⟨J y, Submodule.mem_map_of_mem (Submodule.subset_span hyS),
      he.trans_lt (by linarith only [hD])⟩
  obtain ⟨v, hv, hex⟩ := span_family h0
  refine ⟨v, fun i => ?_, fun u hu => hex u (hspan (Submodule.starProjection_eq_self_iff.mp hu))⟩
  obtain ⟨hvi, hi, hb⟩ := hv i
  refine ⟨Submodule.starProjection_eq_self_iff.mpr hvi, hi, ?_, ?_⟩
  · rw [← hfst]
    exact (WithLp.norm_fst_le _ _).trans hb
  · rw [← hsnd]
    exact (WithLp.norm_snd_le _ _).trans hb

end Optimlib.TranslationCount
