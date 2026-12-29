/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.Peirce
public import Optimlib.Analysis.Jordan.SpectralIdempotents
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Primitive idempotents and refinement

A split into two nonzero orthogonal parts decreases the dimension of both
Peirce one-spaces. This yields a refinement of any spectral decomposition.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.IsJordanProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {prod : E → E → E} {e : E} (h : IsJordanProduct prod e)

/-- An idempotent is primitive if it is nonzero and has no nontrivial orthogonal split. -/
structure Primitive (h : IsJordanProduct prod e) (c : E) : Prop where
  ne_zero : c ≠ 0
  idem : prod c c = c
  indecomposable : ∀ u v, prod u u = u → prod v v = v → prod u v = 0 →
    c = u + v → u = 0 ∨ v = 0

/-- A complete family of pairwise orthogonal primitive idempotents. -/
structure JordanFrame (h : IsJordanProduct prod e) {ι : Type*} [Fintype ι] (c : ι → E) : Prop
    extends h.SpectralIdempotents c where
  primitive (i : ι) : h.Primitive (c i)

variable {c d x y : E}

/-- Orthogonal idempotents support mutually annihilating one-spaces. -/
theorem prod_eq_zero_of_orthogonal (hc : prod c c = c) (hd : prod d d = d) (hcd : prod c d = 0)
    (hx : x ∈ h.peirce c 1) (hy : y ∈ h.peirce d 1) : prod x y = 0 := by
  apply h.prod_peirce_zero_one hd _ hy
  rw [h.mem_peirce_zero]
  exact h.prod_peirce_zero_one hc (h.mem_peirce_zero.mpr hcd) hx

theorem peirce_one_le (hd : prod d d = d) (hcd : prod c d = d) :
    h.peirce d 1 ≤ h.peirce c 1 := by
  intro z hz
  have hz' : c - d ∈ h.peirce d 0 := by
    rw [h.mem_peirce_zero, ← h.leftMul_apply, map_sub, leftMul_apply, leftMul_apply,
      h.comm d c, hd, hcd, sub_self]
  have he := h.prod_peirce_zero_one hd hz' hz
  rw [h.comm, ← h.leftMul_apply, map_sub, leftMul_apply, leftMul_apply, h.comm z c, h.comm z d,
    h.mem_peirce_one.mp hz, sub_eq_zero] at he
  exact h.mem_peirce_one.mpr he

theorem primitive_of_peirce_one_le (hn : c ≠ 0) (hi : prod c c = c)
    (hp : h.peirce c 1 ≤ Submodule.span ℝ {c}) : h.Primitive c := by
  refine ⟨hn, hi, fun u v hu hv huv he => ?_⟩
  have hcu : prod c u = u := by rw [he, h.add_left, hu, h.comm v, huv, add_zero]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hp (h.mem_peirce_one.mpr hcu))
  by_cases hv₀ : v = 0
  · exact Or.inr hv₀
  have hcv : prod c v = v := by rw [he, h.add_left, hv, huv, zero_add]
  rw [← ha, h.smul_left, hcv, smul_eq_zero] at huv
  rw [← ha, huv.resolve_right hv₀, zero_smul]
  exact Or.inl rfl

/-- Restriction of the product to the weight-one space, with its inherited metric. -/
noncomputable def peirceProd (hi : prod c c = c) (u v : h.peirce c 1) : h.peirce c 1 :=
  ⟨prod u v, h.prod_mem_peirce hi (Or.inr rfl) u.property v.property⟩

theorem peirceJordan (hi : prod c c = c) :
    IsJordanProduct (h.peirceProd hi) (⟨c, h.mem_peirce_one.mpr hi⟩ : h.peirce c 1) where
  add_left x y z := Subtype.ext (h.add_left x y z)
  smul_left a x y := Subtype.ext (h.smul_left a x y)
  comm x y := Subtype.ext (h.comm x y)
  unit_right x := Subtype.ext ((h.comm x c).trans (h.mem_peirce_one.mp x.property))
  jordan_identity x y := Subtype.ext (h.jordan_identity x y)
  inner x y z := h.inner x y z

/-- An idempotent supported in a primitive one is either zero or the whole support. -/
theorem Primitive.eq_of_peirce_one {h : IsJordanProduct prod e} (hc : h.Primitive c)
    (hd : prod d d = d) (hn : d ≠ 0) (hm : d ∈ h.peirce c 1) : d = c := by
  have hcd := h.mem_peirce_one.mp hm
  have hdc := (h.comm d c).trans hcd
  have ho : prod d (c - d) = 0 := by
    rw [← h.leftMul_apply, map_sub, leftMul_apply, leftMul_apply, hd, hdc, sub_self]
  have hi : prod (c - d) (c - d) = c - d := by
    rw [← h.leftMul_apply, map_sub, leftMul_apply, leftMul_apply, h.comm _ c, h.comm _ d, ho,
      ← h.leftMul_apply, map_sub, leftMul_apply, leftMul_apply, hc.idem, hcd, sub_zero]
  exact (sub_eq_zero.mp ((hc.indecomposable d (c - d) hd hi ho (by abel)).resolve_left hn)).symm

private theorem strict_split (hc : prod c c = c) (hd : prod d d = d) (hcd : prod c d = 0)
    (hn : d ≠ 0) : h.peirce c 1 < h.peirce (c + d) 1 := by
  have hdc : prod (c + d) c = c := by rw [h.add_left, h.comm d, hc, hcd, add_zero]
  refine ⟨h.peirce_one_le hc hdc, fun hle => hn ?_⟩
  have hd' : d ∈ h.peirce (c + d) 1 := by rw [h.mem_peirce_one, h.add_left, hcd, hd, zero_add]
  exact (h.mem_peirce_one.mp (hle hd')).symm.trans hcd

variable [FiniteDimensional ℝ E]

/-- Each nonzero idempotent splits into a finite orthogonal family of primitive ones. -/
theorem exists_primitive_split (hi : prod c c = c) (hn : c ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → E), (∀ i, h.Primitive (u i)) ∧
      (∀ i, u i ∈ h.peirce c 1) ∧ (∀ i j, i ≠ j → prod (u i) (u j) = 0) ∧ ∑ i, u i = c := by
  classical
  induction c using (measure fun z => Module.finrank ℝ (h.peirce z 1)).wf.induction
  rename_i c ih
  by_cases hp : h.Primitive c
  · refine ⟨Unit, inferInstance, fun _ => c, fun _ => hp, fun _ => h.mem_peirce_one.mpr hi,
      fun i j hij => (hij (Subsingleton.elim i j)).elim, ?_⟩
    exact Fintype.sum_unique _
  have hs : ¬ ∀ u v, prod u u = u → prod v v = v → prod u v = 0 →
      c = u + v → u = 0 ∨ v = 0 := fun he => hp ⟨hn, hi, he⟩
  push Not at hs
  obtain ⟨a, b, ha, hb, hab, rfl, han, hbn⟩ := hs
  have hba : prod b a = 0 := (h.comm b a).trans hab
  have h₁ := h.strict_split ha hb hab hbn
  have h₂ := h.strict_split hb ha hba han
  rw [add_comm b a] at h₂
  obtain ⟨ι, _, u, hu, hu', huq, hus⟩ := ih a (Submodule.finrank_lt_finrank_of_lt h₁) ha han
  obtain ⟨κ, _, v, hv, hv', hvq, hvs⟩ := ih b (Submodule.finrank_lt_finrank_of_lt h₂) hb hbn
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim u v, ?_, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact hu i
    · exact hv i
  · rintro (i | i)
    · exact h₁.le (hu' i)
    · exact h₂.le (hv' i)
  · rintro (i | i) (j | j) hij
    · exact huq i j (fun he => hij (congrArg Sum.inl he))
    · exact h.prod_eq_zero_of_orthogonal ha hb hab (hu' i) (hv' j)
    · exact h.prod_eq_zero_of_orthogonal hb ha hba (hv' i) (hu' j)
    · exact hvq i j (fun he => hij (congrArg Sum.inr he))
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) hus hvs

variable {h} {ι : Type*} [Fintype ι] {u : ι → E}

/-- Refine without changing the represented vector; repeated coefficients are allowed. -/
theorem SpectralIdempotents.refine (hu : h.SpectralIdempotents u) (a : ι → ℝ) :
    ∃ (n : ℕ) (v : Fin n → E) (b : Fin n → ℝ), h.JordanFrame v ∧
      ∑ i, a i • u i = ∑ j, b j • v j := by
  classical
  choose κ inst w hp hm ho hs using fun i => h.exists_primitive_split (hu.idem i) (hu.ne_zero i)
  let e' := (Fintype.equivFin (Sigma κ)).symm
  let v : Sigma κ → E := fun p => w p.1 p.2
  have hv (p : Sigma κ) : h.Primitive (v p) := hp _ _
  have hv' (p q : Sigma κ) (hne : p ≠ q) : prod (v p) (v q) = 0 := by
    obtain ⟨i, ii⟩ := p
    obtain ⟨j, jj⟩ := q
    by_cases he : i = j
    · subst j
      exact ho i ii jj fun h' => hne (congrArg (Sigma.mk i) h')
    · exact h.prod_eq_zero_of_orthogonal (hu.idem i) (hu.idem j) (hu.orthogonal he)
        (hm i ii) (hm j jj)
  refine ⟨_, v ∘ e', fun i => a (e' i).1,
    ⟨⟨fun i => (hv _).ne_zero, fun i => (hv _).idem, fun hij => hv' _ _ (e'.injective.ne hij),
      ?_⟩, fun i => hv _⟩, ?_⟩
  · rw [Function.comp_def, e'.sum_comp v, Fintype.sum_sigma]
    simpa only [v, hs] using hu.sum_eq
  · refine Eq.trans ?_ (e'.sum_comp (fun p : Sigma κ => a p.1 • v p)).symm
    rw [Fintype.sum_sigma]
    simp only [v, ← Finset.smul_sum, hs]

end Optimlib.IsJordanProduct
