module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Optimlib.Convex.DirectionalDerivative
public import Optimlib.Convex.Marginal
public import Optimlib.Duality.Fenchel

import Optimlib.Convex.ConjugateCalculus
import Optimlib.Convex.Differentiability
import Optimlib.Duality.FenchelGap

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace Pointwise

namespace Optimlib

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {f : H → EReal} {g : K → EReal}

noncomputable def perturbationValue (f : H → EReal) (g : K → EReal) (A : H →L[ℝ] K) : K → EReal :=
  marginal (fun p : WithLp 2 (K × H) => f p.snd + g (A p.snd + p.fst))

theorem perturbationValue_zero (f : H → EReal) (g : K → EReal) (A : H →L[ℝ] K) :
    perturbationValue f g A 0 = ⨅ x, f x + g (A x) := by
  simp [perturbationValue, marginal]

theorem fenchelConjugate_perturbationValue [CompleteSpace H] [CompleteSpace K]
    (A : H →L[ℝ] K) (hf : IsProperFunction f) (hg : IsProperFunction g) (y : K) :
    fenchelConjugate (perturbationValue f g A) y =
      fenchelConjugate f (-(A.adjoint y)) + fenchelConjugate g y := by
  let T (p : WithLp 2 (K × H)) := WithLp.toLp 2 (p.snd, A p.snd + p.fst)
  have hs : Function.Surjective T := by
    intro p
    refine ⟨WithLp.toLp 2 (p.snd - A p.fst, p.fst), ?_⟩
    simp only [T, WithLp.toLp_snd, WithLp.toLp_fst, add_sub_cancel]
    rfl
  rw [perturbationValue, fenchelConjugate_marginal]
  refine Eq.trans ?_ (fenchelConjugate_separable_prod hf hg (WithLp.toLp 2 (-(A.adjoint y), y)))
  unfold fenchelConjugate
  conv_rhs => rw [← hs.iSup_comp]
  refine iSup_congr fun p => ?_
  simp only [T, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.prod_inner_apply,
    inner_zero_left, add_zero, inner_neg_left, A.adjoint_inner_left, inner_add_right,
    neg_add_cancel_left]
  rfl

variable {A : H →L[ℝ] K} {b y : K}

section Multipliers

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]

theorem mem_convexSubdiff_perturbationValue_iff (hf : IsProperFunction f) (hg : IsProperFunction g)
    (ht : perturbationValue f g A b ≠ ⊤) (hb : perturbationValue f g A b ≠ ⊥) :
    y ∈ convexSubdiff (perturbationValue f g A) b ↔
      fenchelDual f g A.toLinearMap y + (⟪y, b⟫ : EReal) = perturbationValue f g A b := by
  rw [fenchelDual, A.adjoint_toLinearMap, ContinuousLinearMap.coe_coe,
    ← EReal.neg_add (.inl (hf.fenchelConjugate_ne_bot _))
    (.inr (hg.fenchelConjugate_ne_bot _)), ← fenchelConjugate_perturbationValue A hf hg]
  let V := perturbationValue f g A
  have hcoe : ((V b).toReal : EReal) = V b := EReal.coe_toReal ht hb
  have he : y ∈ convexSubdiff V b ↔ fenchelConjugate V y = ↑(⟪y, b⟫ - (V b).toReal) := by
    have hlow : (↑(⟪y, b⟫ - (V b).toReal) : EReal) ≤ fenchelConjugate V y := by
      rw [EReal.coe_sub, hcoe]
      exact inner_sub_le_fenchelConjugate V b y
    rw [le_antisymm_iff, and_iff_left hlow, fenchelConjugate_le_coe_iff, mem_convexSubdiff,
      and_iff_right ht, and_iff_right hb]
    refine forall_congr' fun z => ?_
    rw [← hcoe, EReal.toReal_coe, ← EReal.coe_add, inner_sub_right, sub_sub_eq_add_sub,
      add_comm ⟪y, z⟫, add_sub_assoc]
  change y ∈ convexSubdiff V b ↔ -fenchelConjugate V y + (⟪y, b⟫ : EReal) = V b
  rw [he]
  constructor
  · intro h
    rw [h, ← EReal.coe_neg, ← EReal.coe_add, neg_sub, sub_add_cancel, hcoe]
  · intro h
    have h' := congrArg (fun v : EReal => -(v - ↑⟪y, b⟫)) h
    rw [← hcoe] at h'
    simpa only [EReal.add_sub_cancel_right, neg_neg, ← EReal.coe_sub, ← EReal.coe_neg,
      neg_sub] using h'

theorem convexSubdiff_perturbationValue_zero (hf : IsProperFunction f) (hg : IsProperFunction g)
    (ht : perturbationValue f g A 0 ≠ ⊤) (hb : perturbationValue f g A 0 ≠ ⊥) :
    convexSubdiff (perturbationValue f g A) 0 =
      {y | fenchelDual f g A.toLinearMap y = perturbationValue f g A 0} := by
  ext y
  simp only [mem_convexSubdiff_perturbationValue_iff hf hg ht hb, inner_zero_right,
    EReal.coe_zero, add_zero, mem_ofPred_eq]

theorem convexSubdiff_perturbationValue_nonempty_of_ri (A : H →L[ℝ] K)
    (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hcq : ∃ a ∈ intrinsicInterior ℝ (effectiveDomain f),
      A a ∈ intrinsicInterior ℝ (effectiveDomain g)) (hb : perturbationValue f g A 0 ≠ ⊥) :
    (convexSubdiff (perturbationValue f g A) 0).Nonempty := by
  have ht : perturbationValue f g A 0 ≠ ⊤ := by
    obtain ⟨a, ha, hAa⟩ := hcq
    rw [perturbationValue_zero]
    exact ne_top_of_le_ne_top (EReal.add_ne_top (intrinsicInterior_subset ha)
      (intrinsicInterior_subset hAa)) (iInf_le _ a)
  rw [convexSubdiff_perturbationValue_zero hf hg ht hb, perturbationValue_zero]
  rw [perturbationValue_zero] at hb
  exact exists_fenchelDual_eq_of_ri A.toLinearMap hf hg hcf hcg hcq hb

theorem convexDirectionalDeriv_perturbationValue_zero (hf : IsProperFunction f)
    (hg : IsProperFunction g) (hv : IsProperFunction (perturbationValue f g A))
    (hc : Convex ℝ (realEpigraph (perturbationValue f g A)))
    (h₀ : 0 ∈ interior (effectiveDomain (perturbationValue f g A))) (d : K) :
    convexDirectionalDeriv (perturbationValue f g A) 0 d =
      supportFunction {y | fenchelDual f g A.toLinearMap y = perturbationValue f g A 0} d := by
  rw [convexDirectionalDeriv_eq_supportFunction hv hc h₀,
    convexSubdiff_perturbationValue_zero hf hg (interior_subset h₀) (hv.ne_bot _)]

theorem differentiableAt_perturbationValue_zero_iff (hf : IsProperFunction f)
    (hg : IsProperFunction g) (hv : IsProperFunction (perturbationValue f g A))
    (hc : Convex ℝ (realEpigraph (perturbationValue f g A)))
    (h₀ : 0 ∈ interior (effectiveDomain (perturbationValue f g A))) :
    DifferentiableAt ℝ (fun b => (perturbationValue f g A b).toReal) 0 ↔
      ∃! y, fenchelDual f g A.toLinearMap y = perturbationValue f g A 0 := by
  rw [differentiableAt_iff_convexSubdiff_eq_singleton hv hc h₀,
    convexSubdiff_perturbationValue_zero hf hg (interior_subset h₀) (hv.ne_bot _)]
  simp only [eq_singleton_iff_unique_mem, mem_ofPred_eq, ExistsUnique]

end Multipliers

section Cone

variable (C : ProperCone ℝ K)

noncomputable def conicRhsValue (f : H → EReal) (A : H →L[ℝ] K) (b : K) : EReal :=
  ⨅ x, ⨅ _ : b - A x ∈ C, f x

theorem conicRhsValue_eq_perturbationValue (hf : IsProperFunction f) (A : H →L[ℝ] K) (b : K) :
    conicRhsValue C f A b = perturbationValue f (convexIndicator (-(C : Set K))) A (-b) := by
  unfold conicRhsValue perturbationValue marginal
  refine iInf_congr fun x => ?_
  have he : A x + -b ∈ -(C : Set K) ↔ b - A x ∈ C := by
    rw [Set.mem_neg, ← sub_eq_add_neg, neg_sub, SetLike.mem_coe]
  by_cases h : b - A x ∈ C
  · simp [h, he.mpr h]
  · simp [h, mt he.mp h, EReal.add_top_of_ne_bot (hf.ne_bot x)]

theorem neg_mem_convexSubdiff_conicRhsValue_iff [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]
    (hf : IsProperFunction f)
    (ht : conicRhsValue C f A b ≠ ⊤) (hb : conicRhsValue C f A b ≠ ⊥) :
    -y ∈ convexSubdiff (conicRhsValue C f A) b ↔
      y ∈ ProperCone.innerDual (C : Set K) ∧
      -fenchelConjugate f (-(A.adjoint y)) - (⟪y, b⟫ : EReal) = conicRhsValue C f A b := by
  have hpos (hy : -y ∈ convexSubdiff (conicRhsValue C f A) b) :
      y ∈ ProperCone.innerDual (C : Set K) := by
    refine ProperCone.mem_innerDual.mpr fun z hz => ?_
    have hmono : conicRhsValue C f A (z + b) ≤ conicRhsValue C f A b := by
      refine le_iInf₂ fun x hx => iInf_le_of_le x (iInf_le _ ?_)
      rw [add_sub_assoc]
      exact C.add_mem hz hx
    have h := (hy.2.2 (z + b)).trans hmono
    rw [add_sub_cancel_right, inner_neg_left, real_inner_comm, ← EReal.coe_toReal ht hb,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    linarith
  rw [← and_iff_right_of_imp hpos]
  refine and_congr_right fun hy => ?_
  let g := convexIndicator (-(C : Set K))
  have hzero : (0 : K) ∈ -(C : Set K) := by simp
  have hg : IsProperFunction g := isProperFunction_convexIndicator_iff.mpr ⟨0, hzero⟩
  have hgy : fenchelConjugate g y = 0 := by
    simp only [g, fenchelConjugate_convexIndicator]
    refine le_antisymm (iSup₂_le fun z hz => EReal.coe_nonpos.mpr ?_)
      (le_iSup₂_of_le 0 hzero (by simp))
    rw [Set.mem_neg] at hz
    have h := ProperCone.mem_innerDual.mp hy hz
    rwa [inner_neg_left, neg_nonneg, real_inner_comm] at h
  have he := conicRhsValue_eq_perturbationValue C hf A
  have hneg : y ∈ convexSubdiff (perturbationValue f g A) (-b) ↔
      -y ∈ convexSubdiff (conicRhsValue C f A) b := by
    simp only [mem_convexSubdiff, he, inner_neg_left]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [← (Equiv.neg K).forall_congr_right]
    simp only [Equiv.neg_apply, neg_sub_neg, ← neg_sub _ b, inner_neg_right, g]
  rw [he] at ht hb
  rw [he, ← hneg, mem_convexSubdiff_perturbationValue_iff hf hg ht hb, fenchelDual,
    A.adjoint_toLinearMap, hgy, sub_zero, inner_neg_right, EReal.coe_neg, sub_eq_add_neg]
  rfl

end Cone

end Optimlib
