module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Optimlib.Convex.StrongConjugate

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Set

namespace Optimlib

noncomputable def regularizedPenalty {K : Type*} (ψ : K → EReal) (d : K → ℝ) (τ : ℝ)
    (u : K) : EReal := ψ u + ↑(τ * d u)

theorem effectiveDomain_regularizedPenalty {K : Type*} (ψ : K → EReal) (d : K → ℝ) (τ : ℝ) :
    effectiveDomain (regularizedPenalty ψ d τ) = effectiveDomain ψ := by
  ext u
  exact EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _)

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {ψ : K → EReal} {d : K → ℝ} {μ σ B τ : ℝ}

noncomputable def conjugateObjective (ψ : K → EReal) (A : H →L[ℝ] K) (x : H) : ℝ :=
  (fenchelConjugate ψ (A x)).toReal

theorem convexOn_conjugateObjective (hψ : IsProperFunction ψ)
    (hdom : effectiveDomain (fenchelConjugate ψ) = univ) (A : H →L[ℝ] K) :
    ConvexOn ℝ univ (conjugateObjective ψ A) := by
  have hp : IsProperFunction (fenchelConjugate ψ) :=
    ⟨hψ.fenchelConjugate_ne_bot, hdom.symm ▸ univ_nonempty⟩
  have hc := (convex_realEpigraph_iff_on_domain hp).mp (convex_realEpigraph_fenchelConjugate ψ)
  rw [hdom] at hc
  simpa only [preimage_univ] using! hc.comp_linearMap A.toLinearMap

section Smooth

variable [CompleteSpace H] [FiniteDimensional ℝ K]

theorem IsStronglyConvex.hasGradientAt_conjugateObjective (hs : IsStronglyConvex ψ μ)
    (hp : IsProperFunction ψ) (hl : LowerSemicontinuous ψ) (hμ : 0 < μ)
    (A : H →L[ℝ] K) (x : H) :
    HasGradientAt (conjugateObjective ψ A)
      (A.adjoint (gradient (fun z => (fenchelConjugate ψ z).toReal) (A x))) x := by
  have hd := ((isStronglyConvex_iff_fenchelConjugate_smooth hp
    (hs.convex_realEpigraph hp hμ.le) hl hμ).mp hs).2.1
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hd (A x)).hasGradientAt.hasFDerivAt.comp x A.hasFDerivAt).congr_fderiv ?_
  ext y
  exact (A.adjoint_inner_left _ _).symm

theorem IsStronglyConvex.lipschitzWith_gradient_conjugateObjective (hs : IsStronglyConvex ψ μ)
    (hp : IsProperFunction ψ) (hl : LowerSemicontinuous ψ) (hμ : 0 < μ)
    (A : H →L[ℝ] K) :
    LipschitzWith (‖A‖ ^ 2 / μ).toNNReal (gradient (conjugateObjective ψ A)) := by
  have hL := ((isStronglyConvex_iff_fenchelConjugate_smooth hp
    (hs.convex_realEpigraph hp hμ.le) hl hμ).mp hs).2.2
  have hgrad := fun x => (hs.hasGradientAt_conjugateObjective hp hl hμ A x).gradient
  have he : (‖A‖ ^ 2 / μ).toNNReal = ‖A.adjoint‖₊ * (μ⁻¹.toNNReal * ‖A‖₊) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mul, NNReal.coe_mul,
      Real.coe_toNNReal _ (by positivity), coe_nnNorm, coe_nnNorm,
      ContinuousLinearMap.adjoint.norm_map]
    ring
  rw [he, funext hgrad]
  exact A.adjoint.lipschitzWith.comp (hL.comp A.lipschitzWith)

end Smooth

structure IsSmoothingData (ψ : K → EReal) (d : K → ℝ) (σ B : ℝ) : Prop where
  proper : IsProperFunction ψ
  convex : Convex ℝ (realEpigraph ψ)
  closed : LowerSemicontinuous ψ
  compact : IsCompact (effectiveDomain ψ)
  continuous : ContinuousOn d (effectiveDomain ψ)
  strong : StrongConvexOn (effectiveDomain ψ) σ d
  pos : 0 < σ
  bounds : ∀ u ∈ effectiveDomain ψ, d u ∈ Icc 0 B

namespace IsSmoothingData

variable (h : IsSmoothingData ψ d σ B)
include h

theorem proper_regularizedPenalty (τ : ℝ) : IsProperFunction (regularizedPenalty ψ d τ) := by
  refine ⟨fun u => EReal.add_ne_bot_iff.mpr ⟨h.proper.ne_bot u, EReal.coe_ne_bot _⟩, ?_⟩
  rw [effectiveDomain_regularizedPenalty]
  exact h.proper.nonempty

theorem lowerSemicontinuous_regularizedPenalty (τ : ℝ) :
    LowerSemicontinuous (regularizedPenalty ψ d τ) := by
  let S : Set (K × ℝ) := Prod.fst ⁻¹' effectiveDomain ψ
  let T := fun p : K × ℝ => (p.1, p.2 - τ * d p.1)
  have hc : ContinuousOn T S := continuous_fst.continuousOn.prodMk
    (continuous_snd.continuousOn.sub (continuousOn_const.mul
      (h.continuous.comp continuous_fst.continuousOn (fun _ hp => hp))))
  have he : realEpigraph (regularizedPenalty ψ d τ) = S ∩ T ⁻¹' realEpigraph ψ := by
    ext ⟨u, t⟩
    change ψ u + ↑(τ * d u) ≤ (t : EReal) ↔ ψ u ≠ ⊤ ∧ ψ u ≤ (↑(t - τ * d u) : EReal)
    rw [EReal.coe_sub, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))]
    exact (and_iff_right_of_imp fun ht he => by
      rw [he, EReal.top_add_coe] at ht
      exact EReal.coe_ne_top t (top_unique ht)).symm
  rw [lowerSemicontinuous_iff_isClosed_realEpigraph, he]
  exact hc.preimage_isClosed_of_isClosed (h.compact.isClosed.preimage continuous_fst)
    (lowerSemicontinuous_iff_isClosed_realEpigraph.mp h.closed)

theorem isStronglyConvex_regularizedPenalty (hτ : 0 < τ) :
    IsStronglyConvex (regularizedPenalty ψ d τ) (τ * σ) := by
  rw [isStronglyConvex_iff_strongConvexOn (h.proper_regularizedPenalty τ),
    effectiveDomain_regularizedPenalty, strongConvexOn_iff_convex]
  have hc := (convex_realEpigraph_iff_on_domain h.proper).mp h.convex
  refine (hc.add ((strongConvexOn_iff_convex.mp h.strong).smul hτ.le)).congr ?_
  intro u hu
  simp only [Pi.add_apply, smul_eq_mul, regularizedPenalty, EReal.toReal_add hu
    (h.proper.ne_bot u) (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]
  ring

variable [FiniteDimensional ℝ K]

theorem domain_regularizedConjugate (hτ : 0 < τ) :
    effectiveDomain (fenchelConjugate (regularizedPenalty ψ d τ)) = univ := by
  have hp := h.proper_regularizedPenalty τ
  have hs := h.isStronglyConvex_regularizedPenalty hτ
  have hμ := mul_pos hτ h.pos
  exact ((isStronglyConvex_iff_fenchelConjugate_smooth hp (hs.convex_realEpigraph hp hμ.le)
    (h.lowerSemicontinuous_regularizedPenalty τ) hμ).mp hs).1

theorem hasGradientAt_of_eq (hτ : 0 < τ) {x u : K}
    (he : fenchelConjugate (regularizedPenalty ψ d τ) x =
      (⟪x, u⟫ : EReal) - regularizedPenalty ψ d τ u) :
    HasGradientAt (fun v => (fenchelConjugate (regularizedPenalty ψ d τ) v).toReal) u x := by
  have hp := h.proper_regularizedPenalty τ
  have hs := h.isStronglyConvex_regularizedPenalty hτ
  have hl := h.lowerSemicontinuous_regularizedPenalty τ
  have hμ := mul_pos hτ h.pos
  have hm := (hs.isMaxOn_iff_eq_gradient_fenchelConjugate hp hl hμ x u).mp
    (isMaxOn_univ_iff.mpr fun v => (inner_sub_le_fenchelConjugate _ v x).trans_eq he)
  rw [hm]
  exact (((isStronglyConvex_iff_fenchelConjugate_smooth hp (hs.convex_realEpigraph hp hμ.le)
    hl hμ).mp hs).2.1 x).hasGradientAt

private theorem conjugate_upper (hτ : 0 < τ) (z : K) :
    fenchelConjugate ψ z ≤
      (↑((fenchelConjugate (regularizedPenalty ψ d τ) z).toReal + τ * B) : EReal) := by
  have hz : z ∈ effectiveDomain (fenchelConjugate (regularizedPenalty ψ d τ)) := by
    rw [h.domain_regularizedConjugate hτ]; exact mem_univ _
  refine fenchelConjugate_le_coe_iff.mpr fun u => ?_
  by_cases hu : ψ u = ⊤
  · rw [hu]; exact le_top
  have hle := fenchelConjugate_le_coe_iff.mp (EReal.le_coe_toReal hz) u
  rw [regularizedPenalty, ← h.proper.coe_toReal hu, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  rw [← h.proper.coe_toReal hu, EReal.coe_le_coe_iff]
  linarith [mul_le_mul_of_nonneg_left (h.bounds u hu).2 hτ.le]

theorem domain_conjugate : effectiveDomain (fenchelConjugate ψ) = univ :=
  eq_univ_of_forall fun z => ne_top_of_le_ne_top (EReal.coe_ne_top _) (h.conjugate_upper one_pos z)

theorem sandwich (A : H →L[ℝ] K) (hτ : 0 < τ) (x : H) :
    conjugateObjective (regularizedPenalty ψ d τ) A x ≤ conjugateObjective ψ A x ∧
      conjugateObjective ψ A x ≤ conjugateObjective (regularizedPenalty ψ d τ) A x + τ * B := by
  constructor
  · have hz : A x ∈ effectiveDomain (fenchelConjugate ψ) := by
      rw [h.domain_conjugate]; exact mem_univ _
    apply EReal.toReal_le_toReal _ ((h.proper_regularizedPenalty τ).fenchelConjugate_ne_bot _) hz
    refine iSup_mono fun u => EReal.sub_le_sub le_rfl ?_
    by_cases hu : ψ u = ⊤
    · rw [regularizedPenalty, hu, EReal.top_add_coe]
    exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (mul_nonneg hτ.le (h.bounds u hu).1))
  · exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal_le (h.proper.fenchelConjugate_ne_bot _)).trans
      (h.conjugate_upper hτ (A x)))

end IsSmoothingData

end Optimlib
