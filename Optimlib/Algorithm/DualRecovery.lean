module

public import Optimlib.Algorithm.ProximalGradient
public import Optimlib.Convex.NesterovSmoothing
public import Optimlib.Duality.FenchelGap

@[expose] public section

set_option autoImplicit false

open Set
open scoped NNReal RealInnerProductSpace

namespace Optimlib

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {f : H → EReal} {g : K → EReal} {μ : ℝ} {M : ℝ≥0}

theorem IsStronglyConvex.quadratic_le_fenchelYoungGap (hs : IsStronglyConvex f μ)
    (hf : IsProperFunction f) {x u : H} (hu : u ∈ convexSubdiff f x) (p : H) :
    ↑(μ / 2 * ‖p - x‖ ^ 2 : ℝ) ≤ fenchelYoungGap f p u := by
  have hu' : u ∈ effectiveDomain (fenchelConjugate f) := by
    rw [mem_effectiveDomain, ← EReal.add_ne_top_iff_ne_top_right hu.2.1 hu.1,
      ← (fenchelYoung_eq_iff hf x u).mpr hu]
    exact EReal.coe_ne_top _
  rw [fenchelYoungGap, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _))]
  by_cases hp : f p = ⊤
  · rw [hp, EReal.top_add_of_ne_bot (hf.fenchelConjugate_ne_bot _)]
    exact le_top
  have he := (fenchelYoung_eq_iff hf x u).mpr hu
  have hc := EReal.coe_toReal hu' (hf.fenchelConjugate_ne_bot u)
  rw [← hf.coe_toReal hu.1, ← hc, ← EReal.coe_add, EReal.coe_eq_coe_iff] at he
  rw [← hf.coe_toReal (x := p) hp, ← hc, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have h := hs.quadratic_support hf hu (y := p) hp
  rw [inner_sub_right] at h
  linarith only [he, h]

theorem inner_le_of_mem_domain_conjugate (hg : IsProperFunction g)
    (hdom : effectiveDomain g = univ) (hlip : LipschitzWith M (fun z => (g z).toReal))
    {y : K} (hy : y ∈ effectiveDomain (fenchelConjugate g)) (v : K) :
    ⟪y, v⟫ ≤ M * ‖v‖ := by
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (((g 0).toReal + (fenchelConjugate g y).toReal) /
    (⟪y, v⟫ - M * ‖v‖))
  rw [div_lt_iff₀ (sub_pos.mpr hlt)] at hn
  have h := fenchelConjugate_le_coe_iff.mp (EReal.le_coe_toReal hy) ((n : ℝ) • v)
  have hv : (n : ℝ) • v ∈ effectiveDomain g := by rw [hdom]; exact mem_univ _
  rw [← hg.coe_toReal hv, EReal.coe_le_coe_iff, real_inner_smul_right] at h
  have hL := hlip.norm_sub_le ((n : ℝ) • v) 0
  rw [Real.norm_eq_abs, sub_zero, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hL
  linarith only [hn, h, (le_abs_self _).trans hL]

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ K] {A : H →L[ℝ] K}

noncomputable def dualRecovery (f : H → EReal) (A : H →L[ℝ] K) (y : K) : H :=
  gradient (fun u => (fenchelConjugate f u).toReal) (-(A.adjoint y))

noncomputable def dualObjective (f : H → EReal) (g : K → EReal) (A : H →L[ℝ] K) : K → ℝ :=
  compositeValue (conjugateObjective f (-A.adjoint)) (fenchelConjugate g)

section Strong

variable (hs : IsStronglyConvex f μ) (hf : IsProperFunction f) (hl : LowerSemicontinuous f)
  (hμ : 0 < μ)

include hs hf hl hμ

theorem IsStronglyConvex.domain_fenchelConjugate : effectiveDomain (fenchelConjugate f) = univ :=
  ((isStronglyConvex_iff_fenchelConjugate_smooth hf (hs.convex_realEpigraph hf hμ.le)
    hl hμ).mp hs).1

theorem IsStronglyConvex.dualRecovery_subgradient (A : H →L[ℝ] K) (y : K) :
    -(A.adjoint y) ∈ convexSubdiff f (dualRecovery f A y) :=
  (isMaxOn_inner_sub_iff_mem_convexSubdiff hf _ _).mp
    ((hs.isMaxOn_iff_eq_gradient_fenchelConjugate hf hl hμ _ _).mpr rfl)

theorem IsStronglyConvex.isMinOn_iff_eq_dualRecovery (A : H →L[ℝ] K) (y : K) (x : H) :
    IsMinOn (fun z => f z + (⟪y, A z⟫ : EReal)) univ x ↔ x = dualRecovery f A y := by
  rw [dualRecovery, ← hs.isMaxOn_iff_eq_gradient_fenchelConjugate hf hl hμ,
    isMinOn_univ_iff, isMaxOn_univ_iff]
  have he (z : H) : (⟪-(A.adjoint y), z⟫ : EReal) - f z = -(f z + ↑⟪y, A z⟫) := by
    rw [inner_neg_left, A.adjoint_inner_left, EReal.coe_neg, add_comm,
      EReal.neg_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  simp only [he, EReal.neg_le_neg_iff]

theorem IsStronglyConvex.hasGradientAt_dualSmooth (A : H →L[ℝ] K) (y : K) :
    HasGradientAt (conjugateObjective f (-A.adjoint)) (-(A (dualRecovery f A y))) y := by
  have h := hs.hasGradientAt_conjugateObjective hf hl hμ (-A.adjoint) y
  rw [map_neg, ContinuousLinearMap.adjoint_adjoint] at h
  exact h

theorem IsStronglyConvex.lipschitzWith_gradient_dualSmooth (A : H →L[ℝ] K) :
    LipschitzWith (‖A‖ ^ 2 / μ).toNNReal (gradient (conjugateObjective f (-A.adjoint))) := by
  simpa only [norm_neg, ContinuousLinearMap.adjoint.norm_map] using
    hs.lipschitzWith_gradient_conjugateObjective hf hl hμ (-A.adjoint)

end Strong

theorem dualRecovery_halfSquaredDist (A : H →L[ℝ] K) (b : H) (y : K) :
    dualRecovery (fun x => (halfSquaredDist b x : EReal)) A y = b - A.adjoint y := by
  have hs : IsStronglyConvex (fun x => (halfSquaredDist b x : EReal)) 1 := by
    rw [isStronglyConvex_coe_iff, strongConvexOn_iff_convex]
    apply ((convexOn_const (‖b‖ ^ 2 / 2) convex_univ).sub
      ((innerₗ H b).concaveOn convex_univ)).congr
    intro z _
    change ‖b‖ ^ 2 / 2 - ⟪b, z⟫ = halfSquaredDist b z - 1 / 2 * ‖z‖ ^ 2
    rw [halfSquaredDist, norm_sub_sq_real, real_inner_comm b z]
    ring
  have hl : LowerSemicontinuous fun x => (halfSquaredDist b x : EReal) :=
    (continuous_coe_real_ereal.comp (show Continuous (halfSquaredDist b) by
      unfold halfSquaredDist; fun_prop)).lowerSemicontinuous
  symm
  apply (hs.isMinOn_iff_eq_dualRecovery (isProperFunction_coe _) hl zero_lt_one A y _).mp
  rw [isMinOn_univ_iff]
  intro z
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, ← A.adjoint_inner_left,
    ← A.adjoint_inner_left, halfSquaredDist, halfSquaredDist, sub_right_comm, sub_self,
    zero_sub, norm_neg, inner_sub_right, real_inner_self_eq_norm_sq]
  have h := sq_nonneg ‖z - b + A.adjoint y‖
  rw [norm_add_sq_real, real_inner_comm, inner_sub_right] at h
  linarith only [h]

theorem exists_fenchelGap_eq_zero_of_ri (A : H →L[ℝ] K) (hf : IsProperFunction f)
    (hg : IsProperFunction g) (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hcq : ∃ a ∈ intrinsicInterior ℝ (effectiveDomain f),
      A a ∈ intrinsicInterior ℝ (effectiveDomain g))
    {p : H} (hp : IsMinOn (fun x => f x + g (A x)) univ p) :
    ∃ z, fenchelGap f g A.toLinearMap p z = 0 := by
  have he : (⨅ x, f x + g (A x)) = f p + g (A p) :=
    le_antisymm (iInf_le (fun x => f x + g (A x)) p) (le_iInf (isMinOn_univ_iff.mp hp))
  have hfin : (⨅ x, f x + g (A x)) ≠ ⊥ := by
    rw [he]
    exact EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot _, hg.ne_bot _⟩
  obtain ⟨z, hz⟩ := exists_fenchelDual_eq_of_ri A.toLinearMap hf hg hcf hcg hcq hfin
  refine ⟨z, le_antisymm ?_ (fenchelGap_nonneg _ hf hg _ _)⟩
  exact EReal.sub_nonpos.mpr (hz.trans he).symm.le

structure IsDualGradientData (f : H → EReal) (g : K → EReal) (μ : ℝ) : Prop where
  proper : IsProperFunction f
  closed : LowerSemicontinuous f
  strong : IsStronglyConvex f μ
  pos : 0 < μ
  proper_g : IsProperFunction g
  convex_g : Convex ℝ (realEpigraph g)
  closed_g : LowerSemicontinuous g

namespace IsDualGradientData

variable (h : IsDualGradientData f g μ) {p : H} {y z : K} {ε : ℝ}

include h

theorem coe_dualObjective (A : H →L[ℝ] K) (hy : y ∈ effectiveDomain (fenchelConjugate g)) :
    (dualObjective f g A y : EReal) = -fenchelDual f g A.toLinearMap y := by
  have hf : (-A.adjoint) y ∈ effectiveDomain (fenchelConjugate f) := by
    rw [h.strong.domain_fenchelConjugate h.proper h.closed h.pos]; exact mem_univ _
  rw [dualObjective, compositeValue, conjugateObjective, EReal.coe_add,
    EReal.coe_toReal hf (h.proper.fenchelConjugate_ne_bot _),
    EReal.coe_toReal hy (h.proper_g.fenchelConjugate_ne_bot _), fenchelDual,
    ← EReal.neg_add (.inl (h.proper.fenchelConjugate_ne_bot _))
      (.inr (h.proper_g.fenchelConjugate_ne_bot _)), neg_neg]
  rfl

theorem fenchelDual_eq_of_gap_eq_zero (hs : fenchelGap f g A.toLinearMap p z = 0) :
    fenchelDual f g A.toLinearMap z = f p + g (A p) :=
  le_antisymm ((fenchelWeakDuality _ h.proper h.proper_g z).trans
    (iInf_le (fun x => f x + g (A x)) p)) (EReal.sub_nonpos.mp hs.le)

theorem dual_minimizer (hs : fenchelGap f g A.toLinearMap p z = 0) :
    z ∈ minimizers (dualObjective f g A) (effectiveDomain (fenchelConjugate g)) := by
  have hz := ((fenchelGap_eq_zero_iff _ h.proper h.proper_g).mp hs).2
  have hz' : z ∈ effectiveDomain (fenchelConjugate g) :=
    ((mem_convexSubdiff_iff_mem_convexSubdiff_conjugate h.proper_g h.convex_g h.closed_g
      _ _).mp hz).1
  refine ⟨hz', isMinOn_iff.mpr fun y hy => ?_⟩
  rw [← EReal.coe_le_coe_iff, h.coe_dualObjective A hz', h.coe_dualObjective A hy,
    EReal.neg_le_neg_iff, h.fenchelDual_eq_of_gap_eq_zero hs]
  exact (fenchelWeakDuality _ h.proper h.proper_g y).trans (iInf_le (fun x => f x + g (A x)) p)

theorem dualObjective_sub_eq_gap (hs : fenchelGap f g A.toLinearMap p z = 0)
    (hy : y ∈ effectiveDomain (fenchelConjugate g)) :
    ↑(dualObjective f g A y - dualObjective f g A z : ℝ) = fenchelGap f g A.toLinearMap p y := by
  rw [EReal.coe_sub, h.coe_dualObjective A hy, h.coe_dualObjective A (h.dual_minimizer hs).1,
    h.fenchelDual_eq_of_gap_eq_zero hs, sub_eq_add_neg, neg_neg, add_comm, fenchelGap,
    sub_eq_add_neg]
  rfl

theorem dualRecovery_sq_le (hs : fenchelGap f g A.toLinearMap p z = 0)
    (hy : y ∈ effectiveDomain (fenchelConjugate g)) :
    μ / 2 * ‖dualRecovery f A y - p‖ ^ 2 ≤ dualObjective f g A y - dualObjective f g A z := by
  rw [← EReal.coe_le_coe_iff, h.dualObjective_sub_eq_gap hs hy,
    fenchelGap_eq_add _ h.proper h.proper_g, norm_sub_rev]
  exact (h.strong.quadratic_le_fenchelYoungGap h.proper
    (h.strong.dualRecovery_subgradient h.proper h.closed h.pos A y) p).trans
      (le_add_of_nonneg_right (fenchelYoungGap_nonneg h.proper_g _ _))

theorem dualRecovery_le (hs : fenchelGap f g A.toLinearMap p z = 0)
    (hy : y ∈ effectiveDomain (fenchelConjugate g)) :
    ‖dualRecovery f A y - p‖ ≤ √(2 * (dualObjective f g A y - dualObjective f g A z) / μ) := by
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ h.pos]
  linarith only [h.dualRecovery_sq_le hs hy]

theorem dualRecovery_eq (hs : fenchelGap f g A.toLinearMap p z = 0) :
    dualRecovery f A z = p := by
  have hdist := h.dualRecovery_le hs (h.dual_minimizer hs).1
  simpa [sub_eq_zero] using hdist

theorem certificate (hs : fenchelGap f g A.toLinearMap p z = 0) {x : H}
    (hgap : fenchelGap f g A.toLinearMap x y ≤ (ε : EReal)) :
    f x + g (A x) - (f p + g (A p)) ≤ (ε : EReal) ∧
      fenchelDual f g A.toLinearMap z - fenchelDual f g A.toLinearMap y ≤ (ε : EReal) ∧
      ‖x - p‖ ≤ √(2 * ε / μ) := by
  have hprim : f x + g (A x) - (f p + g (A p)) ≤ (ε : EReal) :=
    (EReal.sub_le_sub le_rfl ((fenchelWeakDuality _ h.proper h.proper_g y).trans
      (iInf_le (fun a => f a + g (A a)) p))).trans hgap
  refine ⟨hprim, (EReal.sub_le_sub ((fenchelWeakDuality _ h.proper h.proper_g z).trans
      (iInf_le (fun a => f a + g (A a)) x)) le_rfl).trans hgap, ?_⟩
  have hg : fenchelGap f g A.toLinearMap x z ≤ (ε : EReal) := by
    rw [fenchelGap, h.fenchelDual_eq_of_gap_eq_zero hs]
    exact hprim
  rw [fenchelGap_eq_add _ h.proper h.proper_g] at hg
  have hq := h.strong.quadratic_le_fenchelYoungGap h.proper
    ((fenchelGap_eq_zero_iff _ h.proper h.proper_g).mp hs).1 x
  have hd := hq.trans ((le_add_of_nonneg_right (fenchelYoungGap_nonneg h.proper_g _ _)).trans hg)
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ h.pos]
  linarith only [EReal.coe_le_coe_iff.mp hd]

theorem fenchelGap_dualRecovery (A : H →L[ℝ] K) (y : K) :
    fenchelGap f g A.toLinearMap (dualRecovery f A y) y =
      fenchelYoungGap g (A (dualRecovery f A y)) y := by
  have he := (fenchelYoung_eq_iff h.proper _ _).mpr
    (h.strong.dualRecovery_subgradient h.proper h.closed h.pos A y)
  rw [fenchelGap_eq_add _ h.proper h.proper_g]
  change fenchelYoungGap f _ (-(A.adjoint y)) + _ = _
  rw [fenchelYoungGap, ← he, EReal.sub_self (EReal.coe_ne_top _) (EReal.coe_ne_bot _), zero_add]
  rfl

theorem fenchelGap_dualRecovery_le (hs : fenchelGap f g A.toLinearMap p z = 0)
    (hdom : effectiveDomain g = univ) (hlip : LipschitzWith M (fun z => (g z).toReal))
    (hy : y ∈ effectiveDomain (fenchelConjugate g)) :
    let δ := dualObjective f g A y - dualObjective f g A z
    fenchelGap f g A.toLinearMap (dualRecovery f A y) y ≤
      ↑(δ + 2 * M * ‖A‖ * √(2 * δ / μ) : ℝ) := by
  intro δ
  let x := dualRecovery f A y
  have hδ : fenchelYoungGap g (A p) y ≤ (δ : EReal) := by
    rw [h.dualObjective_sub_eq_gap hs hy, fenchelGap_eq_add _ h.proper h.proper_g]
    exact le_add_of_nonneg_left (fenchelYoungGap_nonneg h.proper _ _)
  have hi := inner_le_of_mem_domain_conjugate h.proper_g hdom hlip hy (A p - A x)
  rw [inner_sub_right, norm_sub_rev, ← map_sub] at hi
  have hL := hlip.norm_sub_le (A x) (A p)
  rw [Real.norm_eq_abs, ← map_sub] at hL
  have hA := (A.le_opNorm (x - p)).trans
    (mul_le_mul_of_nonneg_left (h.dualRecovery_le hs hy) (norm_nonneg A))
  have hcoe (u : K) : fenchelYoungGap g u y =
      ↑((g u).toReal + (fenchelConjugate g y).toReal - ⟪y, u⟫ : ℝ) := by
    rw [fenchelYoungGap, EReal.coe_sub, EReal.coe_add, h.proper_g.coe_toReal (by simp [hdom]),
      EReal.coe_toReal hy (h.proper_g.fenchelConjugate_ne_bot y)]
  rw [hcoe, EReal.coe_le_coe_iff] at hδ
  rw [h.fenchelGap_dualRecovery, hcoe, EReal.coe_le_coe_iff]
  linarith only [hi, (le_abs_self _).trans hL, hδ, mul_le_mul_of_nonneg_left hA M.coe_nonneg]

end IsDualGradientData

end Optimlib
