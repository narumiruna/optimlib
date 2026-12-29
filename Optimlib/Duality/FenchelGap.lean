module

public import Optimlib.Convex.EpsilonSubdiff
public import Optimlib.Convex.StrongSubdiff
public import Optimlib.Duality.Fenchel

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → EReal} {ε μ : ℝ}

theorem fenchelConjugate_zero (f : H → EReal) : fenchelConjugate f 0 = -(⨅ x, f x) := by
  simp only [fenchelConjugate, inner_zero_left, EReal.coe_zero, zero_sub]
  refine le_antisymm (iSup_le fun x => EReal.neg_le_neg_iff.mpr (iInf_le f x)) ?_
  exact EReal.neg_le.mpr (le_iInf fun x => EReal.neg_le.mpr (le_iSup (fun z => -f z) x))

noncomputable def fenchelYoungGap (f : H → EReal) (x u : H) : EReal :=
  f x + fenchelConjugate f u - (⟪u, x⟫ : EReal)

theorem fenchelYoungGap_nonneg (hf : IsProperFunction f) (x u : H) :
    0 ≤ fenchelYoungGap f x u :=
  (EReal.sub_nonneg (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))).mpr
    (fenchelYoung hf x u)

theorem fenchelYoungGap_le_iff (hf : IsProperFunction f) {x u : H} :
    fenchelYoungGap f x u ≤ (ε : EReal) ↔ u ∈ epsilonSubdiff f x ε := by
  rw [fenchelYoungGap, EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _)), mem_epsilonSubdiff_iff_fenchelYoung hf, EReal.coe_add,
    add_comm (ε : EReal)]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [FiniteDimensional ℝ H] [FiniteDimensional ℝ K] {g : K → EReal}

noncomputable def fenchelGap (f : H → EReal) (g : K → EReal) (A : H →ₗ[ℝ] K)
    (x : H) (y : K) : EReal :=
  f x + g (A x) - fenchelDual f g A y

theorem fenchelGap_eq_add (A : H →ₗ[ℝ] K) (hf : IsProperFunction f) (hg : IsProperFunction g)
    (x : H) (y : K) : fenchelGap f g A x y =
      fenchelYoungGap f x (-(A.adjoint y)) + fenchelYoungGap g (A x) y := by
  rw [fenchelGap, fenchelDual, ← EReal.neg_add (.inl (hf.fenchelConjugate_ne_bot _))
    (.inr (hg.fenchelConjugate_ne_bot _)), sub_eq_add_neg, neg_neg, add_add_add_comm,
    fenchelYoungGap, fenchelYoungGap, ← EReal.add_sub_add_comm (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _)), inner_neg_left, LinearMap.adjoint_inner_left, ← EReal.coe_add,
    neg_add_cancel, EReal.coe_zero, sub_zero]

theorem fenchelGap_nonneg (A : H →ₗ[ℝ] K) (hf : IsProperFunction f) (hg : IsProperFunction g)
    (x : H) (y : K) : 0 ≤ fenchelGap f g A x y := by
  rw [fenchelGap_eq_add A hf hg]
  exact add_nonneg (fenchelYoungGap_nonneg hf _ _) (fenchelYoungGap_nonneg hg _ _)

theorem fenchelGap_le_iff {A : H →ₗ[ℝ] K} {x : H} {y : K} :
    fenchelGap f g A x y ≤ (ε : EReal) ↔ f x + g (A x) ≤ fenchelDual f g A y + ε := by
  rw [fenchelGap, EReal.sub_le_iff_le_add (.inr (EReal.coe_ne_top _))
    (.inr (EReal.coe_ne_bot _)), add_comm (ε : EReal)]

private theorem split_error {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b ≤ (ε : EReal) ↔ ∃ δ η : ℝ, 0 ≤ δ ∧ 0 ≤ η ∧ δ + η = ε ∧ a ≤ δ ∧ b ≤ η := by
  constructor
  · intro h
    have hle := (le_add_of_nonneg_right hb : a ≤ a + b).trans h
    have he := EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hle)
      (ne_bot_of_le_ne_bot EReal.zero_ne_bot ha)
    refine ⟨a.toReal, ε - a.toReal, EReal.coe_nonneg.mp (ha.trans he.ge),
      sub_nonneg.mpr (EReal.coe_le_coe_iff.mp (he.le.trans hle)), add_sub_cancel _ _, he.ge, ?_⟩
    rw [EReal.coe_sub, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _)), he, add_comm]
    exact h
  · rintro ⟨δ, η, _, _, rfl, ha', hb'⟩
    rw [EReal.coe_add]
    exact add_le_add ha' hb'

theorem fenchelGap_le_iff_exists_epsilonSubdiff (A : H →ₗ[ℝ] K) (hf : IsProperFunction f)
    (hg : IsProperFunction g) {x : H} {y : K} :
    fenchelGap f g A x y ≤ (ε : EReal) ↔ ∃ δ η : ℝ, 0 ≤ δ ∧ 0 ≤ η ∧ δ + η = ε ∧
      -(A.adjoint y) ∈ epsilonSubdiff f x δ ∧ y ∈ epsilonSubdiff g (A x) η := by
  rw [fenchelGap_eq_add A hf hg, split_error (fenchelYoungGap_nonneg hf _ _)
    (fenchelYoungGap_nonneg hg _ _)]
  simp only [fenchelYoungGap_le_iff hf, fenchelYoungGap_le_iff hg]

theorem fenchelGap_eq_zero_iff (A : H →ₗ[ℝ] K) (hf : IsProperFunction f) (hg : IsProperFunction g)
    {x : H} {y : K} : fenchelGap f g A x y = 0 ↔
      -(A.adjoint y) ∈ convexSubdiff f x ∧ y ∈ convexSubdiff g (A x) := by
  rw [le_antisymm_iff, and_iff_left (fenchelGap_nonneg A hf hg x y), ← EReal.coe_zero,
    fenchelGap_le_iff_exists_epsilonSubdiff A hf hg]
  constructor
  · rintro ⟨δ, η, hδ, hη, he, h⟩
    simpa only [show δ = 0 by linarith, show η = 0 by linarith, epsilonSubdiff_zero] using h
  · intro h
    exact ⟨0, 0, le_rfl, le_rfl, add_zero _, by simpa only [epsilonSubdiff_zero] using h⟩

theorem primal_sub_iInf_le_fenchelGap (A : H →ₗ[ℝ] K) (hf : IsProperFunction f)
    (hg : IsProperFunction g) (x : H) (y : K) :
    f x + g (A x) - (⨅ z, f z + g (A z)) ≤ fenchelGap f g A x y :=
  EReal.sub_le_sub le_rfl (fenchelWeakDuality A hf hg y)

theorem iSup_sub_dual_le_fenchelGap (A : H →ₗ[ℝ] K) (hf : IsProperFunction f)
    (hg : IsProperFunction g) (x : H) (y : K) :
    (⨆ v, fenchelDual f g A v) - fenchelDual f g A y ≤ fenchelGap f g A x y :=
  EReal.sub_le_sub ((iSup_le (fenchelWeakDuality A hf hg)).trans
    (iInf_le (fun z => f z + g (A z)) x)) le_rfl

theorem exists_fenchelDual_eq_of_ri (A : H →ₗ[ℝ] K) (hf : IsProperFunction f)
    (hg : IsProperFunction g) (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hcq : ∃ a ∈ intrinsicInterior ℝ (effectiveDomain f),
      A a ∈ intrinsicInterior ℝ (effectiveDomain g))
    (hfin : (⨅ x, f x + g (A x)) ≠ ⊥) : ∃ y, fenchelDual f g A y = ⨅ x, f x + g (A x) := by
  have ht : fenchelConjugate (f + g ∘ A.toContinuousLinearMap) 0 ≠ ⊤ := by
    rw [fenchelConjugate_zero, Ne, EReal.neg_eq_top_iff]
    exact hfin
  obtain ⟨y, hy⟩ := exists_fenchelConjugate_add_comp_eq_of_ri A.toContinuousLinearMap
    hf hg hcf hcg hcq ht
  rw [fenchelConjugate_zero, zero_sub] at hy
  refine ⟨y, ?_⟩
  rw [fenchelDual, ← EReal.neg_add (.inl (hf.fenchelConjugate_ne_bot _))
    (.inr (hg.fenchelConjugate_ne_bot _))]
  exact (congrArg Neg.neg hy.symm).trans (neg_neg _)

theorem primal_le_iInf_add_iff_exists_fenchelGap_le (A : H →ₗ[ℝ] K) (hf : IsProperFunction f)
    (hg : IsProperFunction g) (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hcq : ∃ a ∈ intrinsicInterior ℝ (effectiveDomain f),
      A a ∈ intrinsicInterior ℝ (effectiveDomain g))
    (hfin : (⨅ z, f z + g (A z)) ≠ ⊥) (x : H) (ε : ℝ) :
    f x + g (A x) ≤ (⨅ z, f z + g (A z)) + ε ↔ ∃ y, fenchelGap f g A x y ≤ (ε : EReal) := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := exists_fenchelDual_eq_of_ri A hf hg hcf hcg hcq hfin
    exact ⟨y, fenchelGap_le_iff.mpr (by rwa [hy])⟩
  · rintro ⟨y, hy⟩
    exact (fenchelGap_le_iff.mp hy).trans (add_le_add (fenchelWeakDuality A hf hg y) le_rfl)

theorem quadratic_le_fenchelGap (A : H →ₗ[ℝ] K) (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hP : IsProperFunction (fun z => f z + g (A z)))
    (hs : IsStronglyConvex (fun z => f z + g (A z)) μ) {p : H}
    (hp : ∀ z, f p + g (A p) ≤ f z + g (A z)) (x : H) (y : K) :
    ↑(μ / 2 * ‖x - p‖ ^ 2 : ℝ) ≤ fenchelGap f g A x y := by
  have hz := (zero_mem_convexSubdiff_iff hP p).mpr (isMinOn_univ_iff.mpr hp)
  refine le_trans ?_ (EReal.sub_le_sub le_rfl ((fenchelWeakDuality A hf hg y).trans
    (iInf_le (fun z => f z + g (A z)) p)))
  rw [EReal.le_sub_iff_add_le (.inl hz.2.1) (.inl hz.1), add_comm]
  by_cases hx : f x + g (A x) = ⊤
  · rw [hx]; exact le_top
  have h := hs.quadratic_support hP hz (y := x) hx
  rw [inner_zero_left, add_zero] at h
  simpa only [EReal.coe_add, hP.coe_toReal hz.1, hP.coe_toReal (x := x) hx] using EReal.coe_le_coe h

theorem norm_sub_le_of_fenchelGap_le (A : H →ₗ[ℝ] K) (hf : IsProperFunction f)
    (hg : IsProperFunction g) (hP : IsProperFunction (fun z => f z + g (A z)))
    (hs : IsStronglyConvex (fun z => f z + g (A z)) μ) (hμ : 0 < μ) {p x : H} {y : K}
    (hp : ∀ z, f p + g (A p) ≤ f z + g (A z)) (hgap : fenchelGap f g A x y ≤ (ε : EReal)) :
    ‖x - p‖ ≤ Real.sqrt (2 * ε / μ) := by
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hμ]
  have h := (quadratic_le_fenchelGap A hf hg hP hs hp x y).trans hgap
  linarith only [EReal.coe_le_coe_iff.mp h]

end Optimlib
