/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Optimality.ConstraintQualification
import Optimlib.Cone.Farkas

/-!
# First-order optimality for smooth nonlinear programs

Farkas' lemma converts the directional condition on the linearized cone to KKT
multipliers. Equality gradients enter the generating family with both signs.
-/

public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.NLP

variable {X ι κ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [Fintype ι] [Fintype κ]
variable {f : X → ℝ} {g : ι → X → ℝ} {h : κ → X → ℝ} {x : X}

private theorem exists_nonneg_combination (v : ι → X) (b : X)
    (hd : ∀ d : X, (∀ i, ⟪v i, d⟫ ≤ 0) → ⟪b, d⟫ ≤ 0) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • v i = b := by
  classical
  let A : EuclideanSpace ℝ ι →L[ℝ] X := (Fintype.linearCombination ℝ v).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).toContinuousLinearMap
  have hA (i : ι) : A (EuclideanSpace.single i 1) = v i := by
    change Fintype.linearCombination ℝ v (Pi.single i 1) = _
    rw [Fintype.linearCombination_apply_single, one_smul]
  suffices ∃ z, 0 ≤ z ∧ A z = b by
    obtain ⟨z, hz, hb⟩ := this
    exact ⟨z.ofLp, hz, hb⟩
  apply (farkas_iff A b).mpr
  intro y hy
  rw [← neg_nonpos, ← inner_neg_right]
  apply hd
  intro i
  rw [inner_neg_right, neg_nonpos, ← hA i, ← A.adjoint_inner_right,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  exact hy i

/-- The linearized directional condition gives KKT multipliers without any further
constraint qualification. The role of a qualification is to obtain this condition. -/
theorem exists_kkt_of_linearizedCone (hx : x ∈ feasibleSet g h)
    (hdir : ∀ d ∈ linearizedCone g h x, 0 ≤ ⟪gradient f x, d⟫) :
    ∃ μ ν, KKT f g h x μ ν := by
  classical
  let u := fun i => if i ∈ activeSet g x then gradient (g i) x else 0
  let v : ι ⊕ κ ⊕ κ → X := Sum.elim u
    (Sum.elim (fun j => gradient (h j) x) (fun j => -gradient (h j) x))
  have hd (d : X) (hv : ∀ i, ⟪v i, d⟫ ≤ 0) : ⟪-gradient f x, d⟫ ≤ 0 := by
    rw [inner_neg_left, neg_nonpos]
    apply hdir
    constructor
    · intro i hi
      simpa [v, u, hi] using hv (.inl i)
    · intro j
      refine le_antisymm (hv (.inr (.inl j))) ?_
      simpa [v] using hv (.inr (.inr j))
  obtain ⟨c, hc, he⟩ := exists_nonneg_combination v _ hd
  let μ := fun i => if i ∈ activeSet g x then c (.inl i) else 0
  let ν := fun j => c (.inr (.inl j)) - c (.inr (.inr j))
  refine ⟨μ, ν, hx, ?_, ?_, ?_⟩
  · intro i
    exact ite_nonneg (hc _) le_rfl
  · intro i
    by_cases hi : i ∈ activeSet g x
    · exact mul_eq_zero_of_right _ hi
    · simp [μ, hi]
  · have hu (i : ι) : μ i • gradient (g i) x = c (.inl i) • u i := by
      by_cases hi : i ∈ activeSet g x <;> simp [μ, u, hi]
    rw [add_assoc, add_comm, ← eq_neg_iff_add_eq_zero, ← he]
    simp only [Fintype.sum_sum_type, v, Sum.elim_inl, Sum.elim_inr, hu, ν, sub_smul,
      smul_neg, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    rw [sub_eq_add_neg]

/-- KKT necessity under MFCQ. Only the equalities need continuous differentiability;
the objective and inequalities need to be differentiable at the point. -/
theorem MFCQ.exists_kkt (hq : MFCQ g h x) (hx : x ∈ feasibleSet g h)
    (hmin : IsLocalMinOn f (feasibleSet g h) x) (hf : DifferentiableAt ℝ f x)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hh : ∀ j, ContDiffAt ℝ 1 (h j) x) :
    ∃ μ ν, KKT f g h x μ ν := by
  apply exists_kkt_of_linearizedCone hx
  rw [← hq.posTangentConeAt_eq_linearizedCone hx hg hh]
  intro d hd
  rw [inner_gradient_left]
  exact hmin.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt hd

variable {μ μ' : ι → ℝ} {ν ν' : κ → ℝ}

/-- Inactive inequalities have zero multiplier. -/
theorem KKT.eq_zero_of_not_active (hk : KKT f g h x μ ν) {i : ι} (hi : i ∉ activeSet g x) :
    μ i = 0 :=
  (mul_eq_zero.mp (hk.complementary i)).resolve_right hi

private theorem KKT.test_direction (hk : KKT f g h x μ ν) {d : X} {a : ι → ℝ} {b : κ → ℝ}
    (hg : ∀ i ∈ activeSet g x, ⟪gradient (g i) x, d⟫ = a i)
    (hh : ∀ j, ⟪gradient (h j) x, d⟫ = b j) :
    ⟪gradient f x, d⟫ + ∑ i, μ i * a i + ∑ j, ν j * b j = 0 := by
  have he (i : ι) : μ i * ⟪gradient (g i) x, d⟫ = μ i * a i := by
    by_cases hi : i ∈ activeSet g x
    · rw [hg i hi]
    · rw [hk.eq_zero_of_not_active hi, zero_mul, zero_mul]
  simpa only [inner_add_left, sum_inner, real_inner_smul_left, he, hh, inner_zero_left] using
    congrArg (fun z => ⟪z, d⟫) hk.stationarity

/-- At an LICQ point the KKT multipliers, if they exist, are unique. -/
theorem LICQ.kkt_unique (hq : LICQ g h x) (hk : KKT f g h x μ ν)
    (hk' : KKT f g h x μ' ν') : μ = μ' ∧ ν = ν' := by
  classical
  have test (a : ι → ℝ) (b : κ → ℝ) :
      ∑ i, μ i * a i + ∑ j, ν j * b j = ∑ i, μ' i * a i + ∑ j, ν' j * b j := by
    obtain ⟨d, hg, hh⟩ := hq.exists_direction a b
    apply add_left_cancel (a := ⟪gradient f x, d⟫)
    rw [← add_assoc, ← add_assoc, hk.test_direction hg hh, hk'.test_direction hg hh]
  constructor
  · funext i
    simpa [mul_ite] using test (fun k => if k = i then 1 else 0) 0
  · funext j
    simpa [mul_ite] using test 0 (fun k => if k = j then 1 else 0)

/-- A local minimizer satisfying LICQ has a unique pair of KKT multipliers. -/
theorem LICQ.existsUnique_kkt (hq : LICQ g h x) (hx : x ∈ feasibleSet g h)
    (hmin : IsLocalMinOn f (feasibleSet g h) x) (hf : DifferentiableAt ℝ f x)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hh : ∀ j, ContDiffAt ℝ 1 (h j) x) :
    ∃! p : (ι → ℝ) × (κ → ℝ), KKT f g h x p.1 p.2 := by
  obtain ⟨μ, ν, hk⟩ := hq.mfcq.exists_kkt hx hmin hf hg hh
  refine ⟨(μ, ν), hk, fun _ hk' => ?_⟩
  obtain ⟨hμ, hν⟩ := hq.kkt_unique hk' hk
  exact Prod.ext hμ hν

end Optimlib.NLP
