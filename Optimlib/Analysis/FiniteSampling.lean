/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Optimlib.Analysis.Descent
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Uniform sampling with replacement

A history is a function `Fin N → ι` with independent uniform coordinates. `𝔼` is the
normalized finite sum. For an observation made just after draw `i`, resampling that
coordinate computes its conditional expectation given the first `i` draws. We verify
both prefix dependence and the defining identity against every prefix-dependent test.
On the full finite discrete space, measurability and integrability are automatic;
dependence on a prefix is a separate requirement.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace Optimlib

section Discrete

variable {Ω E : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- In particular this applies to a discrete space of complete histories. -/
theorem finiteSample_stronglyMeasurable [TopologicalSpace E] (X : Ω → E) :
    StronglyMeasurable X := .of_discrete

/-- This holds for any finite measure on the discrete space, including the uniform law. -/
theorem finiteSample_integrable [NormedAddCommGroup E] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → E) : Integrable X μ := .of_finite

end Discrete

variable {ι E F : Type*} {N : ℕ} {i : Fin N}

/-- `X` uses only outcomes with index strictly below `k`. -/
def PrefixAdapted (k : ℕ) (X : (Fin N → ι) → E) : Prop :=
  ∀ ω ω', (∀ j : Fin N, j.val < k → ω j = ω' j) → X ω = X ω'

theorem PrefixAdapted.update {X : (Fin N → ι) → E} (h : PrefixAdapted i.val X)
    (ω : Fin N → ι) (a : ι) : X (Function.update ω i a) = X ω :=
  h _ _ fun _ hj => Function.update_of_ne (Fin.ne_of_lt hj) _ _

/-- Using the next draw at a point determined by the past gives an adapted observation. -/
theorem PrefixAdapted.sample {X : (Fin N → ι) → E} (h : PrefixAdapted i.val X)
    (g : ι → E → F) : PrefixAdapted (i.val + 1) (fun ω => g (ω i) (X ω)) := by
  intro ω ω' hω
  dsimp only
  rw [hω i (Nat.lt_succ_self _), h ω ω' (fun j hj => hω j (Nat.lt_succ_of_lt hj))]

variable [Fintype ι]

section Mean

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform mean in a real vector space. -/
noncomputable def uniformMean (X : ι → E) : E := (Fintype.card ι : ℝ)⁻¹ • ∑ a, X a

theorem uniformMean_real (X : ι → ℝ) : uniformMean X = 𝔼 a, X a := by
  rw [uniformMean, expect_eq_sum_div_card, card_univ, smul_eq_mul, div_eq_inv_mul]

theorem uniformMean_const [Nonempty ι] (x : E) : uniformMean (fun _ : ι => x) = x := by
  rw [uniformMean, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

/-- Average over replacements of draw `i`, leaving all other coordinates fixed. -/
noncomputable def resampleMean (i : Fin N) (X : (Fin N → ι) → E) (ω : Fin N → ι) : E :=
  uniformMean fun a => X (Function.update ω i a)

theorem resampleMean_real (i : Fin N) (X : (Fin N → ι) → ℝ) (ω : Fin N → ι) :
    resampleMean i X ω = 𝔼 a, X (Function.update ω i a) := uniformMean_real _

theorem PrefixAdapted.resampleMean_adapted {X : (Fin N → ι) → E} (h : PrefixAdapted (i.val + 1) X) :
    PrefixAdapted i.val (resampleMean i X) := by
  intro ω ω' hω
  unfold resampleMean
  refine congrArg uniformMean (funext fun a => h _ _ fun j hj => ?_)
  by_cases he : j = i
  · simp [he]
  · rw [Function.update_of_ne he, Function.update_of_ne he]
    exact hω j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) (mt Fin.ext he))

theorem PrefixAdapted.resampleMean_sample {X : (Fin N → ι) → F} (h : PrefixAdapted i.val X)
    (g : ι → F → E) (ω : Fin N → ι) :
    resampleMean i (fun η => g (η i) (X η)) ω = uniformMean (fun a => g a (X ω)) := by
  simp only [resampleMean, Function.update_self, h.update]

/-- Resampling preserves the uniform law: swap the extra sample with the old draw. -/
theorem uniformMean_resampleMean [Nonempty ι] (i : Fin N) (X : (Fin N → ι) → E) :
    uniformMean (resampleMean i X) = uniformMean X := by
  let swap := fun p : (Fin N → ι) × ι => (Function.update p.1 i p.2, p.1 i)
  have hs : Function.Involutive swap := by
    rintro ⟨ω, a⟩
    simp [swap]
  calc
    _ = uniformMean (fun ω => uniformMean (fun _ : ι => X ω)) := by
      simp only [resampleMean, uniformMean, ← Finset.smul_sum]
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      exact congrArg _ (congrArg _ (Fintype.sum_equiv (hs.toPerm swap) _ _ (fun _ => rfl)))
    _ = _ := by simp only [uniformMean_const]

theorem expect_resampleMean [Nonempty ι] (i : Fin N) (X : (Fin N → ι) → ℝ) :
    (𝔼 ω, resampleMean i X ω) = 𝔼 ω, X ω := by
  simpa only [uniformMean_real] using uniformMean_resampleMean i X

/-- The conditional mean agrees with the observation against every test known before
this draw. For `PrefixAdapted (i.val + 1) X`, the mean itself is known before the draw. -/
theorem PrefixAdapted.uniformMean_smul_resampleMean [Nonempty ι] {w : (Fin N → ι) → ℝ}
    (h : PrefixAdapted i.val w) (X : (Fin N → ι) → E) :
    uniformMean (fun ω => w ω • resampleMean i X ω) = uniformMean (fun ω => w ω • X ω) := by
  refine Eq.trans ?_ (uniformMean_resampleMean i (fun ω => w ω • X ω))
  refine congrArg uniformMean (funext fun ω => ?_)
  simp only [resampleMean, h.update, uniformMean, smul_comm (w ω), smul_sum]

end Mean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {S : Set H} {f : ι → H → ℝ} {x : H}

theorem uniformMean_inner (X : ι → H) (y : H) :
    ⟪uniformMean X, y⟫ = 𝔼 a, ⟪X a, y⟫ := by
  rw [← uniformMean_real, uniformMean, uniformMean, real_inner_smul_left, sum_inner, smul_eq_mul]

/-- A pointwise norm bound implies the mean-square hypothesis. -/
theorem expect_norm_sq_le [Nonempty ι] [NormedAddCommGroup E] {X : ι → E} {G : ℝ}
    (h : ∀ a, ‖X a‖ ≤ G) :
    (𝔼 a, ‖X a‖ ^ 2) ≤ G ^ 2 :=
  expect_le univ_nonempty fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h a) 2

/-- Mean of the component objectives, with the same normalization as the sampled gradient. -/
noncomputable def uniformObjective (f : ι → H → ℝ) (x : H) : ℝ := 𝔼 a, f a x

theorem convexOn_uniformObjective [Nonempty ι] (hf : ∀ a, ConvexOn ℝ S (f a)) :
    ConvexOn ℝ S (uniformObjective f) := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  refine ⟨(hf a).1, fun x hx y hy u v hu hv huv => ?_⟩
  simp only [uniformObjective, smul_eq_mul, mul_expect, ← expect_add_distrib]
  exact expect_le_expect fun b _ => (hf b).2 hx hy hu hv huv

variable [CompleteSpace H]

/-- Differentiating a finite average commutes with taking the average. -/
theorem hasGradientAt_uniformObjective (hd : ∀ a, DifferentiableAt ℝ (f a) x) :
    HasGradientAt (uniformObjective f) (uniformMean fun a => gradient (f a) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := HasFDerivAt.fun_sum (u := univ) (fun a _ =>
    hasGradientAt_iff_hasFDerivAt.mp (hd a).hasGradientAt)
  unfold uniformObjective
  simp only [← uniformMean_real, uniformMean, smul_eq_mul, map_smul, map_sum]
  exact h.const_mul _

/-- Conditional unbiasedness at an arbitrary prefix-dependent query point. -/
theorem PrefixAdapted.resampleMean_gradient {X : (Fin N → ι) → H} (h : PrefixAdapted i.val X)
    (ω : Fin N → ι) (hd : ∀ a, DifferentiableAt ℝ (f a) (X ω)) :
    resampleMean i (fun η => gradient (f (η i)) (X η)) ω = gradient (uniformObjective f) (X ω) :=
  (h.resampleMean_sample (fun a => gradient (f a)) ω).trans
    (hasGradientAt_uniformObjective hd).gradient.symm

/-- Only a mean-square bound across the components is needed at the query point. -/
theorem PrefixAdapted.resampleMean_gradient_sq_le {X : (Fin N → ι) → H}
    (h : PrefixAdapted i.val X) (ω : Fin N → ι) {G : ℝ}
    (hG : (𝔼 a, ‖gradient (f a) (X ω)‖ ^ 2) ≤ G ^ 2) :
    resampleMean i (fun η => ‖gradient (f (η i)) (X η)‖ ^ 2) ω ≤ G ^ 2 := by
  rw [h.resampleMean_sample (fun a y => ‖gradient (f a) y‖ ^ 2), uniformMean_real]
  exact hG

end Optimlib
