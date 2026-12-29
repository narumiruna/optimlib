/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Optimlib.Convex.LogSumExp
public import Optimlib.Problem.Reformulation

/-!
# Geometric programs in logarithmic coordinates

On the positive orthant, taking logarithms turns monomials into affine functions
and posynomials into log-sum-exp of affine functions. The logarithm preserves
minimizers. For infima, zero must be treated separately from positive values.
-/

@[expose] public section

set_option autoImplicit false

open Real Set

namespace Optimlib

/-- A positive coefficient and one real exponent for each variable. -/
structure Monomial (ι : Type*) where
  coeff : ℝ
  coeff_pos : 0 < coeff
  exponent : ι → ℝ

/-- Each posynomial has its own nonempty finite family of terms. -/
structure Posynomial (ι : Type*) where
  Index : Type
  [fintype : Fintype Index]
  [nonempty : Nonempty Index]
  term : Index → Monomial ι

attribute [instance] Posynomial.fintype Posynomial.nonempty

variable {ι : Type*} [Fintype ι]

namespace Monomial

variable (m : Monomial ι)

noncomputable def eval (x : ι → ℝ) : ℝ := m.coeff * ∏ i, x i ^ m.exponent i

theorem eval_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i) : 0 < m.eval x :=
  mul_pos m.coeff_pos (Finset.prod_pos fun i _ => rpow_pos_of_pos (hx i) _)

/-- The affine function used for a monomial equality in log coordinates. -/
noncomputable def logAffine : (ι → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ (log m.coeff) +
    (∑ i, m.exponent i • (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)).toAffineMap

theorem logAffine_apply (y : ι → ℝ) :
    m.logAffine y = log m.coeff + ∑ i, m.exponent i * y i := by
  change log m.coeff + (∑ i, m.exponent i • (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)) y = _
  rw [LinearMap.sum_apply]
  rfl

theorem log_eval_exp (y : ι → ℝ) : log (m.eval (exp ∘ y)) = m.logAffine y := by
  have h (i : ι) (_ : i ∈ Finset.univ) : (exp ∘ y) i ^ m.exponent i ≠ 0 :=
    (rpow_pos_of_pos (exp_pos _) _).ne'
  rw [eval, log_mul m.coeff_pos.ne' (Finset.prod_ne_zero_iff.mpr h), log_prod h, logAffine_apply]
  simp only [Function.comp_apply, log_rpow (exp_pos _), log_exp]

end Monomial

namespace Posynomial

variable (p : Posynomial ι)

noncomputable def eval (x : ι → ℝ) : ℝ := ∑ j, (p.term j).eval x

theorem eval_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i) : 0 < p.eval x :=
  Finset.sum_pos (fun j _ => (p.term j).eval_pos hx) Finset.univ_nonempty

/-- Pack the affine functions into the Euclidean space used by `logSumExp`. -/
noncomputable def logTerms : (ι → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ p.Index :=
  (WithLp.linearEquiv 2 ℝ (p.Index → ℝ)).symm.toLinearMap.toAffineMap.comp
    (AffineMap.pi fun j => (p.term j).logAffine)

theorem logTerms_apply (y : ι → ℝ) (j : p.Index) :
    p.logTerms y j = (p.term j).logAffine y := rfl

noncomputable def logEval (y : ι → ℝ) : ℝ := logSumExp (p.logTerms y)

theorem log_eval_exp (y : ι → ℝ) : log (p.eval (exp ∘ y)) = p.logEval y := by
  unfold eval logEval logSumExp
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [logTerms_apply, ← Monomial.log_eval_exp]
  exact (exp_log ((p.term j).eval_pos (x := exp ∘ y) fun _ => exp_pos _)).symm

/-- Applies both to the objective and to each inequality row. -/
theorem convexOn_logEval : ConvexOn ℝ univ p.logEval :=
  convexOn_logSumExp.comp_affineMap p.logTerms

end Posynomial

/-- Inequality and equality families may be empty. -/
structure GeometricProgram (ι κ ν : Type*) where
  objective : Posynomial ι
  ineq : κ → Posynomial ι
  eqn : ν → Monomial ι

namespace GeometricProgram

variable {κ ν : Type*} (P : GeometricProgram ι κ ν)

def feasible : Set (ι → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ (∀ k, (P.ineq k).eval x ≤ 1) ∧ (∀ j, (P.eqn j).eval x = 1)}

def logFeasible : Set (ι → ℝ) :=
  {y | (∀ k, (P.ineq k).logEval y ≤ 0) ∧ (∀ j, (P.eqn j).logAffine y = 0)}

theorem convex_logFeasible : Convex ℝ P.logFeasible := by
  intro y hy z hz a b ha hb hab
  constructor
  · intro k
    have h := (P.ineq k).convexOn_logEval.convex_le 0
    exact (h ⟨mem_univ y, hy.1 k⟩ ⟨mem_univ z, hz.1 k⟩ ha hb hab).2
  · intro j
    rw [Convex.combo_affine_apply hab, hy.2 j, hz.2 j, smul_zero, smul_zero, add_zero]

theorem mem_logFeasible_iff (y : ι → ℝ) : y ∈ P.logFeasible ↔ exp ∘ y ∈ P.feasible := by
  have hy : ∀ i, 0 < (exp ∘ y) i := fun _ => exp_pos _
  simp only [logFeasible, feasible, mem_ofPred_eq, and_iff_right hy,
    ← Posynomial.log_eval_exp, ← Monomial.log_eval_exp]
  refine and_congr (forall_congr' fun k => ?_) (forall_congr' fun j => ?_)
  · rw [log_le_iff_le_exp ((P.ineq k).eval_pos hy), exp_zero]
  · rw [← exp_eq_exp, exp_log ((P.eqn j).eval_pos hy), exp_zero]

omit [Fintype ι] in
theorem exp_comp_log {x : ι → ℝ} (hx : ∀ i, 0 < x i) : exp ∘ (log ∘ x) = x :=
  funext fun i => exp_log (hx i)

theorem log_mem_logFeasible_iff {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    log ∘ x ∈ P.logFeasible ↔ x ∈ P.feasible := by
  rw [P.mem_logFeasible_iff, exp_comp_log hx]

theorem invOn_log_exp : InvOn (fun x => log ∘ x) (fun y => exp ∘ y) P.logFeasible P.feasible :=
  ⟨fun y _ => funext fun i => log_exp (y i), fun _ hx => exp_comp_log hx.1⟩

theorem exp_image_logFeasible : (fun y => exp ∘ y) '' P.logFeasible = P.feasible := by
  have h : MapsTo (fun x => log ∘ x) P.feasible P.logFeasible :=
    fun _ hx => (P.log_mem_logFeasible_iff hx.1).mpr hx
  exact (P.invOn_log_exp.2.surjOn h).image_eq_of_mapsTo fun y => (P.mem_logFeasible_iff y).mp

theorem mem_logMinimizers_iff (y : ι → ℝ) :
    y ∈ minimizers P.objective.logEval P.logFeasible ↔
      exp ∘ y ∈ minimizers P.objective.eval P.feasible := by
  have hm : StrictMonoOn log (P.objective.eval '' P.feasible) := by
    apply strictMonoOn_log.mono
    rintro _ ⟨x, hx, rfl⟩
    exact P.objective.eval_pos hx.1
  rw [mem_minimizers_iff_of_image_eq (f := log ∘ P.objective.eval) P.exp_image_logFeasible
      (fun z _ => (P.objective.log_eval_exp z).symm), minimizers_comp_strictMonoOn hm,
    P.mem_logFeasible_iff]
  exact and_iff_right_of_imp fun h => h.1

theorem log_mem_logMinimizers_iff {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    log ∘ x ∈ minimizers P.objective.logEval P.logFeasible ↔
      x ∈ minimizers P.objective.eval P.feasible := by
  rw [P.mem_logMinimizers_iff, exp_comp_log hx]

/-- Real lower bounds transfer in both directions, without an optimizer. -/
theorem le_optimalValue_log_iff (r : ℝ) :
    (r : EReal) ≤ optimalValue P.objective.logEval P.logFeasible ↔
      (exp r : EReal) ≤ optimalValue P.objective.eval P.feasible := by
  rw [optimalValue_eq_of_image_eq (f := log ∘ P.objective.eval) P.exp_image_logFeasible
      (fun y _ => (P.objective.log_eval_exp y).symm)]
  simp only [le_optimalValue_iff, EReal.coe_le_coe_iff, Function.comp_apply]
  exact forall_congr' fun x => forall_congr' fun hx =>
    le_log_iff_exp_le (P.objective.eval_pos hx.1)

theorem optimalValues_of_infeasible (h : P.feasible = ∅) :
    optimalValue P.objective.eval P.feasible = ⊤ ∧
      optimalValue P.objective.logEval P.logFeasible = ⊤ := by
  have he : P.logFeasible = ∅ := image_eq_empty.mp (P.exp_image_logFeasible.trans h)
  simp [h, he]

theorem optimalValue_log_of_pos {p : ℝ} (hp : 0 < p)
    (hv : optimalValue P.objective.eval P.feasible = (p : EReal)) :
    optimalValue P.objective.logEval P.logFeasible = (log p : EReal) := by
  have h (r : ℝ) : (r : EReal) ≤ optimalValue P.objective.logEval P.logFeasible ↔ r ≤ log p := by
    rw [P.le_optimalValue_log_iff, hv, EReal.coe_le_coe_iff, le_log_iff_exp_le hp]
  refine le_antisymm ?_ ((h _).mpr le_rfl)
  by_contra! ht
  obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real ht
  exact (EReal.coe_lt_coe_iff.mp hr).not_ge ((h r).mp hr'.le)

/-- A zero infimum is not attained. The log problem is unbounded below. -/
theorem optimalValue_log_of_zero (hv : optimalValue P.objective.eval P.feasible = 0) :
    optimalValue P.objective.logEval P.logFeasible = ⊥ := by
  apply eq_bot_iff.mpr
  by_contra! ht
  obtain ⟨r, _, hr⟩ := EReal.exists_between_coe_real ht
  have h := (P.le_optimalValue_log_iff r).mp hr.le
  rw [hv] at h
  exact (EReal.coe_pos.mpr (exp_pos r)).not_ge h

/-- Positivity excludes negative infima, and a feasible point excludes `⊤`. -/
theorem optimalValue_cases :
    P.feasible = ∅ ∨ optimalValue P.objective.eval P.feasible = 0 ∨
      ∃ p : ℝ, 0 < p ∧ optimalValue P.objective.eval P.feasible = (p : EReal) := by
  have h : 0 ≤ optimalValue P.objective.eval P.feasible :=
    le_optimalValue_iff.mpr fun _ hx => EReal.coe_nonneg.mpr (P.objective.eval_pos hx.1).le
  cases hv : optimalValue P.objective.eval P.feasible using EReal.rec with
  | bot =>
    rw [hv] at h
    exact (EReal.zero_ne_bot (eq_bot_iff.mpr h)).elim
  | coe p =>
    rw [hv, EReal.coe_nonneg] at h
    rcases h.eq_or_lt with he | hp
    · exact Or.inr (Or.inl (by rw [← he, EReal.coe_zero]))
    · exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
  | top =>
    left
    refine eq_empty_of_forall_notMem fun x hx => ?_
    exact EReal.coe_ne_top _ (eq_top_iff.mpr (hv ▸ optimalValue_le P.objective.eval hx))

end GeometricProgram

end Optimlib
