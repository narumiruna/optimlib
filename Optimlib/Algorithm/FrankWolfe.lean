module

public import Optimlib.Analysis.Descent
public import Optimlib.Convex.Entropy
public import Optimlib.Problem.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Optimlib.Analysis.Convergence

@[expose] public section

set_option autoImplicit false

open Set
open scoped NNReal RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {C : Set H} {a b p v x s : H} {γ : ℝ}

structure IsLinearMinOracle (C : Set H) (u s : H) : Prop where
  mem : s ∈ C
  min : ∀ y ∈ C, ⟪u, s⟫ ≤ ⟪u, y⟫

theorem exists_linearMinOracle (hne : C.Nonempty) (hC : IsCompact C) (u : H) :
    ∃ s, IsLinearMinOracle C u s := by
  obtain ⟨s, hs, hmin⟩ := hC.exists_isMinOn hne (f := fun y => ⟪u, y⟫)
    (continuous_const.inner continuous_id).continuousOn
  exact ⟨s, hs, isMinOn_iff.mp hmin⟩

section Simplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem single_mem_probabilitySimplex (i : ι) :
    EuclideanSpace.single i 1 ∈ probabilitySimplex ι := by
  simp [mem_probabilitySimplex, EuclideanSpace.single, PiLp.single_apply, apply_ite]

theorem isLinearMinOracle_single_iff {u : EuclideanSpace ℝ ι} {i : ι} :
    IsLinearMinOracle (probabilitySimplex ι) u (EuclideanSpace.single i 1) ↔
      ∀ j, u i ≤ u j := by
  constructor
  · intro hs j
    simpa [EuclideanSpace.inner_single_right] using hs.min _ (single_mem_probabilitySimplex j)
  · intro hi
    refine ⟨single_mem_probabilitySimplex i, fun y hy => ?_⟩
    calc
      _ = ∑ j, u i * y j := by
        rw [← Finset.mul_sum, hy.2]
        simp [EuclideanSpace.inner_single_right]
      _ ≤ ∑ j, u j * y j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hi j) (hy.1 j)
      _ = _ := by simp only [PiLp.inner_apply, Real.inner_apply]

theorem exists_linearMinOracle_single [Nonempty ι] (u : EuclideanSpace ℝ ι) :
    ∃ i, IsLinearMinOracle (probabilitySimplex ι) u (EuclideanSpace.single i 1) := by
  obtain ⟨i, hi⟩ := Finite.exists_min u.ofLp
  exact ⟨i, isLinearMinOracle_single_iff.mpr hi⟩

end Simplex

noncomputable def frankWolfeStep (x s : H) (γ : ℝ) : H :=
  (1 - γ) • x + γ • s

theorem frankWolfeStep_eq (x s : H) (γ : ℝ) :
    frankWolfeStep x s γ = x + γ • (s - x) := by
  rw [frankWolfeStep, sub_smul, one_smul, smul_sub, sub_add_eq_add_sub, add_sub_assoc]

theorem frankWolfeStep_mem (hc : Convex ℝ C) (hx : x ∈ C) (hs : s ∈ C)
    (hγ : γ ∈ Icc (0 : ℝ) 1) : frankWolfeStep x s γ ∈ C :=
  hc hx hs (sub_nonneg.mpr hγ.2) hγ.1 (sub_add_cancel _ _)

variable [CompleteSpace H] {f : H → ℝ} {L : ℝ≥0} {B : ℝ}

noncomputable def frankWolfeGap (f : H → ℝ) (x s : H) : ℝ :=
  ⟪gradient f x, x - s⟫

theorem frankWolfeGap_eq (hs : IsLinearMinOracle C (gradient f x) s)
    (hv : IsLinearMinOracle C (gradient f x) v) :
    frankWolfeGap f x s = frankWolfeGap f x v := by
  simp only [frankWolfeGap, inner_sub_right, le_antisymm (hs.min _ hv.mem) (hv.min _ hs.mem)]

theorem frankWolfeGap_nonneg (hx : x ∈ C) (hs : IsLinearMinOracle C (gradient f x) s) :
    0 ≤ frankWolfeGap f x s := by
  rw [frankWolfeGap, inner_sub_right]
  exact sub_nonneg.mpr (hs.min _ hx)

theorem sub_le_frankWolfeGap (hc : ConvexOn ℝ C f) (hx : x ∈ C)
    (hd : DifferentiableAt ℝ f x) (hs : IsLinearMinOracle C (gradient f x) s) (hp : p ∈ C) :
    f x - f p ≤ frankWolfeGap f x s := by
  have h := add_inner_gradient_le_of_convexOn hc hx hp hd
  rw [inner_sub_right] at h
  rw [frankWolfeGap, inner_sub_right]
  linarith only [h, hs.min _ hp]

theorem frankWolfeGap_certificate (hc : ConvexOn ℝ C f) (hx : x ∈ C)
    (hd : DifferentiableAt ℝ f x) (hs : IsLinearMinOracle C (gradient f x) s)
    (hp : p ∈ minimizers f C) :
    0 ≤ f x - f p ∧ f x - f p ≤ frankWolfeGap f x s :=
  ⟨sub_nonneg.mpr (hp.2 hx), sub_le_frankWolfeGap hc hx hd hs hp.1⟩

theorem frankWolfeGap_eq_zero_iff (hc : ConvexOn ℝ C f) (hx : x ∈ C)
    (hd : DifferentiableAt ℝ f x) (hs : IsLinearMinOracle C (gradient f x) s) :
    frankWolfeGap f x s = 0 ↔ IsMinOn f C x := by
  constructor
  · exact fun h _ hy => sub_nonpos.mp ((sub_le_frankWolfeGap hc hx hd hs hy).trans_eq h)
  · intro h
    refine le_antisymm ?_ (frankWolfeGap_nonneg hx hs)
    rw [frankWolfeGap, ← neg_sub s x, inner_neg_right, neg_nonpos, inner_gradient_left]
    exact h.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (hc.1.segment_subset hx hs.mem))

theorem frankWolfe_descent (hc : Convex ℝ C) (hb : Bornology.IsBounded C)
    (hd : ∀ z ∈ C, DifferentiableAt ℝ f z) (hL : LipschitzOnWith L (gradient f) C)
    (hx : x ∈ C) (ha : a ∈ C) (hb' : b ∈ C) (hy : x + γ • (a - b) ∈ C) :
    f (x + γ • (a - b)) ≤ f x + γ * ⟪gradient f x, a - b⟫ +
      γ ^ 2 * ((L : ℝ) * Metric.diam C ^ 2) / 2 := by
  have hseg := hc.segment_subset hx hy
  have h := descent_lemma (fun z hz => hd z (hseg hz)) (hL.mono hseg)
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at h
  have hdia := Metric.dist_le_diam_of_mem hb ha hb'
  rw [dist_eq_norm] at hdia
  refine h.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ (L : ℝ) / 2 * (γ ^ 2 * Metric.diam C ^ 2) := by gcongr
    _ = _ := by ring

structure HasFrankWolfeCurvature (C : Set H) (f : H → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  bound : ∀ x ∈ C, ∀ s ∈ C, ∀ γ ∈ Icc (0 : ℝ) 1,
    f (frankWolfeStep x s γ) ≤ f x + γ * ⟪gradient f x, s - x⟫ + γ ^ 2 * B / 2

theorem hasFrankWolfeCurvature_of_lipschitzOnWith (hc : Convex ℝ C)
    (hb : Bornology.IsBounded C) (hd : ∀ z ∈ C, DifferentiableAt ℝ f z)
    (hL : LipschitzOnWith L (gradient f) C) :
    HasFrankWolfeCurvature C f ((L : ℝ) * Metric.diam C ^ 2) := by
  refine ⟨by positivity, fun x hx s hs γ hγ => ?_⟩
  have hy := frankWolfeStep_mem hc hx hs hγ
  rw [frankWolfeStep_eq] at hy ⊢
  exact frankWolfe_descent hc hb hd hL hx hs hx hy

theorem hasFrankWolfeCurvature_inner (C : Set H) (u : H) :
    HasFrankWolfeCurvature C (fun x => ⟪u, x⟫) 0 := by
  refine ⟨le_rfl, fun x _ s _ γ _ => ?_⟩
  have hg : HasGradientAt (fun y => ⟪u, y⟫) u x :=
    hasGradientAt_iff_hasFDerivAt.mpr (InnerProductSpace.toDual ℝ H u).hasFDerivAt
  rw [hg.gradient, frankWolfeStep_eq, inner_add_right, real_inner_smul_right,
    mul_zero, zero_div, add_zero]

noncomputable def frankWolfeStepSize (k : ℕ) : ℝ := 2 / ((k : ℝ) + 2)

theorem frankWolfeStepSize_mem (k : ℕ) : frankWolfeStepSize k ∈ Icc (0 : ℝ) 1 := by
  unfold frankWolfeStepSize
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))⟩

structure IsFrankWolfeOrbit (C : Set H) (f : H → ℝ) (x s : ℕ → H) : Prop where
  initial : x 0 ∈ C
  oracle : ∀ k, IsLinearMinOracle C (gradient f (x k)) (s k)
  update : ∀ k, x (k + 1) = frankWolfeStep (x k) (s k) (frankWolfeStepSize k)

theorem exists_frankWolfeOrbit (f : H → ℝ) (hC : IsCompact C) (ha : a ∈ C) :
    ∃ x s, x 0 = a ∧ IsFrankWolfeOrbit C f x s := by
  choose s hs using exists_linearMinOracle ⟨a, ha⟩ hC
  let x : ℕ → H := Nat.rec a fun k y =>
    frankWolfeStep y (s (gradient f y)) (frankWolfeStepSize k)
  exact ⟨x, fun k => s (gradient f (x k)), rfl, ha, fun k => hs _, fun _ => rfl⟩

namespace IsFrankWolfeOrbit

variable {x s : ℕ → H} (h : IsFrankWolfeOrbit C f x s)

include h

theorem mem (hc : Convex ℝ C) (k : ℕ) : x k ∈ C := by
  induction k with
  | zero => exact h.initial
  | succ k ih =>
    rw [h.update]
    exact frankWolfeStep_mem hc ih (h.oracle k).mem (frankWolfeStepSize_mem k)

theorem descent (hc : Convex ℝ C) (hB : HasFrankWolfeCurvature C f B) (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) - frankWolfeStepSize k * frankWolfeGap f (x k) (s k) +
      frankWolfeStepSize k ^ 2 * B / 2 := by
  rw [h.update, frankWolfeGap, ← neg_sub (s k) (x k), inner_neg_right, mul_neg, sub_neg_eq_add]
  exact hB.bound _ (h.mem hc k) _ (h.oracle k).mem _ (frankWolfeStepSize_mem k)

variable (hc : ConvexOn ℝ C f) (hd : ∀ z ∈ C, DifferentiableAt ℝ f z)

include hc hd

theorem objective_le (hB : HasFrankWolfeCurvature C f B) (hp : p ∈ C) {k : ℕ} (hk : 0 < k) :
    f (x k) - f p ≤ 2 * B / ((k : ℝ) + 2) := by
  have hstep (i : ℕ) :
      f (x (i + 1)) - f p ≤ (1 - frankWolfeStepSize i) * (f (x i) - f p) +
        frankWolfeStepSize i ^ 2 * B / 2 := by
    have hx := h.mem hc.1 i
    have hu := sub_le_frankWolfeGap hc hx (hd _ hx) (h.oracle i) hp
    linarith only [h.descent hc.1 hB i, mul_le_mul_of_nonneg_left hu (frankWolfeStepSize_mem i).1]
  have hn := hB.nonneg
  induction k, hk using Nat.le_induction with
  | base =>
    have h₀ := hstep 0
    norm_num [frankWolfeStepSize] at h₀ ⊢
    linarith only [hn, h₀]
  | succ i _ ih =>
    refine (hstep i).trans ((add_le_add_left (mul_le_mul_of_nonneg_left ih
      (sub_nonneg.mpr (frankWolfeStepSize_mem i).2)) _).trans ?_)
    rw [frankWolfeStepSize, Nat.cast_succ]
    field_simp
    linarith only [hn]

theorem mem_minimizers_of_zero_curvature (hB : HasFrankWolfeCurvature C f 0)
    {k : ℕ} (hk : 0 < k) : x k ∈ minimizers f C := by
  refine ⟨h.mem hc.1 k, fun y hy => sub_nonpos.mp ?_⟩
  simpa using h.objective_le hc hd hB hy hk

theorem exists_gap_le (hB : HasFrankWolfeCurvature C f B) {N : ℕ} (hN : 2 ≤ N) :
    ∃ k, N / 2 ≤ k ∧ k < N ∧ frankWolfeGap f (x k) (s k) ≤ 12 * B / N := by
  let m := N / 2
  let p := x N
  have hp : p ∈ C := h.mem hc.1 N
  let v (i : ℕ) := ((↑(m + i) : ℝ) + 1) / 2 * (f (x (m + i)) - f p)
  let e (i : ℕ) := frankWolfeGap f (x (m + i)) (s (m + i)) - 4 * B / N
  have hm : 0 < m := by unfold m; omega
  have hlen : 0 < N - m := by unfold m; omega
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hnn := hB.nonneg
  have hstep (i : ℕ) (_ : i < N - m) : e i ≤ v i - v (i + 1) := by
    let k := m + i
    have hk : 0 < k := Nat.add_pos_left hm i
    have hNk : (N : ℝ) ≤ 2 * ((k : ℝ) + 2) := by
      exact_mod_cast (show N ≤ 2 * (k + 2) by unfold k m; omega)
    have hu : 2 * B / ((k : ℝ) + 2) ≤ 4 * B / N := by
      rw [div_le_div_iff₀ (by positivity) hpos]
      linarith only [mul_le_mul_of_nonneg_left hNk hnn]
    have hg : frankWolfeGap f (x k) (s k) ≤
        ((k : ℝ) + 2) / 2 * (f (x k) - f (x (k + 1))) + B / (k + 2) := by
      have hdec := h.descent hc.1 hB k
      rw [frankWolfeStepSize] at hdec
      field_simp at hdec ⊢
      linarith only [hdec]
    unfold e v
    rw [← Nat.add_assoc, Nat.cast_succ]
    have hobj := h.objective_le hc hd hB hp hk
    simp only [div_eq_mul_inv] at hobj hu hg ⊢
    linarith only [hobj, hu, hg]
  have hv : 0 ≤ v (N - m) := by
    simp [v, p, Nat.add_sub_of_le (show m ≤ N by omega)]
  obtain ⟨i, hi, he⟩ := exists_le_div_of_telescope hlen hv hstep
  have hv₀ : v 0 ≤ B := by
    simp only [v, Nat.add_zero]
    refine (mul_le_mul_of_nonneg_left (h.objective_le hc hd hB hp hm)
      (show 0 ≤ ((m : ℝ) + 1) / 2 by positivity)).trans ?_
    field_simp
    linarith only [hnn]
  have hlen' : (N : ℝ) ≤ 2 * ↑(N - m) := by
    exact_mod_cast (show N ≤ 2 * (N - m) by unfold m; omega)
  have hlast : (v 0 - 0) / ↑(N - m) ≤ 2 * B / N := by
    rw [div_le_div_iff₀ (by positivity) hpos]
    linarith only [mul_le_mul_of_nonneg_left hlen' hnn, mul_le_mul_of_nonneg_right hv₀ hpos.le]
  refine ⟨m + i, Nat.le_add_right _ _, by omega, ?_⟩
  have hfinal := he.trans hlast
  unfold e at hfinal
  simp only [div_eq_mul_inv] at hfinal ⊢
  linarith only [hfinal, show 0 ≤ B * (N : ℝ)⁻¹ by positivity]

end IsFrankWolfeOrbit

end Optimlib
