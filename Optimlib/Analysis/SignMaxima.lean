module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace Optimlib.PolynomialCount

private theorem isCompact_sum_sq_le {σ : Type*} [Fintype σ] (R : ℝ) :
    IsCompact {z : σ → ℝ | ∑ i, z i ^ 2 ≤ R} := by
  refine (isCompact_Icc (a := fun _ : σ => -(R + 1)) (b := fun _ => R + 1)).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) ?_
  intro z hz
  have h (i : σ) : z i ^ 2 ≤ R :=
    (Finset.single_le_sum (f := fun j => z j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans hz
  constructor
  · intro i
    nlinarith only [h i, sq_nonneg (z i + 1)]
  · intro i
    nlinarith only [h i, sq_nonneg (z i - 1)]

theorem exists_sign_maxima {ι σ J : Type*} [Fintype ι] [Fintype σ] [Fintype J] {k : ℕ}
    (hk : Even (k + 1)) (f : J → (σ → ℝ) → ℝ) (hf : ∀ j, Continuous (f j))
    (x : ι → σ → ℝ) (hx : ∀ a j, f j (x a) ≠ 0) :
    ∃ (R c : ℝ) (y : ι → σ → ℝ), 0 < c ∧
      (∀ a j, 0 < f j (x a) * f j (y a)) ∧
      ∀ a, IsLocalMax (fun z : σ → ℝ => (R - ∑ i, z i ^ 2) * (∏ j, f j z) ^ 2 -
        c * ∑ i, z i ^ (k + 1)) (y a) := by
  let S (z : σ → ℝ) := ∑ i, z i ^ 2
  let P (z : σ → ℝ) := ∏ j, f j z
  let Q (z : σ → ℝ) := ∑ i, z i ^ (k + 1)
  have hR : ∀ᶠ R in atTop, ∀ a, 1 + S (x a) < R :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  obtain ⟨R, hR⟩ := hR.exists
  have hlt (a : ι) : S (x a) < R := (lt_one_add _).trans (hR a)
  let F (c : ℝ) (z : σ → ℝ) := (R - S z) * P z ^ 2 - c * Q z
  have hsmall : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ a, 0 < F c (x a) := by
    refine eventually_all.mpr fun a => continuousAt_const.eventually_lt (by unfold F; fun_prop) ?_
    simp only [F, zero_mul, sub_zero]
    exact mul_pos (sub_pos.mpr (hlt a)) (sq_pos_of_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun j _ => hx a j))
  obtain ⟨c, hc, hpos⟩ := hsmall.exists_gt
  have hS : Continuous S := by unfold S; fun_prop
  have hF : Continuous (F c) := by unfold F P Q; fun_prop
  have hmax (a : ι) : ∃ y, (∀ j, 0 < f j (x a) * f j y) ∧ IsLocalMax (F c) y := by
    let T := {z : σ → ℝ | ∀ j, 0 ≤ f j (x a) * f j z}
    have hT : IsClosed T := by
      unfold T
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_const.mul (hf j))
    have hmem : x a ∈ {z | S z ≤ R} ∩ T :=
      ⟨(hlt a).le, fun _ => mul_self_nonneg _⟩
    obtain ⟨y, hy, hmax⟩ := ((isCompact_sum_sq_le R).inter_right hT).exists_isMaxOn
      ⟨_, hmem⟩ hF.continuousOn
    have hprod : 0 < (R - S y) * P y ^ 2 :=
      lt_of_le_of_lt (mul_nonneg hc.le (Finset.sum_nonneg fun i _ => hk.pow_nonneg (y i)))
        (sub_pos.mp ((hpos a).trans_le (hmax hmem)))
    have hrad := pos_of_mul_pos_left hprod (sq_nonneg _)
    have hne : P y ≠ 0 := sq_pos_iff.mp (pos_of_mul_pos_right hprod hrad.le)
    have hfy (j : J) : f j y ≠ 0 := Finset.prod_ne_zero_iff.mp hne j (Finset.mem_univ j)
    have hsign (j : J) : 0 < f j (x a) * f j y :=
      (hy.2 j).lt_of_ne (mul_ne_zero (hx a j) (hfy j)).symm
    refine ⟨y, hsign, hmax.isLocalMax ?_⟩
    have hnear : ∀ᶠ z in 𝓝 y, ∀ j, 0 < f j (x a) * f j z :=
      eventually_all.mpr fun j => continuousAt_const.eventually_lt
        (continuous_const.mul (hf j)).continuousAt (hsign j)
    filter_upwards [hS.continuousAt.eventually_lt continuousAt_const (sub_pos.mp hrad), hnear]
      with z hz hsign'
    exact ⟨hz.le, fun j => (hsign' j).le⟩
  choose y hsign hlocal using hmax
  exact ⟨R, c, y, hc, hsign, hlocal⟩

end Optimlib.PolynomialCount
