module

public import Optimlib.Analysis.RowSampling
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

set_option autoImplicit false

open Finset Filter
open scoped Classical BigOperators Topology

namespace Optimlib.AuxiliaryRows

private theorem expect_unique {Ω ι : Type} [Fintype Ω] [Fintype ι]
    (P : ι → Prop) [DecidablePred P] (R : Ω → ι → Prop) [∀ u, DecidablePred (R u)]
    (h : ∀ u x y, R u x → R u y → x = y) :
    (𝔼 u, if ∃ x, P x ∧ R u x then (1 : ℝ) else 0) =
      ∑ x with P x, 𝔼 u, if R u x then (1 : ℝ) else 0 := by
  rw [← expect_sum_comm]
  refine expect_congr rfl fun u _ => ?_
  rw [sum_ite_zero _ (R u) (fun x _ y _ => h u x y)]
  simp only [mem_filter, mem_univ, true_and]

theorem expect_le_of_option {Ω : Type} [Fintype Ω] {N : ℕ} (r : Fin N → Option Ω) (w : Ω → ℝ)
    (h : ∀ x, (𝔼 u, if r u = some x then (1 : ℝ) else 0) ≤ w x)
    (P : Ω → Prop) [DecidablePred P] :
    (𝔼 u, if ∃ x, r u = some x ∧ P x then (1 : ℝ) else 0) ≤ ∑ x, if P x then w x else 0 := by
  rw [← sum_filter]
  refine le_trans ?_ (sum_le_sum fun x _ => h x)
  simpa only [and_comm (a := P _)] using
    (expect_unique P (fun u x => r u = some x) fun _ _ _ hx hy =>
      Option.some.inj (hx.symm.trans hy)).le

private theorem exists_draw {Ω : Type} [Fintype Ω] {N : ℕ} (m : Ω → ℕ)
    (hm : ∑ x, m x ≤ N) :
    ∃ r : Fin N → Option Ω, ∀ x, (𝔼 u, if r u = some x then (1 : ℝ) else 0) = (m x : ℝ) / N := by
  obtain ⟨e⟩ : Nonempty ((Σ x, Fin (m x)) ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  refine ⟨Function.extend e (fun a => some a.1) (fun _ => none), fun x => ?_⟩
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  congr 1
  calc
    _ = ∑ a : (Σ y, Fin (m y)), if a.1 = x then (1 : ℝ) else 0 := by
      symm
      refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
      · intro u hu
        rw [Function.extend_apply' _ _ _ hu]
        simp
      · intro a
        simp [e.injective.extend_apply]
    _ = _ := by
      rw [Fintype.sum_sigma' (fun y (_ : Fin (m y)) => if y = x then (1 : ℝ) else 0)]
      simp_rw [sum_ite_irrel]
      simp

theorem product_le_of_uniform {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
    (w : α → Ω → ℝ) (hw : ∀ j x, 0 ≤ w j x) (hs : ∀ j, ∑ x, w j x = 1)
    (event : (α → Ω) → Prop) [DecidablePred event] (b : ℝ)
    (h : ∀ (N : ℕ) [NeZero N] (r : α → Fin N → Option Ω),
      (∀ j x, (𝔼 u, if r j u = some x then (1 : ℝ) else 0) ≤ w j x) →
      (𝔼 u : α → Fin N, if ∃ x, event x ∧ ∀ j, r j (u j) = some (x j) then (1 : ℝ) else 0) ≤ b) :
    (∑ x, if event x then ∏ j, w j (x j) else 0) ≤ b := by
  let v (N : ℕ) (j : α) (x : Ω) : ℝ := (⌊w j x * N⌋₊ : ℝ) / N
  rw [← sum_filter]
  have hlim : Tendsto (fun N => ∑ x with event x, ∏ j, v N j (x j)) atTop
      (𝓝 (∑ x with event x, ∏ j, w j (x j))) :=
    tendsto_finsetSum _ fun x _ => tendsto_finsetProd _ fun j _ =>
      (tendsto_nat_floor_mul_div_atTop (hw j (x j))).comp tendsto_natCast_atTop_atTop
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : NeZero N := ⟨hN.ne'⟩
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfloor (j : α) (x : Ω) := Nat.floor_le (mul_nonneg (hw j x) hpos.le)
  have hcount (j : α) : ∑ x, ⌊w j x * N⌋₊ ≤ N := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_sum]
    refine (sum_le_sum fun x _ => hfloor j x).trans_eq ?_
    rw [← sum_mul, hs, one_mul]
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice fun j => exists_draw _ (hcount j)
  refine le_trans ?_ (h N r (fun j x => ?_))
  · rw [expect_unique event (fun (u : α → Fin N) x => ∀ j, r j (u j) = some (x j))
      (fun _ _ _ hx hy => funext fun j => Option.some.inj ((hx j).symm.trans (hy j)))]
    refine le_of_eq (sum_congr rfl fun x _ => ?_)
    rw [expect_all (fun j u => r j u = some (x j))]
    exact prod_congr rfl fun j _ => (hr j (x j)).symm
  · rw [hr, div_le_iff₀ hpos]
    exact hfloor j x

end Optimlib.AuxiliaryRows
