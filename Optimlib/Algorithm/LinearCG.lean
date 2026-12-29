/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.QuadraticObjective
public import Optimlib.Problem.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Linear conjugate gradients in exact arithmetic

The residual has sign `b - A x`. For a symmetric positive definite operator,
each active step minimizes the quadratic on its search line. Orthogonal
residuals give a dimension bound on the number of active steps.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

/-- Iterate, residual and search direction of linear conjugate gradients. -/
structure CGState (E : Type*) where
  x : E
  r : E
  d : E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : E →L[ℝ] E) (b x₀ : E)

/-- One CG step. Freeze at zero residual and guard against nonpositive curvature.
The curvature guard always passes at an active step of a positive definite system. -/
noncomputable def cgStep (s : CGState E) : CGState E := by
  classical
  exact if s.r ≠ 0 ∧ 0 < ⟪s.d, A s.d⟫ then
    let α := ‖s.r‖ ^ 2 / ⟪s.d, A s.d⟫
    let r' := s.r - α • A s.d
    ⟨s.x + α • s.d, r', r' + (‖r'‖ ^ 2 / ‖s.r‖ ^ 2) • s.d⟩
  else s

/-- The linear CG trajectory, starting at `x₀` with `d₀ = r₀ = b - A x₀`. -/
noncomputable def linearCG : ℕ → CGState E
  | 0 => ⟨x₀, b - A x₀, b - A x₀⟩
  | k + 1 => cgStep A (linearCG k)

local notation "z" => linearCG A b x₀

/-- Initial state, including the first search direction. -/
theorem cg_zero : z 0 = ⟨x₀, b - A x₀, b - A x₀⟩ := rfl

/-- The trajectory uses the guarded update at every index. -/
theorem cg_succ (k : ℕ) : z (k + 1) = cgStep A (z k) := rfl

/-- The inexpensive recursive residual equals the true system residual. -/
theorem cg_residual (k : ℕ) : (z k).r = b - A (z k).x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cg_succ, cgStep]
    split
    · dsimp only
      rw [map_add, map_smul, ← sub_sub, ← ih]
    · exact ih

/-- The direction is zero at a solution, including at a solved start. -/
theorem cg_direction_eq_zero (k : ℕ) (hr : (z k).r = 0) : (z k).d = 0 := by
  induction k with
  | zero => exact hr
  | succ k ih =>
    rw [cg_succ, cgStep] at hr ⊢
    split at hr
    · next h =>
      rw [ite_eq_left h]
      dsimp only at hr ⊢
      simp [hr]
    · next h =>
      rw [ite_eq_right h]
      exact ih hr

/-- Once a residual vanishes, the entire state remains unchanged. -/
theorem cg_freeze {k n : ℕ} (hr : (z k).r = 0) (hle : k ≤ n) : z n = z k := by
  induction n, hle using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [cg_succ, ih, cgStep, ite_eq_right (fun h => h.1 hr)]

/-- The current search direction has the same pairing with the residual as the
residual itself, even though these vectors need not coincide. -/
theorem cg_residual_pairing (k : ℕ) : ⟪(z k).r, (z k).d⟫ = ‖(z k).r‖ ^ 2 := by
  induction k with
  | zero => exact real_inner_self_eq_norm_sq _
  | succ k ih =>
    rw [cg_succ, cgStep]
    split
    · next h =>
      let α := ‖(z k).r‖ ^ 2 / ⟪(z k).d, A (z k).d⟫
      have ho : ⟪(z k).r - α • A (z k).d, (z k).d⟫ = 0 := by
        rw [inner_sub_left, real_inner_smul_left, ih, real_inner_comm (z k).d,
          div_mul_cancel₀ _ h.2.ne', sub_self]
      dsimp only
      rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right, ho,
        mul_zero, add_zero]
    · exact ih

variable {A b x₀}
variable (hs : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫) (hp : ∀ u, u ≠ 0 → 0 < ⟪A u, u⟫)

include hp in
/-- At a nonzero residual the direction is nonzero and has positive curvature. -/
theorem cg_denom_pos {k : ℕ} (hr : (z k).r ≠ 0) : 0 < ⟪(z k).d, A (z k).d⟫ := by
  rw [real_inner_comm]
  apply hp
  intro hd
  have he := cg_residual_pairing A b x₀ k
  rw [hd, inner_zero_right] at he
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hr)).ne he

include hp in
/-- On an active step both denominators are positive, and the guarded update is
exactly the three-term CG recurrence. -/
theorem cg_step {k : ℕ} (hr : (z k).r ≠ 0) :
    let α := ‖(z k).r‖ ^ 2 / ⟪(z k).d, A (z k).d⟫
    0 < α ∧ (z (k + 1)).x = (z k).x + α • (z k).d ∧
      (z (k + 1)).r = (z k).r - α • A (z k).d ∧
      (z (k + 1)).d = (z (k + 1)).r + (‖(z (k + 1)).r‖ ^ 2 / ‖(z k).r‖ ^ 2) • (z k).d := by
  have hd := cg_denom_pos hp hr
  rw [cg_succ, cgStep, ite_eq_left ⟨hr, hd⟩]
  exact ⟨div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hr)) hd, rfl, rfl, rfl⟩

variable (b x₀)

include hs hp in
/-- Every residual is orthogonal to all earlier directions and residuals. The
search directions are pairwise conjugate with respect to `A`. -/
theorem cg_orthogonality (k : ℕ) :
    (∀ i < k, ⟪(z k).r, (z i).d⟫ = 0) ∧
    (∀ i < k, ⟪(z k).r, (z i).r⟫ = 0) ∧
    (∀ i < k, ⟪(z k).d, A (z i).d⟫ = 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hr : (z k).r = 0
    · rw [cg_freeze A b x₀ hr (Nat.le_succ k), cg_direction_eq_zero A b x₀ k hr, hr]
      simp
    have active (i : ℕ) (hi : i ≤ k) : (z i).r ≠ 0 := by
      intro h
      exact hr (by rw [cg_freeze A b x₀ h hi, h])
    let α := ‖(z k).r‖ ^ 2 / ⟪(z k).d, A (z k).d⟫
    obtain ⟨ha, _, hr', hd'⟩ := cg_step hp hr
    have hα : α * ⟪(z k).d, A (z k).d⟫ = ‖(z k).r‖ ^ 2 :=
      div_mul_cancel₀ _ (cg_denom_pos hp hr).ne'
    -- First clear the pairing with each old search direction.
    have hrd (i : ℕ) (hi : i < k + 1) : ⟪(z (k + 1)).r, (z i).d⟫ = 0 := by
      rw [hr', inner_sub_left, real_inner_smul_left, hs]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [ih.1 i hi, ih.2.2 i hi, mul_zero, sub_zero]
      · rw [cg_residual_pairing, hα, sub_self]
    -- Each earlier residual is a combination of adjacent directions.
    have hrr (i : ℕ) (hi : i < k + 1) : ⟪(z (k + 1)).r, (z i).r⟫ = 0 := by
      cases i with
      | zero => exact hrd 0 hi
      | succ i =>
        have he := hrd (i + 1) hi
        rw [(cg_step hp (active i (by omega))).2.2.2, inner_add_right,
          real_inner_smul_right, hrd i (by omega), mul_zero, add_zero] at he
        exact he
    refine ⟨hrd, hrr, fun i hi => ?_⟩
    rw [hd', inner_add_left, real_inner_smul_left]
    -- Conversely, A dᵢ is a scaled difference of adjacent residuals.
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | heq
    · rw [ih.2.2 i hi, mul_zero, add_zero]
      obtain ⟨hai, _, hri, _⟩ := cg_step hp (active i hi.le)
      have he := hrr (i + 1) (by omega)
      rw [hri, inner_sub_right, real_inner_smul_right, hrr i (by omega), zero_sub,
        neg_eq_zero, mul_eq_zero] at he
      exact he.resolve_left hai.ne'
    · subst i
      have hlast : ‖(z (k + 1)).r‖ ^ 2 = - (α * ⟪(z (k + 1)).r, A (z k).d⟫) := by
        calc
          _ = ⟪(z (k + 1)).r, (z k).r - α • A (z k).d⟫ := by
            rw [← hr', real_inner_self_eq_norm_sq]
          _ = _ := by rw [inner_sub_right, real_inner_smul_right, hrr k (by omega), zero_sub]
      apply mul_left_cancel₀ ha.ne'
      rw [mul_add, mul_zero, mul_left_comm _ (_ / _), hα,
        div_mul_cancel₀ _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hr)).ne', hlast,
        add_neg_cancel]

variable {b x₀}

private theorem unique_minimum {X : Type*} {f : X → ℝ} {p : X}
    (hlt : ∀ y, y ≠ p → f p < f y) : minimizers f Set.univ = {p} := by
  ext y
  rw [Set.mem_singleton_iff]
  constructor
  · exact fun hy => by_contra fun hn => (hlt y hn).not_ge (hy.2 (Set.mem_univ _))
  · rintro rfl
    refine ⟨Set.mem_univ _, fun w _ => ?_⟩
    exact (eq_or_ne w y).elim (fun h => h ▸ le_rfl) (fun h => (hlt w h).le)

include hs in
private theorem quadratic_shift (b x h : E) :
    quadraticObjective A b (x + h) = quadraticObjective A b x - ⟪b - A x, h⟫ +
      1 / 2 * ⟪A h, h⟫ := by
  simp only [quadraticObjective, map_add, inner_add_left, inner_add_right, inner_sub_left]
  rw [hs h x, real_inner_comm (A x) h]
  ring

include hs hp in
/-- The positive CG step is the unique exact line-search parameter. -/
theorem cg_exact_line_search {k : ℕ} (hr : (z k).r ≠ 0) :
    minimizers (fun t : ℝ => quadraticObjective A b ((z k).x + t • (z k).d)) Set.univ =
      {‖(z k).r‖ ^ 2 / ⟪(z k).d, A (z k).d⟫} := by
  let α := ‖(z k).r‖ ^ 2 / ⟪(z k).d, A (z k).d⟫
  have hx := (cg_step hp hr).2.1
  have ho := (cg_orthogonality b x₀ hs hp (k + 1)).1 k (by omega)
  apply unique_minimum
  intro t ht
  have he : (z k).x + t • (z k).d = (z (k + 1)).x + (t - α) • (z k).d := by
    rw [hx, sub_smul, add_assoc, add_sub_cancel]
  rw [he, ← hx, quadratic_shift hs, ← cg_residual, real_inner_smul_right, ho, mul_zero,
    sub_zero, map_smul, real_inner_smul_left, real_inner_smul_right, hs]
  have hd := cg_denom_pos hp hr
  have ht' : 0 < (t - α) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
  rw [← mul_assoc (t - α), ← sq]
  exact lt_add_of_pos_right _ (mul_pos (by norm_num) (mul_pos ht' hd))

variable (b x₀)

include hs hp in
/-- By the dimension bound the iterate solves the system uniquely and minimizes
the quadratic uniquely. Earlier termination and dimension zero are included. -/
theorem cg_terminates [FiniteDimensional ℝ E] :
    let p := (z (Module.finrank ℝ E)).x
    A p = b ∧ (∀ y, A y = b → y = p) ∧ minimizers (quadraticObjective A b) Set.univ = {p} := by
  intro p
  let n := Module.finrank ℝ E
  have hr : (z n).r = 0 := by
    by_contra h
    let v : Fin (n + 1) → E := fun i => (z i.val).r
    have hn (i : Fin (n + 1)) : v i ≠ 0 := by
      intro hi
      exact h (by rw [cg_freeze A b x₀ hi (Nat.le_of_lt_succ i.isLt)]; exact hi)
    have ho : Pairwise fun i j => ⟪v i, v j⟫ = 0 := by
      intro i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · rw [real_inner_comm]
        exact (cg_orthogonality b x₀ hs hp j.val).2.1 i.val hlt
      · exact (cg_orthogonality b x₀ hs hp i.val).2.1 j.val hlt
    have hdim := (linearIndependent_of_ne_zero_of_inner_eq_zero hn ho).fintype_card_le_finrank
    rw [Fintype.card_fin] at hdim
    exact Nat.not_succ_le_self n hdim
  have hsol : A p = b := (sub_eq_zero.mp ((cg_residual A b x₀ n).symm.trans hr)).symm
  refine ⟨hsol, fun y hy => ?_, unique_minimum fun y hy => ?_⟩
  · by_contra hn
    have h := hp (y - p) (sub_ne_zero.mpr hn)
    rw [map_sub, hy, hsol, sub_self, inner_zero_left] at h
    exact lt_irrefl _ h
  · have he := quadratic_shift hs b p (y - p)
    rw [add_sub_cancel, hsol, sub_self, inner_zero_left, sub_zero] at he
    rw [he]
    exact lt_add_of_pos_right _ (mul_pos (by norm_num) (hp _ (sub_ne_zero.mpr hy)))

end Optimlib
