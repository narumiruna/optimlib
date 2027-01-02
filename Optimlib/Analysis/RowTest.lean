module

public import Optimlib.Analysis.AuxiliaryRows
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.AuxiliaryRows

open Finset
open scoped Classical BigOperators

structure RowTest (Ω Θ : Type) where
  upper : ℕ → ℕ → Θ → Ω → Prop
  lower : ℕ → ℕ → Θ → Ω → Prop

namespace RowTest

variable {Ω Θ α : Type} [Fintype Ω] [Nonempty Ω] {M i L : ℕ} {p : ℕ → ℝ}

def failure (r : RowTest Ω Θ) (i h : ℕ) (θ : Θ) : ℝ :=
  1 - 𝔼 a, if r.lower i h θ a then (1 : ℝ) else 0

structure Valid (r : RowTest Ω Θ) (L : ℕ) (p : ℕ → ℝ) : Prop where
  pass : ∀ i ∈ Icc 1 L, ∀ h ∈ Icc 1 i, ∀ θ,
    (𝔼 a, if r.upper i h θ a then (1 : ℝ) else 0) ≤ r.failure i h θ + p h
  push : ∀ i ∈ Icc 1 L, ∀ h ∈ Icc 1 i, ∀ θ a,
    r.upper i h θ a → r.upper (i - 1) (min h (i - 1)) θ a
  monotone : ∀ i ∈ Icc 1 L, ∀ h ∈ Icc 1 (i - 1), ∀ θ,
    r.failure (i - 1) h θ ≤ r.failure i h θ

def mass (r : RowTest Ω Θ) (M : ℕ) (p : ℕ → ℝ) (i : ℕ) (θ : Θ) : ℝ :=
  ∏ j ∈ Icc 1 i, (1 - r.failure i j θ) ^ count M p i j

def value (r : RowTest Ω Θ) (M : ℕ) (p : ℕ → ℝ) (i : ℕ) (h : α → ℕ) (x : α → Ω) : ℝ :=
  sSup {v | ∃ θ, (∀ a, r.upper i (h a) θ (x a)) ∧ v = r.mass M p i θ}

theorem failure_bounds (r : RowTest Ω Θ) (i h : ℕ) (θ : Θ) :
    0 ≤ r.failure i h θ ∧ r.failure i h θ ≤ 1 :=
  ⟨sub_nonneg.mpr (expect_le univ_nonempty fun _ _ => by split <;> simp),
    sub_le_self _ (expect_nonneg fun _ _ => by split <;> simp)⟩

theorem mass_bounds (r : RowTest Ω Θ) (M : ℕ) (p : ℕ → ℝ) (i : ℕ) (θ : Θ) :
    0 ≤ r.mass M p i θ ∧ r.mass M p i θ ≤ 1 := by
  have h (j : ℕ) := sub_nonneg.mpr (r.failure_bounds i j θ).2
  refine ⟨prod_nonneg fun j _ => pow_nonneg (h j) _, ?_⟩
  unfold mass
  exact prod_le_one₀ (fun j _ => pow_nonneg (h j) _) fun j _ =>
    pow_le_one₀ (h j) (sub_le_self _ (r.failure_bounds i j θ).1)

theorem value_nonneg (r : RowTest Ω Θ) (M : ℕ) (p : ℕ → ℝ) (i : ℕ) (h : α → ℕ) (x : α → Ω) :
    0 ≤ r.value M p i h x := by
  apply Real.sSup_nonneg
  rintro _ ⟨θ, _, rfl⟩
  exact (r.mass_bounds M p i θ).1

omit [Nonempty Ω] in
theorem value_le {r : RowTest Ω Θ} {h : α → ℕ} {x : α → Ω} {b : ℝ} (hb : 0 ≤ b)
    (hle : ∀ θ, (∀ a, r.upper i (h a) θ (x a)) → r.mass M p i θ ≤ b) :
    r.value M p i h x ≤ b := by
  refine Real.sSup_le ?_ hb
  rintro _ ⟨θ, hθ, rfl⟩
  exact hle θ hθ

theorem mass_le_value {r : RowTest Ω Θ} {h : α → ℕ} {x : α → Ω} {θ : Θ}
    (hu : ∀ a, r.upper i (h a) θ (x a)) : r.mass M p i θ ≤ r.value M p i h x := by
  refine le_csSup ⟨1, ?_⟩ ⟨θ, hu, rfl⟩
  rintro _ ⟨ψ, _, rfl⟩
  exact (r.mass_bounds M p i ψ).2

variable {r : RowTest Ω Θ}

theorem Valid.previous_mass (hr : r.Valid L p) (hi : i ∈ Icc 1 L) (θ : Θ) :
    (∏ j ∈ Icc 1 (i - 1), (1 - r.failure i j θ) ^ count M p (i - 1) j) ≤
      r.mass M p (i - 1) θ := by
  refine prod_le_prod₀ (fun j _ => pow_nonneg (sub_nonneg.mpr (r.failure_bounds i j θ).2) _) ?_
  exact fun j hj => pow_le_pow_left₀ (sub_nonneg.mpr (r.failure_bounds i j θ).2)
    (sub_le_sub_left (hr.monotone i hi j hj θ) 1) _

theorem Valid.value_le_capped (hr : r.Valid L p) (hi : i ∈ Icc 1 L) (hM : 1 ≤ M)
    (hp : Schedule L p)
    {h : α → ℕ} (hh : ∀ a, h a ∈ Icc 1 i) (x : α → Ω) :
    r.value M p i h x ≤ r.value M p (i - 1) (fun a => min (h a) (i - 1)) x := by
  refine value_le (value_nonneg ..) fun θ hθ => le_trans ?_
    (mass_le_value (fun a => hr.push i hi _ (hh a) θ (x a) (hθ a)))
  obtain _ | j := i
  · simp at hi
  refine le_trans ?_ (hr.previous_mass hi θ)
  rw [mass, prod_Icc_succ_top (Nat.succ_pos j), Nat.add_sub_cancel]
  have hbase := r.failure_bounds (j + 1) (j + 1) θ
  refine (mul_le_of_le_one_right (prod_nonneg fun k _ =>
    pow_nonneg (sub_nonneg.mpr (r.failure_bounds _ _ _).2) _)
    (pow_le_one₀ (sub_nonneg.mpr hbase.2) (sub_le_self _ hbase.1))).trans ?_
  refine prod_le_prod₀ (fun k _ => pow_nonneg (sub_nonneg.mpr (r.failure_bounds _ _ _).2) _) ?_
  intro k hk
  have hk' := (mem_Icc.mp hk).2.trans (Nat.le_succ j)
  have hl := (mem_Icc.mp hi).2
  have hprob := hp.pos k (mem_Icc.mpr ⟨(mem_Icc.mp hk).1, hk'.trans hl⟩)
  have hinc := increment hM hp hl (mem_Icc.mpr ⟨(mem_Icc.mp hk).1, hk'⟩) (Nat.zero_le M)
  have hw := zero_lt_one.trans_le (one_le_weight (j + 1 - k))
  rw [Nat.cast_zero, sub_zero, Nat.add_sub_cancel] at hinc
  have hc := Nat.cast_le.mp (sub_nonneg.mp (le_trans (by positivity) hinc))
  have hb := r.failure_bounds (j + 1) k θ
  exact pow_le_pow_of_le_one (sub_nonneg.mpr hb.2) (sub_le_self _ hb.1) hc

end RowTest

end Optimlib.AuxiliaryRows
