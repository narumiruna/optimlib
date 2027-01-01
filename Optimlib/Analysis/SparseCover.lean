module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Optimlib.Analysis.RationalSubspace
public import Optimlib.Analysis.FiniteCover
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Powerset

@[expose] public section

set_option autoImplicit false

open Finset Module
open scoped BigOperators Classical

namespace Optimlib

variable {Ω : Type*} [Fintype Ω] {m s : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin m)

theorem expect_le_of_sparse_cover
    (bad : Ω → Prop) [DecidablePred bad]
    (event : Submodule ℝ V → Ω → Prop)
    [∀ E, DecidablePred (event E)] {p : ℝ} (hsm : s ≤ m)
    (hcover : ∀ u, bad u → ∃ x : V,
      (univ.filter fun i => x i ≠ 0).card ≤ s ∧
        ∀ E : Submodule ℝ V, finrank ℝ E = s → x ∈ E → event E u)
    (h : ∀ E : Submodule ℝ V, finrank ℝ E = s → (𝔼 u, if event E u then (1 : ℝ) else 0) ≤ p) :
    (𝔼 u, if bad u then (1 : ℝ) else 0) ≤ (m.choose s : ℝ) * p := by
  let f := (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearEquiv
  let space (S : {S : Finset (Fin m) // S.card = s}) :=
    (RationalSubspace.coordinate S.val).map f.toLinearMap
  have dim (S) : finrank ℝ (space S) = s := by
    unfold space
    rw [LinearEquiv.finrank_map_eq, RationalSubspace.finrank_coordinate]
    exact S.property
  have hcard : Fintype.card {S : Finset (Fin m) // S.card = s} = m.choose s := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  rw [← hcard]
  refine expect_le_of_finite_cover bad (fun S => event (space S)) ?_
    (fun S => h _ (dim S))
  intro u hu
  obtain ⟨x, hx, hE⟩ := hcover u hu
  obtain ⟨S, hS, _, hs⟩ := exists_subsuperset_card_eq (subset_univ _) hx (by simpa using hsm)
  refine ⟨⟨S, hs⟩, hE _ (dim _) ⟨x.ofLp, ?_, rfl⟩⟩
  intro i hi
  exact of_not_not fun hne => hi (hS (mem_filter.mpr ⟨mem_univ i, hne⟩))

theorem sparse_probability_le {n W : ℕ} [NeZero W] (k : ℕ)
    (hn : 2 ≤ n) {η : ℝ} (hη : 0 < η) (hs : (s : ℝ) ≤ (1 - η) * m)
    (hw : (n : ℝ) ^ ((2 * ((k : ℝ) + 1)) / η) ≤ W) :
    (m.choose s : ℝ) * ((n : ℝ) ^ (k * m) / (W : ℝ) ^ (m - s)) ≤
      (W : ℝ) ^ (-(η * m / 2)) := by
  have hW : (1 : ℝ) ≤ W := by exact_mod_cast NeZero.pos W
  have hW₀ : (0 : ℝ) < W := zero_lt_one.trans_le hW
  have hsm : s ≤ m := by
    have ht := mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) m)
    exact_mod_cast (show (s : ℝ) ≤ m by linarith)
  have hc : (m.choose s : ℝ) ≤ (n : ℝ) ^ m := by
    exact_mod_cast (Nat.choose_le_two_pow m s).trans (Nat.pow_le_pow_left hn m)
  have hk : (n : ℝ) ^ (k + 1) ≤ (W : ℝ) ^ (η / 2) := by
    have h := Real.rpow_le_rpow (by positivity) hw (show 0 ≤ η / 2 by positivity)
    rw [← Real.rpow_mul (by positivity), show 2 * ((k : ℝ) + 1) / η * (η / 2) =
        ((k + 1 : ℕ) : ℝ) by push_cast; field_simp, Real.rpow_natCast] at h
    exact h
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (n : ℝ) ^ m * (n : ℝ) ^ (k * m) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((n : ℝ) ^ (k + 1)) ^ m := by rw [← pow_add, ← pow_mul, add_mul, one_mul, add_comm m]
    _ ≤ ((W : ℝ) ^ (η / 2)) ^ m := pow_le_pow_left₀ (by positivity) hk m
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hW₀.le, ← Real.rpow_natCast (W : ℝ) (m - s),
        ← Real.rpow_add hW₀, Nat.cast_sub hsm]
      exact Real.rpow_le_rpow_of_exponent_le hW (by linarith)

end Optimlib
