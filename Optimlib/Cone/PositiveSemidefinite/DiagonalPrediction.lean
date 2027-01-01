module

public import Optimlib.Cone.PositiveSemidefinite.Grid
public import Optimlib.Cone.PositiveSemidefinite.Coefficients
public import Optimlib.Analysis.PredictionCover
public import Optimlib.Analysis.SliceCoordinates

@[expose] public section

set_option autoImplicit false

open Finset MvPolynomial Module
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace Optimlib.SymmetricGrid

open PolynomialCount SymmetricMatrix

variable {n m W s : ℕ}

local notation "S" => SymmetricMatrix (Fin n)
local notation "U" => SymmetricGrid n m W
local notation "Q" => Sym2 (Fin n)

def diagonalEntries (m : ℕ) (j : Fin n) : Finset (Fin m × Q) :=
  univ ×ˢ {s(j, j)}

theorem card_diagonalEntries (m : ℕ) (j : Fin n) : (diagonalEntries m j).card = m := by
  simp [diagonalEntries]

theorem upper_perturb (base : Fin m → S) (u : U) (i : Fin m) (q : Q) :
    upper (perturb base u i) q = upper (base i) q + (u i q).val := by
  exact q.ind fun j k => perturb_apply base u i j k

private def knownEntry (base : Fin m → S) (j : Fin n)
    (z : {p // p ∉ diagonalEntries m j} → Fin W) (i : Fin m) (q : Q) : ℝ :=
  upper (base i) q +
    if h : q = s(j, j) then (0 : ℝ)
    else (z ⟨(i, q), by simp [diagonalEntries, Ne.symm h]⟩).val

private theorem inner_perturb_diagonal (base : Fin m → S) (j : Fin n)
    (z : {p // p ∉ diagonalEntries m j} → Fin W) (u : U)
    (hu : ∀ p : {p // p ∉ diagonalEntries m j}, Function.uncurry u p = z p)
    (G : S) (hg : G.toMatrix j j = 1) (i : Fin m) :
    ⟪perturb base u i, G⟫ =
      (∑ q, knownEntry base j z i q * coef G q) + (u i s(j, j)).val := by
  have h (q : Q) : upper (perturb base u i) q = knownEntry base j z i q +
      if q = s(j, j) then ((u i s(j, j)).val : ℝ) else 0 := by
    rw [upper_perturb, knownEntry]
    by_cases hq : q = s(j, j)
    · subst q; simp
    · rw [ite_eq_right hq, dite_eq_right hq, add_zero, ← hu]
      rfl
  rw [← inner_upper_coef, PiLp.inner_apply]
  simp only [Real.inner_apply, h, add_mul, ite_mul, zero_mul, sum_add_distrib,
    sum_ite_eq', mem_univ, ite_true, coef_apply_mk, hg, mul_one]

def DiagonalFit (base : Fin m → S) (b : Fin m → ℝ) (E : Submodule ℝ (Q → ℝ))
    (j : Fin n) (u : U) : Prop :=
  ∃ (G : S) (w : ℝ), (coef G).ofLp ∈ E ∧ G.toMatrix j j = 1 ∧
    ∀ i, |⟪perturb base u i, G⟫ - w * b i| < 1 / 2

theorem diagonal_predictions (base : Fin m → S) (b : Fin m → ℝ)
    (E : Submodule ℝ (Q → ℝ)) (he : finrank ℝ E = s) (hs : 1 ≤ s) (j : Fin n) :
    HasPredictions (fun u : U => Function.uncurry u) (diagonalEntries m j) s 1
      (DiagonalFit base b E j) := by
  intro z
  obtain ⟨P, w, hP, hw, hchart⟩ := exists_slice_with_scalar E he hs s(j, j) one_ne_zero
  let f (i : Fin m) := w * C (b i) - ∑ q, C (knownEntry base j z i q) * P q
  have hdeg (i : Fin m) : (f i).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
      (totalDegree_finsetSum_le fun q _ => (totalDegree_mul _ _).trans ?_))
    · rwa [totalDegree_C, add_zero]
    · rw [totalDegree_C, zero_add]
      exact hP q
  refine ⟨fun p => f p.val.1, fun _ => 1, fun _ => hdeg _, by simp, ?_⟩
  rintro u ⟨G, y, hG, hg, herr⟩ hu
  obtain ⟨x, hx, hy⟩ := hchart (coef G).ofLp hG (by simp [hg]) y
  refine ⟨x, ?_⟩
  rintro ⟨⟨i, q⟩, hq⟩
  have heq : q = s(j, j) := mem_singleton.mp (mem_product.mp hq).2
  subst q
  simp only [map_one, one_ne_zero, ne_eq, not_false_eq_true, true_and, div_one, f,
    map_sub, map_mul, map_sum, eval_C, hx, hy, Function.uncurry_apply_pair]
  have h := herr i
  rw [inner_perturb_diagonal base j z u hu G hg i, abs_sub_comm] at h
  rwa [sub_add_eq_sub_sub] at h

theorem expect_le_of_diagonal_fits [NeZero W] (base : Fin m → S) (b : Fin m → ℝ)
    (E : Submodule ℝ (Q → ℝ)) (he : finrank ℝ E = s)
    (hn : 2 ≤ n) (hs : 1 ≤ s) (hsm : s < m) (hm : m ≤ n ^ 2)
    (bad : U → Prop) [DecidablePred bad]
    (hfit : ∀ u, bad u → ∃ j, DiagonalFit base b E j u) :
    (𝔼 u, if bad u then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ (11 * m) / (W : ℝ) ^ (m - s) := by
  refine expect_le_of_prediction_cover (C := 1) (K := 1) (Equiv.curry _ _ _).symm
    bad (DiagonalFit base b E) (diagonalEntries m) (fun _ => s) hfit
    (diagonal_predictions base b E he hs) hn hm ?_ ?_ (by omega) ?_
  · simp [card_diagonalEntries]
  · intro j
    rw [card_diagonalEntries, Nat.add_sub_of_le hsm.le]
  · rw [Fintype.card_fin, one_mul]
    exact Nat.le_self_pow (by omega) _

end Optimlib.SymmetricGrid
