import Optimlib

set_option autoImplicit false

open Finset Matrix
open scoped BigOperators

noncomputable section

namespace Optimlib.Examples.SDPPartialGrid

private theorem offDiag_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : SymmetricMatrix ι) (hp : X.toMatrix.PosSemidef) (i j : ι) :
    2 * |X.toMatrix i j| ≤ X.toMatrix i i + X.toMatrix j j := by
  have h := hp.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have h' := hp.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
    single_dotProduct, mulVec_single, Matrix.col, X.isSymm.apply i j] at h h'
  rcases le_total 0 (X.toMatrix i j) with h₀ | h₀
  · rw [abs_of_nonneg h₀]; linarith
  · rw [abs_of_nonpos h₀]; linarith

variable {k W : ℕ}

local notation "I" => (Fin k ⊕ Fin k)
local notation "P" => (Fin k × Fin k)
local notation "U" => (P → Sym2 I → Fin W)
local notation "S" => SymmetricMatrix I

def rows (z : I → Fin W) (u : U) : Option P → S
  | none => SymmetricMatrix.ofMatrix _ (isHermitian_diagonal (fun i => ((z i).val : ℝ)))
  | some p => SymmetricMatrix.ofMatrix (Matrix.of fun a b =>
      (if s(a, b) = s(Sum.inl p.1, Sum.inr p.2) then 2 * (k : ℝ) ^ 2 * W else 0) +
        (u p s(a, b)).val) (by
    ext a b
    simp only [conjTranspose_apply, of_apply, star_trivial, Sym2.eq_swap (a := b) (b := a)])

variable [NeZero W]

private theorem adjoint_entry (u : U) (x : EuclideanSpace ℝ (Option P)) (a b : I) :
    ((rowMap (rows 0 u)).adjoint x).toMatrix a b =
      (∑ p : P, if s(a, b) = s(Sum.inl p.1, Sum.inr p.2) then
        x (some p) * (2 * (k : ℝ) ^ 2 * W) else 0) +
      ∑ p : P, x (some p) * (u p s(a, b)).val := by
  let f : S →+ ℝ := {toFun X := X.toMatrix a b, map_zero' := rfl, map_add' := fun _ _ => rfl}
  have h0 : rows 0 u none = 0 := by ext; simp [rows]
  rw [adjoint_rowMap_apply, Fintype.sum_option, h0, smul_zero, zero_add, ← sum_add_distrib]
  change f (∑ p : P, x (some p) • rows 0 u (some p)) = _
  rw [map_sum]
  refine sum_congr rfl fun p _ => ?_
  change x (some p) * ((if s(a, b) = s(Sum.inl p.1, Sum.inr p.2)
    then 2 * (k : ℝ) ^ 2 * W else 0) + (u p s(a, b)).val) = _
  rw [mul_add, mul_ite, mul_zero]

variable [NeZero k]

theorem dimensions :
    Fintype.card I = 2 * k ∧ Fintype.card (Option P) = k ^ 2 + 1 ∧
      Fintype.card (Option P) < Fintype.card (Sym2 I) := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option, Fintype.card_prod,
    Sym2.card, Nat.choose_two_right, Nat.add_sub_cancel, two_mul, sq, true_and]
  have hk := NeZero.pos k
  have : (k * k + 1) * 2 + 2 ≤ (k + k + 1) * (k + k) := by nlinarith
  omega

theorem full_zero_probability :
    (𝔼 z : Sym2 I → Fin W, if z = 0 then (1 : ℝ) else 0) =
      1 / (W : ℝ) ^ (2 * k * (2 * k + 1) / 2) := by
  rw [expect_eq_sum_div_card, Fintype.sum_ite_eq', card_univ, Fintype.card_fun,
    Sym2.card, dimensions (k := k) |>.1, Nat.choose_two_right, Nat.add_sub_cancel,
    mul_comm (2 * k + 1)]
  simp

theorem dual_margin_zero (u : U) : sdpDualMargin (rowMap (rows 0 u)) (-1) = 0 := by
  refine le_antisymm (not_lt.mp ?_) ?_
  · rw [sdpDualMargin_pos_iff]
    rintro ⟨x, hx⟩
    obtain ⟨q, _, hq⟩ := univ.exists_max_image (fun p : P => |x (some p)|) univ_nonempty
    let D := (k : ℝ) ^ 2 * (|x (some q)| * W)
    let noise (a b : I) := ∑ p : P, x (some p) * (u p s(a, b)).val
    have hnoise (a b : I) : |noise a b| ≤ D := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _p : P, |x (some q)| * W := by
          refine sum_le_sum fun p hp => ?_
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul (hq p hp) (by exact_mod_cast (u p s(a, b)).isLt.le)
            (by positivity) (abs_nonneg _)
        _ = D := by simp [D, sq]
    let X := (-1 : S) - (rowMap (rows 0 u)).adjoint x
    have hd (a : I) : X.toMatrix a a ≤ D - 1 := by
      have he : X.toMatrix a a = -1 - noise a a := by
        cases a <;> simp [X, adjoint_entry, noise]
      rw [he]
      linarith [(abs_le.mp (hnoise a a)).1]
    have ho : X.toMatrix (Sum.inl q.1) (Sum.inr q.2) =
        -(x (some q) * (2 * (k : ℝ) ^ 2 * W) + noise (Sum.inl q.1) (Sum.inr q.2)) := by
      have he (p : P) : s(Sum.inl q.1, Sum.inr q.2) = s(Sum.inl p.1, Sum.inr p.2) ↔ q = p := by
        simp [Prod.ext_iff]
      simp [X, adjoint_entry, he, noise]
    have h := offDiag_le X hx.posSemidef (Sum.inl q.1) (Sum.inr q.2)
    rw [ho, abs_neg] at h
    have ht := abs_sub (x (some q) * (2 * (k : ℝ) ^ 2 * W) +
      noise (Sum.inl q.1) (Sum.inr q.2)) (noise (Sum.inl q.1) (Sum.inr q.2))
    rw [add_sub_cancel_right, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) ^ 2 * W)] at ht
    unfold D at *
    linarith [hd (Sum.inl q.1), hd (Sum.inr q.2), hnoise (Sum.inl q.1) (Sum.inr q.2)]
  · refine (sdpDualMargin_nonneg_iff _ _).mpr (.inr ⟨EuclideanSpace.single none 1, by simp, ?_⟩)
    suffices h : (rowMap (rows 0 u)).adjoint (EuclideanSpace.single none 1) = 0 by
      simp [h, PosSemidef.zero]
    ext a b
    simp [adjoint_entry]

theorem conditional_zero_probability (u : U) :
    1 / (W : ℝ) ^ (2 * k) ≤
      𝔼 z : I → Fin W, if sdpDualMargin (rowMap (rows z u)) (-1) = 0 then (1 : ℝ) else 0 := by
  calc
    _ = 𝔼 z : I → Fin W, if z = 0 then (1 : ℝ) else 0 := by
      rw [expect_eq_sum_div_card, Fintype.sum_ite_eq', card_univ]
      simp [two_mul]
    _ ≤ _ := by
      refine expect_le_expect fun z _ => ?_
      by_cases hz : z = 0
      · simp [hz, dual_margin_zero]
      · simp [hz]; split <;> norm_num

variable (k W)

def zeroProbability : ℝ :=
  𝔼 u : U, 𝔼 z : I → Fin W,
    if sdpDualMargin (rowMap (rows z u)) (-1) = 0 then (1 : ℝ) else 0

theorem zero_probability : 1 / (W : ℝ) ^ (2 * k) ≤ zeroProbability k W :=
  le_expect univ_nonempty fun u _ => conditional_zero_probability u

theorem exceeds_exponential_bound {c : ℝ} (hc : 0 < c) (hk : 2 / c < k) (hW : 1 < W) :
    (W : ℝ) ^ (-(c * ((k : ℝ) ^ 2 + 1))) < zeroProbability k W := by
  apply lt_of_lt_of_le _ (zero_probability k W)
  rw [one_div, ← Real.rpow_natCast (W : ℝ) (2 * k), ← Real.rpow_neg (by positivity)]
  apply Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hW)
  push_cast
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  linarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hk) hk']

end Optimlib.Examples.SDPPartialGrid

#print axioms Optimlib.Examples.SDPPartialGrid.rows
#print axioms Optimlib.Examples.SDPPartialGrid.dimensions
#print axioms Optimlib.Examples.SDPPartialGrid.full_zero_probability
#print axioms Optimlib.Examples.SDPPartialGrid.dual_margin_zero
#print axioms Optimlib.Examples.SDPPartialGrid.conditional_zero_probability
#print axioms Optimlib.Examples.SDPPartialGrid.zeroProbability
#print axioms Optimlib.Examples.SDPPartialGrid.zero_probability
#print axioms Optimlib.Examples.SDPPartialGrid.exceeds_exponential_bound
