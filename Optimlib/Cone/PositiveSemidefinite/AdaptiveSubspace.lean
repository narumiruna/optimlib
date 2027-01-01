module

public import Optimlib.Analysis.AdaptiveHeight
public import Optimlib.Cone.PositiveSemidefinite.MatrixSubspace
public import Optimlib.Cone.PositiveSemidefinite.VectorSubspace
import Optimlib.Cone.PositiveSemidefinite.MarginTransfer
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.SymmetricGrid

open Finset Module RationalSubspace SymmetricMatrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator BigOperators Classical

variable {n m s W : ℕ} {B : ℝ}

local notation "S" => SymmetricMatrix (Fin n)
local notation "U" => SymmetricGrid n m W
local notation "V" => EuclideanSpace ℝ (Fin m)

def PrimalVectorEvent [NeZero n] (base : Fin m → S) (b : V)
    (B : ℝ) (E : Submodule ℝ (Fin m → ℝ)) (u : U) : Prop :=
  let A := rowMap (perturb base u)
  |sdpPrimalMargin A b| ≤ (B ^ 160)⁻¹ ∧
    ∃ x : V, ‖x.ofLp‖ = 1 ∧ min (A.adjoint x).minEigenvalue (-⟪b, x⟫) = sdpPrimalMargin A b ∧
      PenalizedMinimizer.distance (‖x.ofLp‖⁻¹ • x) E ≤ (B ^ 60)⁻¹

def DualVectorEvent [NeZero n] (base : Fin m → S) (c : S)
    (B : ℝ) (E : Submodule ℝ (Fin m → ℝ)) (u : U) : Prop :=
  let A := rowMap (perturb base u)
  |sdpDualMargin A c| ≤ (B ^ 160)⁻¹ ∧
    ∃ (t : ℝ) (x : V), 0 ≤ t ∧ ‖(t, x.ofLp)‖ = 1 ∧
      (t • c + A.adjoint x).minEigenvalue = sdpDualMargin A c ∧
      PenalizedMinimizer.distance (‖x.ofLp‖⁻¹ • x) E ≤ (B ^ 60)⁻¹

section Fixed

variable [NeZero n] [NeZero W] {base : Fin m → SymmetricMatrix (Fin n)} {E : Submodule ℝ (Fin m → ℝ)}

private theorem precision (hB : 16 ≤ B) : (B ^ 160)⁻¹ ≤ (B ^ 56)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))

theorem primal_vector_event_le (b : V) (he : finrank ℝ E = s)
    (hn : 2 ≤ n) (hs : 1 ≤ s) (hsm : s < m) (hmn : m < n * (n + 1) / 2)
    (hB : 16 ≤ B) (hnB : (2 : ℝ) ^ n ≤ B) (hmB : (m : ℝ) ≤ B)
    (ha : ∀ u : U, ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B)
    (hb : B⁻¹ ≤ ‖b.ofLp‖) (hb' : ‖b.ofLp‖ ≤ B) :
    (𝔼 u : U, if PrimalVectorEvent base b B E u then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ (288 * m) / (W : ℝ) ^ (m - s) := by
  have : NeZero m := ⟨by omega⟩
  let e := (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearEquiv
  refine (expect_le_expect fun u _ => ?_).trans (primal_subspace_le hn hs hsm hmn base b
    (E.map e.toLinearMap) ((e.finrank_map_eq E).trans he) hB hnB hmB ha hb)
  split
  · rename_i hu
    obtain ⟨hf, x, hx, hopt, hd⟩ := hu
    have hl := sdpPrimalMarginOn_lower_of_approx (A := rowMap (perturb base u)) (x := x)
      (E := E) hB (by simpa only [Fintype.card_fin] using hmB)
      (fun _ hy => sum_abs_le_mul_trace_of_opNorm_sum_le (ha u) hy) hx hb'
      ((abs_le.mp hf).1.trans_eq hopt.symm) (HeightRange.approximates_iff_distance_le.mpr hd)
    exact le_of_eq (ite_eq_left ⟨hl, (le_of_abs_le hf).trans (precision hB)⟩).symm
  · split <;> simp

theorem dual_vector_event_le (c : S) (he : finrank ℝ E = s)
    (hn : 2 ≤ n) (hs : 1 ≤ s) (hsm : s < m) (hmn : m < n * (n + 1) / 2)
    (hB : 16 ≤ B) (hnB : (2 : ℝ) ^ n ≤ B) (hmB : (m : ℝ) ≤ B)
    (ha : ∀ u : U, ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B)
    (hc : c.minEigenvalue ≤ -B⁻¹) :
    (𝔼 u : U, if DualVectorEvent base c B E u then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ (288 * m) / (W : ℝ) ^ (m - s) := by
  have : NeZero m := ⟨by omega⟩
  let e := (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearEquiv
  refine (expect_le_expect fun u _ => ?_).trans (dual_subspace_le hn hs hsm hmn base c
    (E.map e.toLinearMap) ((e.finrank_map_eq E).trans he) hB hnB hmB ha hc)
  split
  · rename_i hu
    obtain ⟨hf, t, x, ht, hx, hopt, hd⟩ := hu
    have hl := sdpDualMarginOn_lower_of_approx (A := rowMap (perturb base u)) (x := x)
      (E := E) hB (by simpa only [Fintype.card_fin] using hmB)
      (fun _ hy => sum_abs_le_mul_trace_of_opNorm_sum_le (ha u) hy) ht hx
      ((abs_le.mp hf).1.trans_eq hopt.symm) (HeightRange.approximates_iff_distance_le.mpr hd)
    exact le_of_eq (ite_eq_left ⟨hl, (le_of_abs_le hf).trans (precision hB)⟩).symm
  · split <;> simp

end Fixed

theorem exists_adaptive_height_bounds :
    ∃ k : ℕ, ∀ {n m W : ℕ} [NeZero n] [NeZero W] {B : ℝ}
      (base : Fin m → SymmetricMatrix (Fin n)),
      2 ≤ n → m < n * (n + 1) / 2 → 16 ≤ B → (2 : ℝ) ^ n ≤ B → (m : ℝ) ≤ B →
      (∀ u : SymmetricGrid n m W, ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B) →
      (∀ b : EuclideanSpace ℝ (Fin m), B⁻¹ ≤ ‖b.ofLp‖ → ‖b.ofLp‖ ≤ B →
        HasHeightBound n m W k (PrimalVectorEvent (W := W) base b B) ∧
        HasHeightBound n m W k (PrimalMatrixEvent (W := W) base b B)) ∧
      (∀ c : SymmetricMatrix (Fin n), c.minEigenvalue ≤ -B⁻¹ →
        HasHeightBound n m W k (DualVectorEvent (W := W) base c B) ∧
        HasHeightBound n m W k (DualMatrixEvent (W := W) base c B)) := by
  obtain ⟨a, h⟩ := exists_height_overhead.{0, 0}
  refine ⟨a + 288, ?_⟩
  intro n m W _ _ B base hn hmn hB hnB hmB ha
  have hn' : (n : ℝ) ≤ B := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) hnB
  have hd : m ≤ Fintype.card (Sym2 (Fin n)) ∧ Fintype.card (Sym2 (Fin n)) ≤ n ^ 2 := by
    rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1)]
    refine ⟨hmn.le, Nat.div_le_of_le_mul ?_⟩
    calc
      n * (n + 1) ≤ n * (2 * n) := Nat.mul_le_mul_left n (by omega)
      _ = 2 * n ^ 2 := by ring
  have hm := hd.1.trans hd.2
  have hv := h (Ω := SymmetricGrid n m W) (ι := Fin m) (W := W) (k := 288) hn
    (Fintype.card_fin m).ge ((Fintype.card_fin m).le.trans hm)
  have hy := h (Ω := SymmetricGrid n m W) (W := W) (k := 288) hn hd.1 hd.2
  have hy' (s : ℕ) :
      (n : ℝ) ^ (11 * m) / (W : ℝ) ^ (m - s) ≤ (n : ℝ) ^ (288 * m) / (W : ℝ) ^ (m - s) := by
    have : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    gcongr
    norm_num
  constructor
  · intro b hb hb'
    exact ⟨hv _ (fun _ hs hsm _ he => primal_vector_event_le b he hn hs hsm hmn hB hnB hmB ha hb hb'),
      hy _ (fun _ hs hsm _ he =>
        (primal_matrix_event_le b he hn hs hsm hm hB hn' ha hb).trans (hy' _))⟩
  · intro c hc
    exact ⟨hv _ (fun _ hs hsm _ he => dual_vector_event_le c he hn hs hsm hmn hB hnB hmB ha hc),
      hy _ (fun _ hs hsm _ he =>
        (dual_matrix_event_le c he hn hs hsm hm hB hn' ha).trans (hy' _))⟩

end Optimlib.SymmetricGrid
