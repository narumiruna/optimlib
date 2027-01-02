import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.AuxiliaryGrid

open Optimlib.AuxiliaryGrid ProfileRecord TranslationCount SymmetricMatrix Finset Module
open scoped RealInnerProductSpace BigOperators

variable {n m W r : ℕ} {R B H z p K : ℝ} {T A : ℕ} {F G : ℕ → ℝ}

local notation "J" => Sym2 (Fin n)
local notation "S" => SymmetricMatrix (Fin n)

theorem vector_split (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (hw : (n : ℝ) ^ 100000 ≤ W)
    {E : Submodule ℝ (Fin m → ℝ)} {v : EuclideanSpace ℝ (Fin m)}
    (hs : Scheduled W R B H z p K T A F G v E)
    (a : Fin m → S) (event : (Fin m → S) → Prop) [DecidablePred event] :
    ∃ b : Fin (m - finrank ℝ E) → Fin m → ℤ, IsComplement W E b ∧
      (∀ x : EuclideanSpace ℝ (Fin m), x.ofLp ∈ E → ∀ q : Shift n m,
        ∀ u : SymmetricGrid n (m - finrank ℝ E) (second W),
          (rowMap (rows a (q + vectorShift b u))).adjoint x = (rowMap (rows a q)).adjoint x) ∧
      (𝔼 x : SymmetricGrid n m W, if event (SymmetricGrid.perturb a x) then (1 : ℝ) else 0) ≤
        2 * (𝔼 u : SymmetricGrid n (m - finrank ℝ E) (second W),
          𝔼 y : SymmetricGrid n m (first W),
            if event (rows a (baseDraw W y + vectorShift b u)) then (1 : ℝ) else 0) := by
  have hh := hs.exists_complement hn hw (by simpa using hm)
  rw [Fintype.card_fin] at hh
  obtain ⟨b, hb⟩ := hh
  exact ⟨b, hb, fun _ hx => hb.adjoint_eq hx a, hb.compare_vector hn hm hw a event⟩

theorem matrix_split (hn : 2 ≤ n) (hw : (n : ℝ) ^ 100000 ≤ W)
    {E : Submodule ℝ (J → ℝ)} {v : EuclideanSpace ℝ J}
    (hs : Scheduled W R B H z p K T A F G v E) (a : Fin m → S) :
    ∃ b : Fin (n * (n + 1) / 2 - finrank ℝ E) → J → ℤ, IsComplement W E b ∧
      (∀ u : EuclideanSpace ℝ _, ‖u‖ ≤ ‖∑ i, u i • matrix (b i)‖) ∧
      ∀ Y : S, (coef Y).ofLp ∈ E → ∀ q : Shift n m,
        ∀ u : Fin m → Fin (n * (n + 1) / 2 - finrank ℝ E) → Fin (second W),
          rowMap (rows a (q + matrixShift b u)) Y = rowMap (rows a q) Y := by
  have hd : Fintype.card J = n * (n + 1) / 2 := by
    rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1)]
  have hh := hs.exists_complement hn hw (hd.le.trans (Nat.div_le_of_le_mul (by nlinarith only [hn])))
  rw [hd] at hh
  obtain ⟨b, hb⟩ := hh
  exact ⟨b, hb, hb.matrix_lower, fun _ hy => hb.apply_eq hy a⟩

theorem no_columns :
    ∃ b : Fin 0 → Fin m → ℤ, IsComplement W ⊤ b ∧
      ∀ u : EuclideanSpace ℝ (Fin 0), (∑ i, u i • column (b i)) = 0 := by
  refine ⟨Fin.elim0, ⟨?_, fun i => Fin.elim0 i, ?_, ?_⟩, fun _ => by simp⟩
  · simp
  · simp [Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ 0]
  · rw [Submodule.map_top, LinearEquiv.range]
    simp

theorem conditional_matrix {E : Submodule ℝ (J → ℝ)} {b : Fin r → J → ℤ}
    (hb : IsComplement W E b) (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (hw : (n : ℝ) ^ 100000 ≤ W)
    (a : Fin m → S) (Q : (Fin m → S) → Prop) [DecidablePred Q]
    (L : SymmetricGrid n m (first W) → Prop)
    (D : SymmetricGrid n m (first W) → (Fin m → Fin r → Fin (second W)) → Prop)
    [DecidablePred L] [∀ y, DecidablePred (D y)] {α β : ℝ}
    (hQ : ∀ y u, Q (rows a (baseDraw W y + matrixShift b u)) → L y ∧ D y u)
    (hL : (𝔼 y, if L y then (1 : ℝ) else 0) ≤ α) (hβ : 0 ≤ β)
    (hD : ∀ y, L y → (𝔼 u, if D y u then (1 : ℝ) else 0) ≤ β) :
    (𝔼 x : SymmetricGrid n m W, if Q (SymmetricGrid.perturb a x) then (1 : ℝ) else 0) ≤
      2 * (α * β) :=
  two_tests Q a (fun y u => rows a (baseDraw W y + matrixShift b u))
    (hb.compare_matrix hn hm hw a Q) L D hQ hL hβ hD

end Optimlib.Examples.AuxiliaryGrid

#print axioms Optimlib.AuxiliaryGrid.center
#print axioms Optimlib.AuxiliaryGrid.compare_ratio
#print axioms Optimlib.AuxiliaryGrid.compare
#print axioms Optimlib.AuxiliaryGrid.radius
#print axioms Optimlib.AuxiliaryGrid.second
#print axioms Optimlib.AuxiliaryGrid.widths
#print axioms Optimlib.exists_rounded_basis
#print axioms Optimlib.AuxiliaryGrid.IsComplement.shift_le
#print axioms Optimlib.AuxiliaryGrid.first
#print axioms Optimlib.AuxiliaryGrid.baseDraw
#print axioms Optimlib.AuxiliaryGrid.compare_rows
#print axioms Optimlib.AuxiliaryGrid.IsComplement.compare_vector
#print axioms Optimlib.AuxiliaryGrid.IsComplement.compare_matrix
#print axioms Optimlib.SymmetricMatrix.norm_upper_le_norm
#print axioms Optimlib.AuxiliaryGrid.rows
#print axioms Optimlib.AuxiliaryGrid.rows_gridPoint
#print axioms Optimlib.AuxiliaryGrid.vectorShift
#print axioms Optimlib.AuxiliaryGrid.matrixShift
#print axioms Optimlib.AuxiliaryGrid.matrix
#print axioms Optimlib.AuxiliaryGrid.matrix_entry
#print axioms Optimlib.AuxiliaryGrid.IsComplement.matrix_lower
#print axioms Optimlib.AuxiliaryGrid.IsComplement.matrix_inner
#print axioms Optimlib.AuxiliaryGrid.IsComplement.matrix_span
#print axioms Optimlib.AuxiliaryGrid.rows_vectorShift
#print axioms Optimlib.AuxiliaryGrid.rows_matrixShift
#print axioms Optimlib.AuxiliaryGrid.IsComplement.adjoint_eq
#print axioms Optimlib.AuxiliaryGrid.IsComplement.apply_eq
#print axioms Optimlib.ProfileRecord.Fresh.matrix_test
#print axioms Optimlib.ProfileRecord.Fresh.second_test
#print axioms Optimlib.AuxiliaryGrid.two_tests
#print axioms Optimlib.AuxiliaryGrid.column
#print axioms Optimlib.AuxiliaryGrid.IsComplement
#print axioms Optimlib.AuxiliaryGrid.IsComplement.orthogonal
#print axioms Optimlib.AuxiliaryGrid.IsComplement.entry
#print axioms Optimlib.AuxiliaryGrid.exists_complement
#print axioms Optimlib.ProfileRecord.Scheduled.exists_complement
#print axioms Optimlib.exists_contractive_leftInverse
#print axioms Optimlib.AuxiliaryGrid.measurements
#print axioms Optimlib.AuxiliaryGrid.vector_measurements
#print axioms Optimlib.AuxiliaryGrid.IsComplement.vector_test
#print axioms Optimlib.TranslationCount.Stable.cover
#print axioms Optimlib.Examples.AuxiliaryGrid.vector_split
#print axioms Optimlib.Examples.AuxiliaryGrid.matrix_split
#print axioms Optimlib.Examples.AuxiliaryGrid.no_columns
#print axioms Optimlib.Examples.AuxiliaryGrid.conditional_matrix
