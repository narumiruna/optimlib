module

public import Optimlib.Analysis.PivotPredictions
public import Optimlib.Analysis.SchurPivot

@[expose] public section

set_option autoImplicit false

open Matrix Finset

noncomputable section

namespace Optimlib.PivotRecords

open SchurPivot

variable {n m W : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℝ

def Active.sign (t : Active n m) : ℝ := if t.val.2.1 then 1 else -1

theorem Active.sign_cases (t : Active n m) : t.sign = 1 ∨ t.sign = -1 := by
  unfold Active.sign
  split <;> simp

def pencil (A : Fin m → M) (c : M) (δ : ℝ) (x : Fin m → ℝ) (w : ℝ) : M :=
  w • c + ∑ i, x i • A i + δ • (1 : M)

def Fits (t : Active n m) (A : Fin m → M) (c : M) (b : Fin m → ℝ) (δ : ℝ)
    (E : Submodule ℝ (Fin m → ℝ)) : Prop :=
  ∃ x ∈ E, x t.val.1 = t.sign ∧ (∀ i, |x i| ≤ 1) ∧ ∃ (w : ℝ) (H K : M),
    let Z := pencil A c δ x w
    let G := graph Z K * H * (graph Z K)ᵀ
    Z.PosDef ∧ IsPartialInverse Z (trailing t) K ∧
      (∀ i j, |residual Z K i j| ≤ 1 / 8) ∧ H.IsSymm ∧
      ∀ a, t.val.2.2.1 = some a → H a a = 1 ∧ G a a = 1 ∧
        ∀ i, |(A i * G).trace - w * b i| < 1 / (8 * m)

def draw (base : Fin m → M) (u : SymmetricGrid n m W) (i : Fin m) : M :=
  Matrix.of fun j k => base i j k + (u i s(j, k)).val

def known (t : Active n m) (base : Fin m → M)
    (z : {i // i ∉ entries t} → Fin W) (i : Fin m) : M :=
  Matrix.of fun j k => base i j k +
    if h : (i, s(j, k)) ∈ entries t then 0 else ((z ⟨(i, s(j, k)), h⟩).val : ℝ)

def prediction (t : Active n m) (x r : Fin m → ℝ) (L : M) (i : Fin m) (j k : Fin n) : ℝ :=
  if i = t.val.1 then
    -t.sign * (L j k + ∑ l ∈ univ.erase t.val.1,
      if (l, s(j, k)) ∈ entries t then x l * r l else 0)
  else r i

end Optimlib.PivotRecords
