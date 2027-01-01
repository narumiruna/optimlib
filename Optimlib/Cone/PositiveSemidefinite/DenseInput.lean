module

public import Optimlib.Analysis.RationalBits
public import Optimlib.Cone.PositiveSemidefinite.Grid

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators

noncomputable section

namespace Optimlib

inductive GridNoise where
  | full
  | identity

abbrev GridNoise.order : GridNoise → ℕ → ℕ
  | .full, n => n
  | .identity, _ => 1

instance (g : GridNoise) (n : ℕ) [NeZero n] : NeZero (g.order n) := by
  cases g <;> simp only [GridNoise.order] <;> infer_instance

structure DenseSDP (n m : ℕ) where
  A₀ : Matrix (Fin n) (Fin n) ℚ
  b : Fin m → ℚ
  A : Fin m → Matrix (Fin n) (Fin n) ℚ
  symm₀ : A₀.IsSymm
  symm : ∀ i, (A i).IsSymm

namespace DenseSDP

open SymmetricGrid

variable {n m ℓ : ℕ} (P : DenseSDP n m)

local notation "S" => SymmetricMatrix (Fin n)

def matrixBits (X : Matrix (Fin n) (Fin n) ℚ) : ℕ := ∑ i, ∑ j, rationalBits (X i j)

def denseBits : ℕ :=
  (2 * n.size + 1) + (2 * m.size + 1) + matrixBits P.A₀ +
    (∑ i, rationalBits (P.b i)) + ∑ i, matrixBits (P.A i)

def inputBits (g : GridNoise) (ℓ : ℕ) : ℕ :=
  P.denseBits + Fintype.card (BitIndex (g.order n) m ℓ)

theorem inputBits_full (ℓ : ℕ) :
    P.inputBits .full ℓ = P.denseBits + m * (n * (n + 1) / 2) * ℓ := by
  rw [inputBits, GridNoise.order, card_bitIndex]

theorem inputBits_identity (ℓ : ℕ) :
    P.inputBits .identity ℓ = P.denseBits + m * ℓ := by
  rw [inputBits, card_bitIndex, GridNoise.order]
  simp

theorem inputBits_pos (g : GridNoise) (ℓ : ℕ) : 0 < P.inputBits g ℓ := by
  unfold inputBits denseBits
  positivity

theorem denseBits_le (g : GridNoise) (ℓ : ℕ) : P.denseBits ≤ P.inputBits g ℓ :=
  Nat.le_add_right _ _

theorem dimensions_le : n * n ≤ P.denseBits ∧ m ≤ P.denseBits := by
  have h₁ : n * n ≤ matrixBits P.A₀ := by
    calc
      _ = ∑ _i : Fin n, ∑ _j : Fin n, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ => rationalBits_pos _
  have h₂ : m ≤ ∑ i, rationalBits (P.b i) := by
    calc
      _ = ∑ _i : Fin m, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => rationalBits_pos _
  unfold denseBits
  omega

theorem noiseBits_le [NeZero n] [NeZero m] (g : GridNoise) (ℓ : ℕ) :
    ℓ ≤ P.inputBits g ℓ := by
  rw [inputBits, card_bitIndex]
  have hd := NeZero.pos (g.order n)
  have ht : 0 < g.order n * (g.order n + 1) / 2 := by
    apply Nat.div_pos _ (by decide)
    nlinarith
  exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (NeZero.pos m) ht)).trans (Nat.le_add_left _ _)

def castMatrix (X : Matrix (Fin n) (Fin n) ℚ) (hX : X.IsSymm) : S :=
  SymmetricMatrix.ofMatrix (X.map Rat.cast) (Matrix.IsHermitian.ext fun i j => by
    simp only [Matrix.map_apply, star_trivial, hX.apply i j])

def cost : S := castMatrix P.A₀ P.symm₀

def rhs : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i => (P.b i : ℝ)

def rows (i : Fin m) : S := castMatrix (P.A i) (P.symm i)

theorem cost_apply (j k : Fin n) : P.cost.toMatrix j k = (P.A₀ j k : ℝ) := rfl

theorem rhs_apply (i : Fin m) : P.rhs i = (P.b i : ℝ) := rfl

theorem rows_apply (i : Fin m) (j k : Fin n) : (P.rows i).toMatrix j k = (P.A i j k : ℝ) := rfl

theorem rhs_ne_zero (hb : P.b ≠ 0) : P.rhs ≠ 0 := by
  intro he
  apply hb
  funext i
  have h : P.rhs i = 0 := by rw [he]; rfl
  simpa [rhs_apply] using h

abbrev Draw (g : GridNoise) (n m ℓ : ℕ) := SymmetricGrid (g.order n) m (2 ^ ℓ)

def sample : (g : GridNoise) → Draw g n m ℓ → Fin m → S
  | .full => perturb P.rows
  | .identity => perturbIdentity P.rows

theorem respectsShifts (g : GridNoise) (ℓ : ℕ) : RespectsShifts (P.sample (ℓ := ℓ) g) := by
  cases g
  · exact respectsShifts_perturb P.rows
  · exact respectsShifts_perturbIdentity P.rows

def increment : (g : GridNoise) → Draw g n m ℓ → Fin m → Fin n → Fin n → Fin (2 ^ ℓ)
  | .full, u, i, j, k => u i s(j, k)
  | .identity, u, i, j, k => if j = k then u i s((0 : Fin 1), (0 : Fin 1)) else 0

theorem sample_apply (g : GridNoise) (u : Draw g n m ℓ) (i : Fin m) (j k : Fin n) :
    (P.sample g u i).toMatrix j k = (P.A i j k : ℝ) + (increment g u i j k).val := by
  cases g
  · exact perturb_apply _ _ _ _ _
  · by_cases h : j = k <;> simp [sample, perturbIdentity, increment, h, rows_apply]

def realized (g : GridNoise) (u : Draw g n m ℓ) : DenseSDP n m where
  A₀ := P.A₀
  b := P.b
  A i := Matrix.of fun j k => P.A i j k + (increment g u i j k).val
  symm₀ := P.symm₀
  symm i := by
    ext j k
    simp only [Matrix.transpose_apply, Matrix.of_apply, (P.symm i).apply j k]
    cases g
    · simp [increment, Sym2.eq_swap (a := k) (b := j)]
    · simp [increment, eq_comm (a := k) (b := j)]

theorem realized_rows (g : GridNoise) (u : Draw g n m ℓ) : (P.realized g u).rows = P.sample g u := by
  funext i
  ext j k
  simp [rows_apply, realized, sample_apply]

end DenseSDP

end Optimlib
