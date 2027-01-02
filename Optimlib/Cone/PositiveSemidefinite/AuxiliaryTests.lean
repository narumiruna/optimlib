module

public import Optimlib.Analysis.FreshProfile
public import Optimlib.Cone.PositiveSemidefinite.AuxiliaryProbability
public import Optimlib.Cone.PositiveSemidefinite.VectorMeasurements

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators RealInnerProductSpace

namespace Optimlib

open AuxiliaryGrid SymmetricMatrix

variable {n m W : ℕ} {ρ φ : ℝ}

local notation "J" => Sym2 (Fin n)
local notation "S" => SymmetricMatrix (Fin n)

theorem ProfileRecord.Fresh.matrix_test {Y : S} (h : ProfileRecord.Fresh W (coef Y) ρ φ)
    {H : ℕ} (h₁ : (W : ℝ) ^ (0.25 : ℝ) ≤ (H : ℝ)) (h₂ : (H : ℝ) ≤ 2 * W)
    (A : S) (c : ℝ) (f : (J → Fin H) → ℝ)
    (hf : ∀ x, |⟪A + matrix (fun j => (x j).val), Y⟫ - c - f x| ≤ 5 * ρ) :
    (𝔼 x, if |f x| ≤ 5 * ρ then (1 : ℝ) else 0) ≤ (W : ℝ) ^ (-φ) := by
  refine h.transfer h₁ h₂ (upper A).ofLp c f fun x => ?_
  have hh := hf x
  rw [← inner_upper_coef] at hh
  simpa [matrix, column, integerPoint, PiLp.inner_apply, mul_comm] using hh

theorem ProfileRecord.Fresh.second_test {Y : S} (h : ProfileRecord.Fresh W (coef Y) ρ φ)
    (hn : 2 ≤ n) (hw : (n : ℝ) ^ 100000 ≤ W)
    (c : ℝ) (f : (J → Fin (second W)) → ℝ)
    (hf : ∀ x, |⟪matrix (fun j => (x j).val), Y⟫ - c - f x| ≤ 5 * ρ) :
    (𝔼 x, if |f x| ≤ 5 * ρ then (1 : ℝ) else 0) ≤ (W : ℝ) ^ (-φ) := by
  obtain ⟨_, _, _, _, h₁, h₂, _⟩ := widths hn hw
  exact h.matrix_test h₁ h₂ 0 c f (by simpa only [zero_add] using hf)

/-- Tang and Lim, arXiv:2612.27844, §5.1, (48). -/
theorem AuxiliaryGrid.two_tests {Ω Θ : Type*} [Fintype Ω] [Fintype Θ] {α β : ℝ}
    (P : (Fin m → S) → Prop) [DecidablePred P] (a : Fin m → S) (sample : Ω → Θ → Fin m → S)
    (h : (𝔼 u : SymmetricGrid n m W, if P (SymmetricGrid.perturb a u) then (1 : ℝ) else 0) ≤
      2 * (𝔼 p, 𝔼 v, if P (sample v p) then (1 : ℝ) else 0))
    (F : Ω → Prop) (G : Ω → Θ → Prop) [DecidablePred F] [∀ v, DecidablePred (G v)]
    (hfit : ∀ v p, P (sample v p) → F v ∧ G v p)
    (hF : (𝔼 v, if F v then (1 : ℝ) else 0) ≤ α) (hβ : 0 ≤ β)
    (hG : ∀ v, F v → (𝔼 p, if G v p then (1 : ℝ) else 0) ≤ β) :
    (𝔼 u : SymmetricGrid n m W, if P (SymmetricGrid.perturb a u) then (1 : ℝ) else 0) ≤
      2 * (α * β) := by
  rw [expect_comm univ univ (fun p v => if P (sample v p) then (1 : ℝ) else 0)] at h
  refine h.trans (mul_le_mul_of_nonneg_left
    (le_trans ?_ (mul_le_mul_of_nonneg_right hF hβ)) zero_le_two)
  rw [expect_mul]
  refine expect_le_expect fun v _ => ?_
  by_cases hv : F v
  · rw [ite_eq_left hv, one_mul]
    refine le_trans (expect_le_expect fun p _ => ?_) (hG v hv)
    by_cases hp : P (sample v p)
    · rw [ite_eq_left hp, ite_eq_left (hfit v p hp).2]
    rw [ite_eq_right hp]
    split <;> norm_num
  have hf (p) : ¬P (sample v p) := fun hp => hv (hfit v p hp).1
  simp [hf, hv]

end Optimlib
