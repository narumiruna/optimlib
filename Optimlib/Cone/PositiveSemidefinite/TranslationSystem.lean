module

public import Optimlib.Analysis.TranslationCost
public import Optimlib.Cone.PositiveSemidefinite.TranslationMap

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.TranslationCount

open RationalSubspace PenalizedMinimizer Real
open scoped RealInnerProductSpace

variable {n m W : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "Y" => EuclideanSpace ℝ (Sym2 (Fin n))
local notation "Grid" => SymmetricGrid n m W

abbrev Spaces (n m : ℕ) := Submodule ℝ (Fin m → ℝ) × Submodule ℝ (Sym2 (Fin n) → ℝ)

def gridSystem (n m W : ℕ) : System (SymmetricGrid n m W) (Shift n m) (Spaces n m) where
  point := gridPoint
  size z := ‖shiftMap z‖
  size_zero := by simp
  size_add := fun x y => by rw [map_add]; exact norm_add_le _ _
  valid a s := IsRational a.1 ∧ IsRational a.2 ∧ cost W a.1 ≤ s ∧ cost W a.2 ≤ s
  shifts a := (annihilator a.1 a.2).comap shiftMap

theorem valid_zero (n m W : ℕ) : (gridSystem n m W).valid ⊥ 0 := by
  have zero (ι : Type) [Fintype ι] : IsRational (⊥ : Submodule ℝ (ι → ℝ)) ∧
      cost W (⊥ : Submodule ℝ (ι → ℝ)) ≤ 0 := by
    have hz := finrank_coordinate (∅ : Finset ι)
    rw [Finset.card_empty, Submodule.finrank_eq_zero] at hz
    rw [← hz, cost, height_coordinate, finrank_coordinate]
    exact ⟨isRational_coordinate _, by simp⟩
  exact ⟨(zero _).1, (zero _).1, (zero _).2, (zero _).2⟩

theorem shifts_anti {a b : Spaces n m} (hle : a ≤ b) :
    (gridSystem n m W).shifts b ≤ (gridSystem n m W).shifts a :=
  fun _ h => annihilator_anti hle.1 hle.2 h

variable {T : Finset (SymmetricGrid n m W)} {s : ℝ} {a b : Spaces n m}

def Step.relax (h : Step (gridSystem n m W) T b W s) (hle : a ≤ b) :
    Step (gridSystem n m W) T a W s :=
  { h with
    restrict := fun j => (h.restrict j).trans (shifts_anti hle)
    allowed := fun j l => shifts_anti hle (h.allowed j l) }

/-- Tang and Lim, arXiv:2612.27844, (19). -/
def Cross (T : Finset Grid) (x : Grid → X) (y : Grid → Y) (ε : ℝ) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, ∀ z z' : Shift n m, gridPoint u + z = gridPoint v + z' →
    ⟪x u, shiftMap (z - z') (y v)⟫ ≤ ε

/-- Tang and Lim, arXiv:2612.27844, (36)–(37). -/
theorem Cross.normalized {x : SymmetricGrid n m W → EuclideanSpace ℝ (Fin m)}
    {y : SymmetricGrid n m W → EuclideanSpace ℝ (Sym2 (Fin n))} {ε : ℝ} (h : Cross T x y ε)
    {u v : Grid} (hu : u ∈ T) (hv : v ∈ T) {z z' : Shift n m}
    (hz : z ∈ (gridSystem n m W).shifts a) (hz' : z' ∈ (gridSystem n m W).shifts a)
    (he : gridPoint u + z = gridPoint v + z') (e : X) (f : Y)
    (he' : 0 < ⟪e, x u⟫) (hf : 0 < ⟪f, y v⟫) :
    ⟪normal a.1 e (x u), shiftMap (z - z') (normal a.2 f (y v))⟫ ≤ ε / (⟪e, x u⟫ * ⟪f, y v⟫) := by
  have ha : shiftMap (z - z') ∈ annihilator a.1 a.2 :=
    ((gridSystem n m W).shifts a).sub_mem hz hz'
  rw [inner_normal ha]
  exact div_le_div_of_nonneg_right (h u hu v hv z z' he) (mul_pos he' hf).le

end Optimlib.TranslationCount
