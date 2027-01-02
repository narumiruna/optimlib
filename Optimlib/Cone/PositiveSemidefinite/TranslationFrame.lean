module

public import Optimlib.Cone.PositiveSemidefinite.TranslationGeometry
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.TranslationCount

open InnerProductSpace
open scoped RealInnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "X" => EuclideanSpace ℝ ι
local notation "Y" => EuclideanSpace ℝ κ

/-- Tang and Lim, arXiv:2612.27844, Appendix C.2, (107). -/
structure Frame (E : Submodule ℝ (ι → ℝ)) (S : Set X) (N H q : ℝ) where
  vec : ι → X
  bound : ∀ i, Direction E (N * H ^ 29) (vec i)
  small : ∀ i, ∀ x ∈ S, |⟪x, vec i⟫| ≤ N * H ^ 31 / q
  expand : ∀ v : X, residual E v = v → ∃ b : ι → ℝ, v = ∑ i, b i • vec i

/-- Tang and Lim, arXiv:2612.27844, (33). -/
def target (H t : ℝ) (e : X) (f : Y) (c : X × Y) : Y →L[ℝ] X :=
  H ^ 90 • (rankOne ℝ c.1 f - rankOne ℝ e c.2) + t • rankOne ℝ e f

end Optimlib.TranslationCount
