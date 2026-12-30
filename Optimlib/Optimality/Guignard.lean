/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Optimality.FirstOrder
public import Optimlib.Cone.Moreau

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.NLP

variable {X ι κ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X]
variable {f : X → ℝ} {g : ι → X → ℝ} {h : κ → X → ℝ} {x : X}

def ACQ (g : ι → X → ℝ) (h : κ → X → ℝ) (x : X) : Prop :=
  posTangentConeAt (feasibleSet g h) x = linearizedCone g h x

def GCQ (g : ι → X → ℝ) (h : κ → X → ℝ) (x : X) : Prop :=
  conePolar (posTangentConeAt (feasibleSet g h) x) = conePolar (linearizedCone g h x)

theorem ACQ.gcq (hq : ACQ g h x) : GCQ g h x := congrArg conePolar hq

variable [Fintype ι] [Fintype κ]

theorem MFCQ.acq (hq : MFCQ g h x) (hx : x ∈ feasibleSet g h)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hh : ∀ j, ContDiffAt ℝ 1 (h j) x) : ACQ g h x :=
  hq.posTangentConeAt_eq_linearizedCone hx hg hh

theorem GCQ.exists_kkt (hq : GCQ g h x) (hx : x ∈ feasibleSet g h)
    (hmin : IsLocalMinOn f (feasibleSet g h) x) (hf : DifferentiableAt ℝ f x) :
    ∃ μ ν, KKT f g h x μ ν := by
  have hp : -gradient f x ∈ conePolar (posTangentConeAt (feasibleSet g h) x) := by
    apply mem_conePolar.mpr
    intro d hd
    rw [inner_neg_left, neg_nonpos, inner_gradient_left]
    exact hmin.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt hd
  unfold GCQ at hq
  rw [hq] at hp
  refine exists_kkt_of_linearizedCone hx fun d hd => ?_
  simpa only [inner_neg_left, neg_nonpos] using mem_conePolar.mp hp d hd

end Optimlib.NLP
