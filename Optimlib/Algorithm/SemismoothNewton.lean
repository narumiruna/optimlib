/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.SemismoothNewtonFamily
public import Optimlib.Analysis.Semismooth

/-!
# Newton iteration with Bouligand and Clarke Jacobians

Bouligand regularity suffices for choices from the Bouligand Jacobian. Clarke
regularity covers every Clarke choice and thus also every Bouligand choice.
Strong semismoothness gives a uniform quadratic estimate on a neighborhood.
-/

@[expose] public section

set_option autoImplicit false

open Filter Metric Set
open scoped Topology

namespace Optimlib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E}

/-- A Bouligand orbit is also a Clarke orbit, with exactly the same matrices. -/
theorem IsSemismoothNewtonOrbit.clarkeJacobian {x : ℕ → E} {V : ℕ → E →L[ℝ] F}
    (h : IsSemismoothNewtonOrbit f (bJacobian f) x V) :
    IsSemismoothNewtonOrbit f (clarkeJacobian f) x V :=
  ⟨fun k => bJacobian_subset_clarkeJacobian f _ (h.mem k), h.step⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A local Lipschitz bound gives the Newton family hypotheses for Bouligand matrices. -/
theorem LocallyLipschitzAt.bJacobian_family (hf : LocallyLipschitzAt f p) :
    IsNewtonFamilyAt (bJacobian f) p := by
  obtain ⟨K, s, hs, hK⟩ := hf
  refine ⟨?_, ⟨K, eventually_bJacobian_norm_le hK hs⟩, fun hx hV hm =>
    mem_bJacobian_of_tendsto hx hV hm⟩
  filter_upwards [eventually_eventually_nhds.mpr hs] with x hx using bJacobian_nonempty hK hx

/-- A local Lipschitz bound also controls the convexified family. -/
theorem LocallyLipschitzAt.clarkeJacobian_family (hf : LocallyLipschitzAt f p) :
    IsNewtonFamilyAt (clarkeJacobian f) p := by
  obtain ⟨K, s, hs, hK⟩ := hf
  refine ⟨?_, ⟨K, eventually_clarkeJacobian_norm_le hK hs⟩, fun hx hV hm =>
    mem_clarkeJacobian_of_tendsto hK hs hx hV hm⟩
  filter_upwards [eventually_eventually_nhds.mpr hs] with x hx using clarkeJacobian_nonempty hK hx

/-- Bouligand regularity gives a common inverse bound for nearby Bouligand selections. -/
theorem LocallyLipschitzAt.bJacobian_regular_near (hf : LocallyLipschitzAt f p)
    (hi : ∀ V ∈ bJacobian f p, V.IsInvertible) :
    ∃ r > 0, ∃ M > 0, ∀ x ∈ closedBall p r, (bJacobian f x).Nonempty ∧
      ∀ V ∈ bJacobian f x, V.IsInvertible ∧ ‖V.inverse‖ ≤ M :=
  newtonFamily_regular_near hf.bJacobian_family hi

/-- Clarke regularity gives a common inverse bound for the full convexified family. -/
theorem LocallyLipschitzAt.clarkeJacobian_regular_near (hf : LocallyLipschitzAt f p)
    (hi : ∀ V ∈ clarkeJacobian f p, V.IsInvertible) :
    ∃ r > 0, ∃ M > 0, ∀ x ∈ closedBall p r, (clarkeJacobian f x).Nonempty ∧
      ∀ V ∈ clarkeJacobian f x, V.IsInvertible ∧ ‖V.inverse‖ ≤ M :=
  newtonFamily_regular_near hf.clarkeJacobian_family hi

/-- Superlinear convergence for arbitrary Bouligand selections at a Bouligand-regular root. -/
theorem SemismoothAt.semismoothNewton_local_bJacobian (hf : SemismoothAt f p)
    (hp : f p = 0) (hi : ∀ V ∈ bJacobian f p, V.IsInvertible) :
    ∃ r, SemismoothNewtonBall f (bJacobian f) p r := by
  apply semismoothNewton_local hp hf.lipschitz.bJacobian_family hi
  intro ε hε
  filter_upwards [hf.remainder ε hε] with x hx V hV using
    hx V (bJacobian_subset_clarkeJacobian f x hV)

/-- Superlinear convergence for arbitrary Clarke selections at a Clarke-regular root. -/
theorem SemismoothAt.semismoothNewton_local_clarkeJacobian (hf : SemismoothAt f p)
    (hp : f p = 0) (hi : ∀ V ∈ clarkeJacobian f p, V.IsInvertible) :
    ∃ r, SemismoothNewtonBall f (clarkeJacobian f) p r :=
  semismoothNewton_local hp hf.lipschitz.clarkeJacobian_family hi hf.remainder

/-- Quadratic convergence for Bouligand selections does not require Clarke regularity. -/
theorem StronglySemismoothAt.semismoothNewton_local_bJacobian (hf : StronglySemismoothAt f p)
    (hp : f p = 0) (hi : ∀ V ∈ bJacobian f p, V.IsInvertible) :
    ∃ r C, SemismoothNewtonQuadraticBall f (bJacobian f) p r C := by
  apply semismoothNewton_local_quadratic hp hf.lipschitz.bJacobian_family hi
  obtain ⟨C, hC, h⟩ := hf.quadratic
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with x hx V hV using hx V (bJacobian_subset_clarkeJacobian f x hV)

/-- Quadratic convergence for arbitrary Clarke selections at a Clarke-regular root. -/
theorem StronglySemismoothAt.semismoothNewton_local_clarkeJacobian (hf : StronglySemismoothAt f p)
    (hp : f p = 0) (hi : ∀ V ∈ clarkeJacobian f p, V.IsInvertible) :
    ∃ r C, SemismoothNewtonQuadraticBall f (clarkeJacobian f) p r C :=
  semismoothNewton_local_quadratic hp hf.lipschitz.clarkeJacobian_family hi hf.quadratic

end Optimlib
