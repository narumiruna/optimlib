/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# From the Newton equation to an objective certificate

The final solve supplies the multiplier for the very same point whose cost
is compared with every feasible objective. No optimizer is assumed.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

theorem path_certificate {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {K : ProperCone ℝ E} {φ : E → ℝ} {H : E → E →L[ℝ] E} {ν t ε : ℝ}
    {A : E →L[ℝ] F} {b : F} {c x : E} (h : ConicBarrier K φ H ν)
    (hA : Function.Surjective A) (hx : PathNear K A b c φ H t x) (hε : 0 < ε) :
    let k := pathSqrtCount ν t ε
    let s := pathWeight ν t k
    let z := pathPoint A c φ H ν t x k
    let p := pathPair A c φ H s z
    let y := -(s⁻¹ • p.2)
    PathNear K A b c φ H s z ∧ z ∈ conicFeasible K A b ∧
    EqualityNewtonDirection A (H z) (s • c + gradient φ z) p.1 p.2 ∧
    y ∈ conicDualFeasible K A c ∧
    (∀ v ∈ conicFeasible K A b, ⟪b, y⟫ ≤ ⟪c, v⟫) ∧
    ⟪c, z⟫ ≤ ⟪b, y⟫ + ε := by
  intro k s z p y
  have hz := h.iterate_near hA hx k
  have hy := h.iterate_dual hA hx k
  exact ⟨hz, ⟨hz.eq, interior_subset hz.mem⟩, h.pair_spec hA hz.mem c s, hy,
    fun _ hv => conic_weak_duality hv hy,
    sub_le_iff_le_add'.mp (h.gap_le_epsilon hA hx hε (pathCount_le_sqrtCount h.one_le))⟩

/-- The positive dual requires c − A* y, even if c = 0. For the fixed point
x = 1, using a plus sign admits y = 1 and would give the false bound 1 ≤ 0. -/
theorem wrong_slack_breaks_weak_duality :
    let K := nonnegOrthant (Fin 1)
    let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let x : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let c : EuclideanSpace ℝ (Fin 1) := 0
    x ∈ conicFeasible K A x ∧
    c + A.adjoint x ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin 1))) ∧
    x ∉ conicDualFeasible K A c ∧ ⟪c, x⟫ < ⟪x, x⟫ := by
  intro K A x c
  have hx : x ∈ conicFeasible K A x :=
    ⟨rfl, fun i => by fin_cases i; norm_num [x]⟩
  have hbad : ⟪c, x⟫ < ⟪x, x⟫ := by norm_num [c, x, PiLp.inner_apply]
  refine ⟨hx, ?_, fun hy => hbad.not_ge (conic_weak_duality hx hy), hbad⟩
  simpa only [K, c, A, innerDual_nonnegOrthant, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, zero_add] using hx.2

end Optimlib.Examples

#print axioms Optimlib.Examples.path_certificate
#print axioms Optimlib.Examples.wrong_slack_breaks_weak_duality
