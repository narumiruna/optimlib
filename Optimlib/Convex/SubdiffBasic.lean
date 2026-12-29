module

public import Optimlib.Convex.Epigraph
public import Mathlib.Analysis.Convex.Intrinsic
import Optimlib.Duality.AffineBound
import Mathlib.Analysis.InnerProductSpace.Continuous

public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → EReal} {x : H}

theorem convexSubdiff_eq_empty_of_not_finite (hx : ¬ (f x ≠ ⊤ ∧ f x ≠ ⊥)) :
    convexSubdiff f x = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hu => hx ⟨hu.1, hu.2.1⟩

theorem convexSubdiff_eq_iInter (ht : f x ≠ ⊤) (hb : f x ≠ ⊥) :
    convexSubdiff f x =
      ⋂ y, ⋂ r : ℝ, ⋂ (_ : f y < (r : EReal)), {u | ⟪u, y - x⟫ ≤ r - (f x).toReal} := by
  ext u
  simp only [mem_convexSubdiff, ht, hb, ne_eq, not_false_eq_true, true_and,
    mem_iInter, mem_ofPred_eq, le_sub_iff_add_le', ← EReal.coe_le_coe_iff, EReal.coe_add,
    EReal.coe_toReal ht hb, EReal.le_of_forall_lt_iff_le]

theorem convex_convexSubdiff (f : H → EReal) (x : H) : Convex ℝ (convexSubdiff f x) := by
  by_cases h : f x ≠ ⊤ ∧ f x ≠ ⊥
  · rw [convexSubdiff_eq_iInter h.1 h.2]
    exact convex_iInter fun _ => convex_iInter fun _ => convex_iInter fun _ =>
      convex_halfSpace_le ⟨fun _ _ => inner_add_left _ _ _, fun _ _ => real_inner_smul_left _ _ _⟩ _
  · rw [convexSubdiff_eq_empty_of_not_finite h]
    exact convex_empty

theorem isClosed_convexSubdiff (f : H → EReal) (x : H) : IsClosed (convexSubdiff f x) := by
  by_cases h : f x ≠ ⊤ ∧ f x ≠ ⊥
  · rw [convexSubdiff_eq_iInter h.1 h.2]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  · rw [convexSubdiff_eq_empty_of_not_finite h]
    exact isClosed_empty

variable [FiniteDimensional ℝ H]

theorem convexSubdiff_nonempty_of_mem_intrinsicInterior (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hx : x ∈ intrinsicInterior ℝ (effectiveDomain f)) :
    (convexSubdiff f x).Nonempty := by
  let e := (stdOrthonormalBasis ℝ H).repr
  let A := e.toContinuousLinearEquiv.toContinuousLinearMap
  let B : H →L[ℝ] EuclideanSpace ℝ Empty := 0
  have hfix : ∀ z, z ∈ Mixed.polyhedron B 0 A (A x) ↔ z = x := by
    intro z
    change (B z ≤ 0 ∧ e z = e x) ↔ z = x
    simp [B, e.injective.eq_iff]
  obtain ⟨μ, ν, _, h⟩ := Mixed.exists_affine_multipliers (B := B) (d := 0) (A := A) (b := A x)
    (p := (f x).toReal) ((convex_realEpigraph_iff_on_domain hf).mp hc)
    ⟨x, hx, (hfix x).mpr rfl⟩ (fun z hz => ((hfix z).mp hz.2).symm ▸ le_rfl)
  refine ⟨-e.symm ν, subgradient_of_support_on_domain hf (intrinsicInterior_subset hx) ?_⟩
  intro y hy
  have h' := h y hy
  simp [B] at h'
  rw [← map_sub, show A (y - x) = e (y - x) from rfl, real_inner_comm, e.inner_map_eq_flip] at h'
  rw [inner_neg_left, real_inner_comm]
  linarith

theorem convexSubdiff_coe_nonempty {g : H → ℝ} (hc : ConvexOn ℝ univ g) (x : H) :
    (convexSubdiff (fun y => (g y : EReal)) x).Nonempty := by
  apply convexSubdiff_nonempty_of_mem_intrinsicInterior (isProperFunction_coe g)
    (convex_realEpigraph_coe_iff.mpr hc)
  apply interior_subset_intrinsicInterior
  simp

end Optimlib
