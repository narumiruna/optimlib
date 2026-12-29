module

public import Optimlib.Convex.Conjugate
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Function

public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Set

namespace Optimlib

theorem realEpigraph_convexIndicator {X : Type*} (S : Set X) :
    realEpigraph (convexIndicator S) = S ×ˢ Ici (0 : ℝ) := by
  ext ⟨x, t⟩
  by_cases hx : x ∈ S <;> simp [mem_realEpigraph, hx]

theorem convex_realEpigraph_convexIndicator {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : Set X} (hS : Convex ℝ S) :
    Convex ℝ (realEpigraph (convexIndicator S)) := by
  rw [realEpigraph_convexIndicator]
  exact hS.prod (convex_Ici _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → EReal} {x u : H}

theorem convex_realEpigraph_iff_on_domain (hf : IsProperFunction f) :
    Convex ℝ (realEpigraph f) ↔ ConvexOn ℝ (effectiveDomain f) (fun z => (f z).toReal) := by
  rw [convexOn_iff_convex_epigraph]
  apply iff_of_eq
  congr 1
  ext ⟨z, t⟩
  constructor
  · intro h
    exact ⟨mem_effectiveDomain_iff_exists_mem_realEpigraph.mpr ⟨t, h⟩,
      EReal.coe_le_coe_iff.mp ((EReal.coe_toReal_le (hf.ne_bot z)).trans h)⟩
  · rintro ⟨hz, ht⟩
    exact (EReal.le_coe_toReal hz).trans (EReal.coe_le_coe ht)

theorem subgradient_of_support_on_domain (hf : IsProperFunction f)
    (hx : x ∈ effectiveDomain f)
    (h : ∀ z ∈ effectiveDomain f, (f x).toReal + ⟪u, z - x⟫ ≤ (f z).toReal) :
    u ∈ convexSubdiff f x := by
  refine ⟨hx, hf.ne_bot x, fun z => ?_⟩
  by_cases hz : f z = ⊤
  · rw [hz]; exact le_top
  rw [← hf.coe_toReal hx, ← hf.coe_toReal hz, ← EReal.coe_add]
  exact EReal.coe_le_coe (h z hz)

theorem convex_effectiveDomain (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f)) :
    Convex ℝ (effectiveDomain f) :=
  ((convex_realEpigraph_iff_on_domain hf).mp hc).1

theorem mem_convexSubdiff_iff_on_domain (hf : IsProperFunction f) (hx : x ∈ effectiveDomain f) :
    u ∈ convexSubdiff f x ↔
      ∀ y ∈ effectiveDomain f, (f x).toReal + ⟪u, y - x⟫ ≤ (f y).toReal := by
  refine ⟨fun hu y hy => ?_, subgradient_of_support_on_domain hf hx⟩
  have h := hu.2.2 y
  rwa [← hf.coe_toReal hx, ← hf.coe_toReal hy, ← EReal.coe_add, EReal.coe_le_coe_iff] at h

theorem locallyLipschitzOn_toReal_intrinsicInterior [FiniteDimensional ℝ H]
    (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f)) :
    LocallyLipschitzOn (intrinsicInterior ℝ (effectiveDomain f)) (fun z => (f z).toReal) :=
  ((convex_realEpigraph_iff_on_domain hf).mp hc).locallyLipschitzOn_intrinsicInterior

theorem continuousOn_toReal_intrinsicInterior [FiniteDimensional ℝ H]
    (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f)) :
    ContinuousOn (fun z => (f z).toReal) (intrinsicInterior ℝ (effectiveDomain f)) :=
  ((convex_realEpigraph_iff_on_domain hf).mp hc).continuousOn_intrinsicInterior

variable {g : H → ℝ}

theorem isProperFunction_coe {X : Type*} [Nonempty X] (g : X → ℝ) :
    IsProperFunction (fun y => (g y : EReal)) :=
  ⟨fun _ => EReal.coe_ne_bot _, Classical.arbitrary X, EReal.coe_ne_top _⟩

@[simp] theorem effectiveDomain_coe {X : Type*} (g : X → ℝ) :
    effectiveDomain (fun y => (g y : EReal)) = univ := by
  ext
  simp [mem_effectiveDomain]

theorem convex_realEpigraph_coe_iff :
    Convex ℝ (realEpigraph (fun z => (g z : EReal))) ↔ ConvexOn ℝ univ g := by
  simp [convex_realEpigraph_iff_on_domain (isProperFunction_coe g)]

variable {f : H → ℝ}

theorem mem_convexSubdiff_coe_iff {u z : H} :
    u ∈ convexSubdiff (fun y => (f y : EReal)) z ↔ ∀ y, f z + ⟪u, y - z⟫ ≤ f y := by
  simp only [mem_convexSubdiff, EReal.coe_ne_top, EReal.coe_ne_bot, ne_eq,
    not_false_eq_true, true_and, ← EReal.coe_add, EReal.coe_le_coe_iff]

end Optimlib
