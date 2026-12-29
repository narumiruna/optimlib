/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.Proximal
public import Optimlib.Convex.SubdiffSum

/-!
# Monotone graphs and Douglas–Rachford splitting

The resolvent is set-valued: monotonicity gives uniqueness, not existence. For two
single-valued, everywhere defined resolvents `J` and `K`, the primal solution is the
shadow `J z` of a fixed point `z`, not necessarily `z` itself. For subdifferentials,
the proximal maps supply both resolvents. A sum rule is needed only to lift an arbitrary
minimizer to a fixed point.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace Pointwise

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {A B : H → Set H} {t : ℝ} {x z : H}

/-- Monotonicity compares any two pairs in the graph, including all choices of values. -/
def IsMonotoneGraph (A : H → Set H) : Prop :=
  ∀ ⦃x y u v⦄, u ∈ A x → v ∈ A y → 0 ≤ ⟪u - v, x - y⟫

/-- The inverse relation of `x ↦ x + t • A x`. The defining relation does not divide by `t`. -/
def resolvent (A : H → Set H) (t : ℝ) (z : H) : Set H :=
  {x | ∃ u ∈ A x, z = x + t • u}

theorem mem_resolvent_iff (ht : 0 < t) : x ∈ resolvent A t z ↔ t⁻¹ • (z - x) ∈ A x := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [add_sub_cancel_left, inv_smul_smul₀ ht.ne']
  · exact fun h => ⟨_, h, by rw [smul_inv_smul₀ ht.ne', add_sub_cancel]⟩

/-- A monotone graph has at most one resolvent value at each input. -/
theorem IsMonotoneGraph.resolvent_subsingleton (hA : IsMonotoneGraph A) (ht : 0 < t) (z : H) :
    (resolvent A t z).Subsingleton := by
  intro x hx y hy
  have h := hA ((mem_resolvent_iff ht).mp hx) ((mem_resolvent_iff ht).mp hy)
  rwa [← smul_sub, show z - x - (z - y) = -(x - y) by abel, real_inner_smul_left,
    mul_nonneg_iff_of_pos_left (inv_pos.mpr ht), inner_neg_left, neg_nonneg,
    real_inner_self_nonpos, sub_eq_zero] at h

/-- The two subgradient inequalities suffice, even without assuming convexity of `f`. -/
theorem isMonotoneGraph_convexSubdiff (f : H → EReal) : IsMonotoneGraph (convexSubdiff f) := by
  intro x y u v hu hv
  have h := hu.2.2 y
  have h' := hv.2.2 x
  rw [← EReal.coe_toReal hu.1 hu.2.1, ← EReal.coe_toReal hv.1 hv.2.1,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h h'
  rw [← neg_sub x y, inner_neg_right] at h
  rw [inner_sub_left]
  linarith only [h, h']

/-- Reflection through the value of a single-valued resolvent `J`. -/
def reflectedResolvent (J : H → H) (z : H) : H := J z + J z - z

/-- One Douglas–Rachford step, taking `J` first and `K` second. -/
def douglasRachford (J K : H → H) (z : H) : H := z + (K (reflectedResolvent J z) - J z)

variable {J K : H → H}

/-- At a fixed point the two resolvents return the same shadow, and their scaled
residuals there are opposite. -/
theorem douglasRachford_fixedPoint_iff (ht : 0 < t)
    (hJ : ∀ z, resolvent A t z = {J z}) (hK : ∀ z, resolvent B t z = {K z}) (z x : H) :
    douglasRachford J K z = z ∧ J z = x ↔
      t⁻¹ • (z - x) ∈ A x ∧ -(t⁻¹ • (z - x)) ∈ B x := by
  rw [douglasRachford, add_eq_left, sub_eq_zero, and_comm, ← mem_resolvent_iff ht, hJ,
    Set.mem_singleton_iff, eq_comm (a := x)]
  refine and_congr_right fun hz => ?_
  rw [reflectedResolvent, hz, eq_comm, ← Set.mem_singleton_iff, ← hK, mem_resolvent_iff ht,
    show x + x - z - x = -(z - x) by abel, smul_neg]

/-- The shadows of fixed points are exactly the zeros of the sum. A certificate
`u ∈ A x`, `-u ∈ B x` lifts the primal solution `x` to `z = x + t • u`. -/
theorem zero_mem_add_iff_exists_douglasRachford_fixedPoint (ht : 0 < t)
    (hJ : ∀ z, resolvent A t z = {J z}) (hK : ∀ z, resolvent B t z = {K z}) (x : H) :
    0 ∈ A x + B x ↔ ∃ z, douglasRachford J K z = z ∧ J z = x := by
  simp_rw [douglasRachford_fixedPoint_iff ht hJ hK]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    refine ⟨x + t • u, ?_⟩
    rw [add_sub_cancel_left, inv_smul_smul₀ ht.ne', add_eq_zero_iff_neg_eq.mp huv]
    exact ⟨hu, hv⟩
  · rintro ⟨z, hu, hv⟩
    exact ⟨_, hu, _, hv, add_neg_cancel _⟩

variable [FiniteDimensional ℝ H] {f g : H → EReal}

/-- Proximal optimality gives existence and subdifferential monotonicity gives uniqueness. -/
theorem resolvent_convexSubdiff (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) (z : H) :
    resolvent (convexSubdiff f) t z = {prox f t z} :=
  ((isMonotoneGraph_convexSubdiff f).resolvent_subsingleton ht z).eq_singleton_of_mem
    ((mem_resolvent_iff ht).mpr (prox_mem_convexSubdiff hf hc hl ht z))

/-- No sum rule is needed to conclude that a fixed point's shadow minimizes `f + g`. -/
theorem isMinOn_add_of_douglasRachford_fixedPoint (hf : IsProperFunction f)
    (hg : IsProperFunction g) (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hlf : LowerSemicontinuous f) (hlg : LowerSemicontinuous g) (ht : 0 < t)
    (hz : douglasRachford (prox f t) (prox g t) z = z) :
    IsMinOn (f + g) Set.univ (prox f t z) := by
  have h := (zero_mem_add_iff_exists_douglasRachford_fixedPoint ht
    (resolvent_convexSubdiff hf hcf hlf ht) (resolvent_convexSubdiff hg hcg hlg ht) _).mpr
      ⟨z, hz, rfl⟩
  have hzero := add_convexSubdiff_subset f g _ h
  simpa only [inner_zero_left, EReal.coe_zero, add_zero, isMinOn_univ_iff] using hzero.2.2

/-- Continuity of `g` at one common finite point supplies the sum rule for the converse.
The shadow ranges over all minimizers, including those away from that point. -/
theorem isMinOn_add_iff_exists_douglasRachford_fixedPoint (hf : IsProperFunction f)
    (hg : IsProperFunction g) (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hlf : LowerSemicontinuous f) (hlg : LowerSemicontinuous g) (ht : 0 < t)
    (hcq : ∃ a ∈ effectiveDomain f, a ∈ effectiveDomain g ∧ ContinuousAt g a) (x : H) :
    IsMinOn (f + g) Set.univ x ↔
      ∃ z, douglasRachford (prox f t) (prox g t) z = z ∧ prox f t z = x := by
  constructor
  · intro hx
    have hfg : IsProperFunction (f + g) := by
      obtain ⟨a, ha, ha', _⟩ := hcq
      exact ⟨fun y => EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot y, hg.ne_bot y⟩,
        a, EReal.add_ne_top ha ha'⟩
    have h := (zero_mem_convexSubdiff_iff hfg x).mpr hx
    have hfx : x ∈ effectiveDomain f := fun he =>
      h.1 (EReal.add_eq_top_iff.mpr (.inl ⟨he, hg.ne_bot x⟩))
    have hgx : x ∈ effectiveDomain g := fun he =>
      h.1 (EReal.add_eq_top_iff.mpr (.inr ⟨hf.ne_bot x, he⟩))
    rw [convexSubdiff_add hf hg hcf hcg hfx hgx hcq] at h
    exact (zero_mem_add_iff_exists_douglasRachford_fixedPoint ht
      (resolvent_convexSubdiff hf hcf hlf ht) (resolvent_convexSubdiff hg hcg hlg ht) x).mp h
  · rintro ⟨z, hz, rfl⟩
    exact isMinOn_add_of_douglasRachford_fixedPoint hf hg hcf hcg hlf hlg ht hz

end Optimlib
