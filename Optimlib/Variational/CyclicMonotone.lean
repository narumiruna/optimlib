/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.PointwiseSup
public import Optimlib.Variational.Monotone

import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Cyclic monotonicity and the Rockafellar potential

A first graph pair and a list of further pairs encode a nonempty finite chain.
Closing the chain tests cyclic monotonicity. Leaving its endpoint free gives an
affine lower bound for the potential. The construction and the subgradient
inclusion do not need finite dimensionality or maximality.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {A B : H → Set H} {a b x u : H}

/-- Sum of `⟪uᵢ, xᵢ₊₁ - xᵢ⟫` along the chain starting at `(x,u)` and ending at `y`.
The last step uses the last graph value, not a value at `y`. -/
noncomputable def cyclicGain (x u : H) : List (H × H) → H → ℝ
  | [], y => ⟪u, y - x⟫
  | p :: l, y => ⟪u, p.1 - x⟫ + cyclicGain p.1 p.2 l y

/-- Every nonempty finite chain of graph pairs has nonpositive gain on return
to its starting point. Repetitions and multiple values at one input are allowed. -/
def IsCyclicallyMonotoneGraph (A : H → Set H) : Prop :=
  ∀ ⦃x u⦄, u ∈ A x → ∀ l : List (H × H), (∀ p ∈ l, p.2 ∈ A p.1) → cyclicGain x u l x ≤ 0

/-- A subgraph inherits the cyclic inequalities. -/
theorem IsCyclicallyMonotoneGraph.mono (hB : IsCyclicallyMonotoneGraph B)
    (h : ∀ x, A x ⊆ B x) : IsCyclicallyMonotoneGraph A := by
  intro x u hu l hl
  exact hB (h x hu) l (fun p hp => h p.1 (hl p hp))

/-- The two-pair cycle gives ordinary monotonicity. -/
theorem IsCyclicallyMonotoneGraph.isMonotoneGraph (hA : IsCyclicallyMonotoneGraph A) :
    IsMonotoneGraph A := by
  intro x y u v hu hv
  have h := hA hu [(y, v)] (List.forall_mem_singleton.mpr hv)
  simp only [cyclicGain, ← neg_sub x y, inner_neg_right, neg_add_nonpos_iff] at h
  rwa [inner_sub_left, sub_nonneg]

private theorem cyclicGain_le_of_mem_convexSubdiff {f : H → EReal} (hu : u ∈ convexSubdiff f x)
    (l : List (H × H)) (hl : ∀ p ∈ l, p.2 ∈ convexSubdiff f p.1) (y : H) :
    f x + (cyclicGain x u l y : EReal) ≤ f y := by
  induction l generalizing x u with
  | nil => exact hu.2.2 y
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.forall_mem_cons.mp hl
    rw [cyclicGain, EReal.coe_add, ← add_assoc]
    exact (add_le_add_left (hu.2.2 p.1) _).trans (ih hp hl)

/-- The supporting inequalities telescope, even without convexity of `f`. -/
theorem isCyclicallyMonotoneGraph_convexSubdiff (f : H → EReal) :
    IsCyclicallyMonotoneGraph (convexSubdiff f) := by
  intro x u hu l hl
  have h := cyclicGain_le_of_mem_convexSubdiff hu l hl x
  rwa [← EReal.coe_toReal hu.1 hu.2.1, ← EReal.coe_add, EReal.coe_le_coe_iff,
    add_le_iff_nonpos_right] at h

/-- Appending a graph pair adds one more affine increment. -/
theorem cyclicGain_append (a b : H) (l : List (H × H)) (x u y : H) :
    cyclicGain a b (l ++ [(x, u)]) y = cyclicGain a b l x + ⟪u, y - x⟫ := by
  induction l generalizing a b with
  | nil => rfl
  | cons p l ih => rw [List.cons_append, cyclicGain, ih, cyclicGain, add_assoc]

/-- Supremum of all finite chain gains starting at the chosen pair `(a,b)`.
For a nonempty graph choose `b ∈ A a`; for the empty graph use `b = 0`. -/
noncomputable def rockafellarPotential (A : H → Set H) (a b y : H) : EReal :=
  ⨆ l : {l : List (H × H) // ∀ p ∈ l, p.2 ∈ A p.1}, (cyclicGain a b l.val y : EReal)

/-- With no further graph pairs the potential dominates the initial affine function. -/
theorem inner_le_rockafellarPotential (A : H → Set H) (a b y : H) :
    (⟪b, y - a⟫ : EReal) ≤ rockafellarPotential A a b y := by
  exact le_iSup_of_le ⟨[], by simp⟩ le_rfl

/-- On the empty graph the zero initial slope gives the zero function. -/
theorem rockafellarPotential_empty (a : H) :
    rockafellarPotential (fun _ : H => ∅) a 0 = 0 := by
  funext y
  apply le_antisymm
  · refine iSup_le ?_
    rintro ⟨_ | ⟨p, l⟩, hl⟩
    · simp [cyclicGain]
    · exact (hl p List.mem_cons_self).elim
  · simpa using inner_le_rockafellarPotential (fun _ => ∅) a 0 y

/-- Closing every chain bounds the potential above at its base point. -/
theorem IsCyclicallyMonotoneGraph.rockafellarPotential_self (hA : IsCyclicallyMonotoneGraph A)
    (hb : b ∈ A a) : rockafellarPotential A a b a = 0 := by
  refine le_antisymm (iSup_le fun l => EReal.coe_nonpos.mpr (hA hb l.val l.property)) ?_
  simpa using inner_le_rockafellarPotential A a b a

/-- Extending every chain proves the affine lower bound without assuming that
any chain attains the supremum. -/
theorem rockafellarPotential_add_inner_le (a b : H) (hu : u ∈ A x) (y : H) :
    rockafellarPotential A a b x + (⟪u, y - x⟫ : EReal) ≤ rockafellarPotential A a b y := by
  rw [← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  refine iSup_le fun l => ?_
  rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← EReal.coe_add, ← cyclicGain_append]
  exact le_iSup_of_le ⟨l.val ++ [(x, u)], List.forall_mem_append.mpr
    ⟨l.property, List.forall_mem_singleton.mpr hu⟩⟩ le_rfl

/-- The step back to the base gives a finite upper bound at every graph input. -/
theorem IsCyclicallyMonotoneGraph.rockafellarPotential_le_inner
    (hA : IsCyclicallyMonotoneGraph A) (hb : b ∈ A a) (hu : u ∈ A x) :
    rockafellarPotential A a b x ≤ (⟪u, x - a⟫ : EReal) := by
  have h := rockafellarPotential_add_inner_le a b hu a
  rwa [hA.rockafellarPotential_self hb,
    ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    zero_sub, ← EReal.coe_neg, ← inner_neg_right, neg_sub] at h

/-- The initial affine bound excludes `⊥` everywhere, and the base value is finite. -/
theorem IsCyclicallyMonotoneGraph.isProperFunction_rockafellarPotential
    (hA : IsCyclicallyMonotoneGraph A) (hb : b ∈ A a) :
    IsProperFunction (rockafellarPotential A a b) := by
  refine ⟨fun y => ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (inner_le_rockafellarPotential A a b y),
    a, ?_⟩
  rw [mem_effectiveDomain, hA.rockafellarPotential_self hb]
  exact EReal.zero_ne_top

/-- Every graph value supports the potential at its input. -/
theorem IsCyclicallyMonotoneGraph.subset_convexSubdiff_rockafellarPotential
    (hA : IsCyclicallyMonotoneGraph A) (hb : b ∈ A a) (x : H) :
    A x ⊆ convexSubdiff (rockafellarPotential A a b) x := by
  intro u hu
  exact ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) (hA.rockafellarPotential_le_inner hb hu),
    (hA.isProperFunction_rockafellarPotential hb).ne_bot x, rockafellarPotential_add_inner_le a b hu⟩

private theorem realEpigraph_cyclicGain (a b : H) (l : List (H × H)) :
    ∃ v : H, ∃ r : ℝ, realEpigraph (fun y => (cyclicGain a b l y : EReal)) =
      {p : H × ℝ | ⟪v, p.1⟫ - p.2 ≤ r} := by
  suffices ∃ v : H, ∃ r : ℝ, ∀ y, cyclicGain a b l y = ⟪v, y⟫ - r by
    obtain ⟨v, r, h⟩ := this
    refine ⟨v, r, ?_⟩
    ext p
    rw [mem_realEpigraph, h, EReal.coe_le_coe_iff, Set.mem_ofPred_eq, sub_le_comm]
  induction l generalizing a b with
  | nil => exact ⟨b, ⟪b, a⟫, fun y => inner_sub_right _ _ _⟩
  | cons p l ih =>
    obtain ⟨v, r, h⟩ := ih p.1 p.2
    refine ⟨v, r - ⟪b, p.1 - a⟫, fun y => ?_⟩
    rw [cyclicGain, h]
    abel

/-- The potential has a convex epigraph as an intersection of half-spaces. -/
theorem convex_realEpigraph_rockafellarPotential (A : H → Set H) (a b : H) :
    Convex ℝ (realEpigraph (rockafellarPotential A a b)) := by
  unfold rockafellarPotential
  rw [realEpigraph_iSup]
  refine convex_iInter fun l => ?_
  obtain ⟨v, r, h⟩ := realEpigraph_cyclicGain a b l.val
  rw [h]
  exact convex_halfSpace_le
    (((innerₗ H v).comp (LinearMap.fst ℝ H ℝ) - LinearMap.snd ℝ H ℝ).isLinear) r

/-- All half-spaces in the epigraph representation are closed. -/
theorem isClosed_realEpigraph_rockafellarPotential (A : H → Set H) (a b : H) :
    IsClosed (realEpigraph (rockafellarPotential A a b)) := by
  unfold rockafellarPotential
  rw [realEpigraph_iSup]
  refine isClosed_iInter fun l => ?_
  obtain ⟨v, r, h⟩ := realEpigraph_cyclicGain a b l.val
  rw [h]
  exact isClosed_le ((continuous_const.inner continuous_fst).sub continuous_snd) continuous_const

/-- Rockafellar's subgraph characterization: cyclic monotonicity is equivalent to
inclusion in the subdifferential of a proper closed convex function. -/
theorem isCyclicallyMonotoneGraph_iff_exists_subset_convexSubdiff :
    IsCyclicallyMonotoneGraph A ↔ ∃ f : H → EReal, IsProperFunction f ∧
      Convex ℝ (realEpigraph f) ∧ IsClosed (realEpigraph f) ∧ ∀ x, A x ⊆ convexSubdiff f x := by
  constructor
  · intro hA
    by_cases h : ∃ x, (A x).Nonempty
    · obtain ⟨a, b, hb⟩ := h
      exact ⟨rockafellarPotential A a b, hA.isProperFunction_rockafellarPotential hb,
        convex_realEpigraph_rockafellarPotential A a b,
        isClosed_realEpigraph_rockafellarPotential A a b,
        hA.subset_convexSubdiff_rockafellarPotential hb⟩
    · have he : A = fun _ => ∅ :=
        funext fun x => Set.not_nonempty_iff_eq_empty.mp fun hx => h ⟨x, hx⟩
      subst A
      refine ⟨rockafellarPotential (fun _ => ∅) 0 0, ?_,
        convex_realEpigraph_rockafellarPotential _ _ _,
        isClosed_realEpigraph_rockafellarPotential _ _ _, fun _ => Set.empty_subset _⟩
      rw [rockafellarPotential_empty]
      exact ⟨fun _ => EReal.zero_ne_bot, 0, EReal.zero_ne_top⟩
  · rintro ⟨f, _, _, _, h⟩
    exact (isCyclicallyMonotoneGraph_convexSubdiff f).mono h

end Optimlib
