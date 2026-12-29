/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Averaged
public import Optimlib.Analysis.OnePointExtension
public import Optimlib.Variational.Monotone

/-!
# Maximal monotone graphs and the Minty correspondence

The graph order is pointwise inclusion. A monotone graph is maximal as soon as one
positive-step resolvent has full domain. The converse uses a one-point extension of
`x + t • u ↦ x - t • u`, not a monotone extension theorem.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {A : H → Set H} {t : ℝ} {x y u v z r : H}

/-- A monotone graph with no proper monotone extension. -/
def IsMaximalMonotoneGraph (A : H → Set H) : Prop :=
  IsMonotoneGraph A ∧ ∀ ⦃B : H → Set H⦄, IsMonotoneGraph B → A ≤ B → B ≤ A

/-- A point monotonically related to a maximal monotone graph belongs to it. -/
theorem IsMaximalMonotoneGraph.mem_of_inner_nonneg (hA : IsMaximalMonotoneGraph A)
    (h : ∀ ⦃y v⦄, v ∈ A y → 0 ≤ ⟪u - v, x - y⟫) : u ∈ A x := by
  let B := fun y => {v | v ∈ A y ∨ y = x ∧ v = u}
  have hB : IsMonotoneGraph B := by
    rintro a b p q (hp | ⟨rfl, rfl⟩) (hq | ⟨rfl, rfl⟩)
    · exact hA.1 hp hq
    · rw [← neg_sub, ← neg_sub _ a, inner_neg_neg]
      exact h hp
    · exact h hq
    · simp
  exact hA.2 hB (fun _ _ hv => Or.inl hv) x (Or.inr ⟨rfl, rfl⟩)

/-- The single-point test characterizes maximality only together with monotonicity. -/
theorem isMaximalMonotoneGraph_iff (A : H → Set H) :
    IsMaximalMonotoneGraph A ↔ IsMonotoneGraph A ∧
      ∀ ⦃x u⦄, (∀ ⦃y v⦄, v ∈ A y → 0 ≤ ⟪u - v, x - y⟫) → u ∈ A x := by
  refine ⟨fun hA => ⟨hA.1, fun {_ _} => hA.mem_of_inner_nonneg⟩, ?_⟩
  rintro ⟨hA, h⟩
  refine ⟨hA, ?_⟩
  intro B hB hAB x u hu
  exact h fun {_ _} hv => hB hu (hAB _ hv)

/-- Surjectivity of `I + t A` at one positive scale rules out any proper monotone
extension: both graphs must have the same unique resolvent values. -/
theorem IsMonotoneGraph.isMaximalMonotoneGraph_of_resolvent_nonempty
    (hA : IsMonotoneGraph A) (ht : 0 < t) (h : ∀ z, (resolvent A t z).Nonempty) :
    IsMaximalMonotoneGraph A := by
  refine ⟨hA, ?_⟩
  intro B hB hAB x u hu
  obtain ⟨y, v, hv, he⟩ := h (x + t • u)
  have hxy : x = y := (hB.resolvent_subsingleton ht (x + t • u))
    ⟨u, hu, rfl⟩ ⟨v, hAB _ hv, he⟩
  subst y
  rwa [(smul_right_inj ht.ne').mp (add_left_cancel he)]

/-- In finite dimensions the proximal point supplies the required resolvent value. -/
theorem isMaximalMonotoneGraph_convexSubdiff [FiniteDimensional ℝ H] {f : H → EReal}
    (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) :
    IsMaximalMonotoneGraph (convexSubdiff f) := by
  apply (isMonotoneGraph_convexSubdiff f).isMaximalMonotoneGraph_of_resolvent_nonempty zero_lt_one
  intro z
  rw [resolvent_convexSubdiff hf hc hl zero_lt_one]
  exact Set.singleton_nonempty _

/-- In Minty coordinates the monotonicity inequality is a distance comparison. -/
theorem minty_norm_sub_le_iff (ht : 0 < t) (x y u v : H) :
    ‖(x - t • u) - (y - t • v)‖ ≤ ‖(x + t • u) - (y + t • v)‖ ↔
      0 ≤ ⟪u - v, x - y⟫ := by
  rw [sub_sub_sub_comm, add_sub_add_comm, ← smul_sub,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_add_sq_real,
    real_inner_smul_right, real_inner_comm (u - v), ← mul_nonneg_iff_of_pos_left ht]
  constructor <;> intro h <;> linarith only [h]

/-- The reflected graph is nonexpansive on the range of `I + t A`. -/
theorem IsMonotoneGraph.minty_norm_sub_le (hA : IsMonotoneGraph A) (ht : 0 < t)
    (hu : u ∈ A x) (hv : v ∈ A y) :
    ‖(x - t • u) - (y - t • v)‖ ≤ ‖(x + t • u) - (y + t • v)‖ :=
  (minty_norm_sub_le_iff ht x y u v).mpr (hA hu hv)

/-- Equal inputs give the same reflected output, even for a multivalued graph. -/
theorem IsMonotoneGraph.minty_eq_of_add_eq (hA : IsMonotoneGraph A) (ht : 0 < t)
    (hu : u ∈ A x) (hv : v ∈ A y) (he : x + t • u = y + t • v) :
    x - t • u = y - t • v := by
  have h := hA.minty_norm_sub_le ht hu hv
  rwa [he, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h

/-- Reflecting back a nonexpansive extension at `z` gives a graph point and hence a
resolvent value at `z`. This step needs no completeness. -/
theorem IsMaximalMonotoneGraph.mem_of_minty_bound (hA : IsMaximalMonotoneGraph A)
    (ht : 0 < t) (hr : ∀ ⦃y v⦄, v ∈ A y → ‖r - (y - t • v)‖ ≤ ‖z - (y + t • v)‖) :
    (2 * t)⁻¹ • (z - r) ∈ A ((2 : ℝ)⁻¹ • (z + r)) ∧
      (2 : ℝ)⁻¹ • (z + r) ∈ resolvent A t z := by
  let x := (2 : ℝ)⁻¹ • (z + r)
  let u := (2 * t)⁻¹ • (z - r)
  have htu : t • u = (2 : ℝ)⁻¹ • (z - r) := by
    unfold u
    rw [mul_inv_rev, ← smul_smul, smul_inv_smul₀ ht.ne']
  have hz : x + t • u = z := by
    unfold x
    rw [htu, ← smul_add, add_add_sub_cancel, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
  have he : x - t • u = r := by
    unfold x
    rw [htu, ← smul_sub, add_sub_sub_cancel, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
  have hu : u ∈ A x := by
    apply hA.mem_of_inner_nonneg
    intro y v hv
    rw [← minty_norm_sub_le_iff ht, hz, he]
    exact hr hv
  exact ⟨hu, u, hu, hz.symm⟩

variable {J : H → H}

/-- The inverse Minty transform at scale `t`. A graph pair has input `x + t • u`. -/
def mintyGraph (J : H → H) (t : ℝ) (x : H) : Set H := {u | J (x + t • u) = x}

/-- The graph pairs are precisely `(J z, (z - J z) / t)` in vector notation. -/
theorem mem_mintyGraph_iff (ht : 0 < t) :
    u ∈ mintyGraph J t x ↔ ∃ z, J z = x ∧ t⁻¹ • (z - J z) = u := by
  constructor
  · intro h
    refine ⟨x + t • u, h, ?_⟩
    rw [show J (x + t • u) = x from h, add_sub_cancel_left, inv_smul_smul₀ ht.ne']
  · rintro ⟨z, rfl, rfl⟩
    simp only [mintyGraph, Set.mem_ofPred_eq, smul_inv_smul₀ ht.ne', add_sub_cancel]

/-- The inverse transform recovers the given mapping at every input. -/
theorem resolvent_mintyGraph (J : H → H) (ht : 0 < t) (z : H) :
    resolvent (mintyGraph J t) t z = {J z} := by
  ext x
  rw [mem_resolvent_iff ht, mintyGraph, Set.mem_ofPred_eq, smul_inv_smul₀ ht.ne',
    add_sub_cancel, Set.mem_singleton_iff, eq_comm]

/-- A single-valued full-domain resolvent determines the original graph. -/
theorem mintyGraph_eq_of_resolvent (ht : 0 < t) (hJ : ∀ z, resolvent A t z = {J z}) :
    mintyGraph J t = A := by
  ext x u
  rw [mintyGraph, Set.mem_ofPred_eq, eq_comm, ← Set.mem_singleton_iff, ← hJ,
    mem_resolvent_iff ht, add_sub_cancel_left, inv_smul_smul₀ ht.ne']

/-- In the inverse transform, firm nonexpansiveness is exactly graph monotonicity. -/
theorem isMonotoneGraph_mintyGraph_iff (ht : 0 < t) :
    IsMonotoneGraph (mintyGraph J t) ↔ IsFirmlyNonexpansive J := by
  have h (z w : H) : 0 ≤ ⟪t⁻¹ • (z - J z) - t⁻¹ • (w - J w), J z - J w⟫ ↔
      ‖J z - J w‖ ^ 2 ≤ ⟪J z - J w, z - w⟫ := by
    rw [← smul_sub, sub_sub_sub_comm, real_inner_smul_left,
      mul_nonneg_iff_of_pos_left (inv_pos.mpr ht), inner_sub_left, sub_nonneg,
      real_inner_self_eq_norm_sq, real_inner_comm]
  constructor
  · intro hm z w
    exact (h z w).mp (hm ((mem_mintyGraph_iff ht).mpr ⟨z, rfl, rfl⟩)
      ((mem_mintyGraph_iff ht).mpr ⟨w, rfl, rfl⟩))
  · intro hJ x y u v hu hv
    obtain ⟨z, rfl, rfl⟩ := (mem_mintyGraph_iff ht).mp hu
    obtain ⟨w, rfl, rfl⟩ := (mem_mintyGraph_iff ht).mp hv
    exact (h z w).mpr (hJ z w)

/-- A monotone graph with a full-domain resolvent gives a firmly nonexpansive map. -/
theorem IsMonotoneGraph.isFirmlyNonexpansive_resolvent (hA : IsMonotoneGraph A)
    (ht : 0 < t) (hJ : ∀ z, resolvent A t z = {J z}) : IsFirmlyNonexpansive J := by
  rwa [← isMonotoneGraph_mintyGraph_iff ht, mintyGraph_eq_of_resolvent ht hJ]

/-- Inverting a firmly nonexpansive map gives a maximal monotone graph, even in an
incomplete inner product space. -/
theorem IsFirmlyNonexpansive.isMaximalMonotoneGraph_mintyGraph (hJ : IsFirmlyNonexpansive J)
    (ht : 0 < t) : IsMaximalMonotoneGraph (mintyGraph J t) := by
  apply ((isMonotoneGraph_mintyGraph_iff ht).mpr hJ).isMaximalMonotoneGraph_of_resolvent_nonempty ht
  intro z
  rw [resolvent_mintyGraph J ht]
  exact Set.singleton_nonempty _

variable [CompleteSpace H]

/-- Minty's range theorem. Extend the reflected graph at the requested input, then
use maximality to put the inverse image back on the graph. -/
theorem IsMaximalMonotoneGraph.resolvent_nonempty (hA : IsMaximalMonotoneGraph A)
    (ht : 0 < t) (z : H) : (resolvent A t z).Nonempty := by
  let G := {p : H × H // p.2 ∈ A p.1}
  let a : G → H := fun p => p.val.1 + t • p.val.2
  let b : G → H := fun p => p.val.1 - t • p.val.2
  have hab (p q : G) : ‖b p - b q‖ ≤ ‖a p - a q‖ :=
    hA.1.minty_norm_sub_le ht p.property q.property
  obtain ⟨r, hr⟩ := exists_lipschitz_extension_point a b hab z
  have h (y v : H) (hv : v ∈ A y) : ‖r - (y - t • v)‖ ≤ ‖z - (y + t • v)‖ :=
    hr ⟨(y, v), hv⟩
  exact ⟨_, (hA.mem_of_minty_bound ht h).2⟩

/-- A monotone graph in a real Hilbert space is maximal exactly when its resolvent
at the chosen positive scale has full domain. -/
theorem isMaximalMonotoneGraph_iff_resolvent_nonempty (ht : 0 < t) :
    IsMaximalMonotoneGraph A ↔ IsMonotoneGraph A ∧ ∀ z, (resolvent A t z).Nonempty :=
  ⟨fun h => ⟨h.1, h.resolvent_nonempty ht⟩,
    fun h => h.1.isMaximalMonotoneGraph_of_resolvent_nonempty ht h.2⟩

/-- The everywhere-defined resolvent of a maximal monotone graph at positive scale. -/
noncomputable def IsMaximalMonotoneGraph.resolventMap (hA : IsMaximalMonotoneGraph A)
    (ht : 0 < t) (z : H) : H := (hA.resolvent_nonempty ht z).some

/-- The resolvent relation consists of exactly the chosen point. -/
theorem IsMaximalMonotoneGraph.resolvent_eq_singleton (hA : IsMaximalMonotoneGraph A)
    (ht : 0 < t) (z : H) : resolvent A t z = {hA.resolventMap ht z} :=
  (hA.1.resolvent_subsingleton ht z).eq_singleton_of_mem (hA.resolvent_nonempty ht z).some_mem

/-- Firm nonexpansiveness of the canonical resolvent. -/
theorem IsMaximalMonotoneGraph.isFirmlyNonexpansive_resolventMap (hA : IsMaximalMonotoneGraph A)
    (ht : 0 < t) : IsFirmlyNonexpansive (hA.resolventMap ht) :=
  hA.1.isFirmlyNonexpansive_resolvent ht (hA.resolvent_eq_singleton ht)

/-- Existence and uniqueness of resolvent values, with the firm estimate. -/
theorem IsMaximalMonotoneGraph.exists_resolvent (hA : IsMaximalMonotoneGraph A) (ht : 0 < t) :
    ∃ J : H → H, (∀ z, resolvent A t z = {J z}) ∧ IsFirmlyNonexpansive J :=
  ⟨hA.resolventMap ht, hA.resolvent_eq_singleton ht, hA.isFirmlyNonexpansive_resolventMap ht⟩

/-- Minty's correspondence: without assuming monotonicity separately one must also
require firm nonexpansiveness of the full-domain resolvent. -/
theorem isMaximalMonotoneGraph_iff_exists_resolvent (ht : 0 < t) :
    IsMaximalMonotoneGraph A ↔
      ∃ J : H → H, (∀ z, resolvent A t z = {J z}) ∧ IsFirmlyNonexpansive J := by
  refine ⟨fun h => h.exists_resolvent ht, ?_⟩
  rintro ⟨J, hJ, hf⟩
  rw [← mintyGraph_eq_of_resolvent ht hJ]
  exact hf.isMaximalMonotoneGraph_mintyGraph ht

/-- The resolvent and inverse Minty transform are mutually inverse at each fixed positive scale. -/
noncomputable def mintyEquiv (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ht : 0 < t) :
    {A : H → Set H // IsMaximalMonotoneGraph A} ≃ {J : H → H // IsFirmlyNonexpansive J} where
  toFun A := ⟨A.property.resolventMap ht, A.property.isFirmlyNonexpansive_resolventMap ht⟩
  invFun J := ⟨mintyGraph J.val t, J.property.isMaximalMonotoneGraph_mintyGraph ht⟩
  left_inv A := Subtype.ext (mintyGraph_eq_of_resolvent ht (A.property.resolvent_eq_singleton ht))
  right_inv J := by
    apply Subtype.ext
    funext z
    exact Set.singleton_eq_singleton_iff.mp
      (((J.property.isMaximalMonotoneGraph_mintyGraph ht).resolvent_eq_singleton ht z).symm.trans
        (resolvent_mintyGraph J.val ht z))

end Optimlib
