/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Variational.NormalCone

/-!
# Painlevé–Kuratowski limits

Outer limits use subsequences. Inner limits use all sufficiently late indices, so empty
sets in a finite prefix do not obstruct recovery. Shrinking balls give the equivalent
neighborhood tests. Applied to feasible directions, outer limits recover the positive
tangent cone and hence the regular normal test.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Optimlib

section Limits

variable {E : Type*} [MetricSpace E] {S R : ℕ → Set E} {T U : Set E} {x : E}

/-- Limits of points selected along a strictly increasing subsequence of sets. -/
def outerLimit (S : ℕ → Set E) : Set E :=
  {x | ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℕ → E, (∀ n, u n ∈ S (φ n)) ∧ Tendsto u atTop (𝓝 x)}

/-- Limits of sequences eventually selected from the sets at the same indices. -/
def innerLimit (S : ℕ → Set E) : Set E :=
  {x | ∃ u : ℕ → E, (∀ᶠ n in atTop, u n ∈ S n) ∧ Tendsto u atTop (𝓝 x)}

/-- Painlevé–Kuratowski convergence: all subsequential limits lie in `T`, and every
point of `T` has a recovery sequence. -/
def PKConverges (S : ℕ → Set E) (T : Set E) : Prop := outerLimit S ⊆ T ∧ T ⊆ innerLimit S

/-- The subsequence witnesses for outer membership. -/
theorem mem_outerLimit_iff : x ∈ outerLimit S ↔
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℕ → E, (∀ n, u n ∈ S (φ n)) ∧ Tendsto u atTop (𝓝 x) :=
  Iff.rfl

/-- The full recovery sequence for inner membership. -/
theorem mem_innerLimit_iff : x ∈ innerLimit S ↔
    ∃ u : ℕ → E, (∀ᶠ n in atTop, u n ∈ S n) ∧ Tendsto u atTop (𝓝 x) := Iff.rfl

/-- Eventual membership on the subsequence suffices for outer membership. -/
theorem mem_outerLimit_of_tendsto {φ : ℕ → ℕ} {u : ℕ → E} (hφ : StrictMono φ)
    (hu : ∀ᶠ n in atTop, u n ∈ S (φ n)) (hx : Tendsto u atTop (𝓝 x)) : x ∈ outerLimit S := by
  obtain ⟨ψ, hψ, hm⟩ := extraction_of_eventually_atTop hu
  exact ⟨φ ∘ ψ, hφ.comp hψ, u ∘ ψ, hm, hx.comp hψ.tendsto_atTop⟩

/-- Every recovery sequence gives a subsequential limit. -/
theorem innerLimit_subset_outerLimit (S : ℕ → Set E) : innerLimit S ⊆ outerLimit S := by
  rintro x ⟨u, hu, hx⟩
  exact mem_outerLimit_of_tendsto strictMono_id hu hx

/-- Every neighborhood of an outer limit point meets infinitely many sets, and conversely. -/
theorem mem_outerLimit_iff_frequently : x ∈ outerLimit S ↔
    ∀ V ∈ 𝓝 x, ∃ᶠ n in atTop, (V ∩ S n).Nonempty := by
  constructor
  · rintro ⟨φ, hφ, u, hu, hx⟩ V hV
    apply hφ.tendsto_atTop.frequently
    exact (hx.eventually_mem hV).frequently.mono fun n hn => ⟨u n, hn, hu n⟩
  · intro h
    obtain ⟨r, _, hr⟩ := (Metric.nhds_basis_ball (x := x)).exists_antitone_subbasis
    obtain ⟨φ, hφ, hm⟩ := extraction_forall_of_frequently fun k => h _ (hr.mem k)
    exact ⟨φ, hφ, fun k => (hm k).some, fun k => (hm k).some_mem.2,
      hr.tendsto fun k => (hm k).some_mem.1⟩

/-- Every neighborhood of an inner limit point meets all sufficiently late sets, and
conversely. The recovery sequence uses `x` itself when an early set misses all the balls. -/
theorem mem_innerLimit_iff_eventually : x ∈ innerLimit S ↔
    ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, (V ∩ S n).Nonempty := by
  classical
  constructor
  · rintro ⟨u, hu, hx⟩ V hV
    filter_upwards [hu, hx.eventually_mem hV] with n hn hnV
    exact ⟨u n, hnV, hn⟩
  · intro h
    obtain ⟨r, _, hr⟩ := (Metric.nhds_basis_ball (x := x)).exists_antitone_subbasis
    let hit (n k : ℕ) := (Metric.ball x (r k) ∩ S n).Nonempty
    -- At time `n` choose from the smallest ball hit among the first `n + 1` balls.
    let j (n : ℕ) := Nat.findGreatest (hit n) n
    let u (n : ℕ) := if hn : hit n (j n) then hn.some else x
    have hu (k : ℕ) : ∀ᶠ n in atTop, u n ∈ Metric.ball x (r k) ∩ S n := by
      filter_upwards [eventually_ge_atTop k, h _ (hr.mem k)] with n hkn hk
      have hj : hit n (j n) := Nat.findGreatest_spec (P := hit n) hkn hk
      have hkj : k ≤ j n := Nat.le_findGreatest (P := hit n) hkn hk
      rw [show u n = hj.some from dite_eq_left hj]
      exact ⟨hr.antitone hkj hj.some_mem.1, hj.some_mem.2⟩
    exact ⟨u, (hu 0).mono fun _ hn => hn.2,
      hr.tendsto_right_iff.mpr fun k _ => (hu k).mono fun _ hn => hn.1⟩

/-- Outer limits are closed even when the individual sets are not. -/
theorem isClosed_outerLimit (S : ℕ → Set E) : IsClosed (outerLimit S) := by
  refine isClosed_of_closure_subset fun x hx => mem_outerLimit_iff_frequently.mpr fun V hV => ?_
  obtain ⟨_, hy, hm⟩ := mem_closure_iff_nhds.mp hx _ (interior_mem_nhds.mpr hV)
  exact mem_outerLimit_iff_frequently.mp hm V (mem_interior_iff_mem_nhds.mp hy)

/-- Inner limits are closed even when the individual sets are not. -/
theorem isClosed_innerLimit (S : ℕ → Set E) : IsClosed (innerLimit S) := by
  refine isClosed_of_closure_subset fun x hx => mem_innerLimit_iff_eventually.mpr fun V hV => ?_
  obtain ⟨_, hy, hm⟩ := mem_closure_iff_nhds.mp hx _ (interior_mem_nhds.mpr hV)
  exact mem_innerLimit_iff_eventually.mp hm V (mem_interior_iff_mem_nhds.mp hy)

/-- A finite change to the sequence does not affect the outer limit. -/
theorem outerLimit_congr (h : S =ᶠ[atTop] R) : outerLimit S = outerLimit R := by
  ext x
  rw [mem_outerLimit_iff_frequently, mem_outerLimit_iff_frequently]
  refine forall_congr' fun V => forall_congr' fun _ => frequently_congr ?_
  filter_upwards [h] with n hn
  rw [hn]

/-- A finite change to the sequence does not affect the inner limit. -/
theorem innerLimit_congr (h : S =ᶠ[atTop] R) : innerLimit S = innerLimit R := by
  ext x
  rw [mem_innerLimit_iff_eventually, mem_innerLimit_iff_eventually]
  refine forall_congr' fun V => forall_congr' fun _ => eventually_congr ?_
  filter_upwards [h] with n hn
  rw [hn]

/-- For a convergent sequence the outer limit equals the specified set. -/
theorem PKConverges.outerLimit_eq (h : PKConverges S T) : outerLimit S = T :=
  Subset.antisymm h.1 (h.2.trans (innerLimit_subset_outerLimit S))

/-- For a convergent sequence the inner limit equals the specified set. -/
theorem PKConverges.innerLimit_eq (h : PKConverges S T) : innerLimit S = T :=
  Subset.antisymm ((innerLimit_subset_outerLimit S).trans h.1) h.2

/-- Any Painlevé–Kuratowski limit is closed. -/
theorem PKConverges.isClosed (h : PKConverges S T) : IsClosed T :=
  h.outerLimit_eq ▸ isClosed_outerLimit S

/-- A Painlevé–Kuratowski limit is unique. -/
theorem PKConverges.unique (h : PKConverges S T) (h' : PKConverges S U) : T = U :=
  h.outerLimit_eq.symm.trans h'.outerLimit_eq

end Limits

/-- At a feasible base point the positive tangent cone is the union of outer limits of
feasible directions over all sequences of positive steps tending to zero. -/
theorem posTangentConeAt_eq_iUnion_outerLimit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {x : E} (hx : x ∈ S) :
    posTangentConeAt S x = ⋃ (t : ℕ → ℝ) (_ : ∀ n, 0 < t n) (_ : Tendsto t atTop (𝓝 0)),
      outerLimit (fun n => {w | x + t n • w ∈ S}) := by
  ext d
  simp only [mem_iUnion]
  constructor
  · intro hd
    obtain ⟨t, ht, u, hu, hS⟩ := (mem_posTangentConeAt_iff_exists_tendsto hx).mp hd
    obtain ⟨ht₀, hp⟩ := tendsto_nhdsWithin_iff.mp ht
    obtain ⟨φ, hφ, hpos⟩ := extraction_of_eventually_atTop hp
    refine ⟨t ∘ φ, hpos, ht₀.comp hφ.tendsto_atTop, innerLimit_subset_outerLimit _ ?_⟩
    exact ⟨u ∘ φ, hφ.tendsto_atTop.eventually hS, hu.comp hφ.tendsto_atTop⟩
  · rintro ⟨t, hp, ht, φ, hφ, u, hS, hu⟩
    have ht' : Tendsto t atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, .of_forall hp⟩
    exact mem_posTangentConeAt_of_tendsto (ht'.comp hφ.tendsto_atTop) hu (.of_forall hS)

/-- In finite dimension a regular normal pairs nonpositively with every outer limit of
feasible directions, and this test over all positive step sequences suffices. -/
theorem mem_regularNormalConeAt_iff_forall_outerLimit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {S : Set H} {x v : H} (hx : x ∈ S) :
    v ∈ regularNormalConeAt S x ↔ ∀ t : ℕ → ℝ, (∀ n, 0 < t n) → Tendsto t atTop (𝓝 0) →
      ∀ d ∈ outerLimit (fun n => {w | x + t n • w ∈ S}), ⟪v, d⟫ ≤ 0 := by
  rw [regularNormalConeAt_eq_conePolar hx, SetLike.mem_coe, mem_conePolar,
    posTangentConeAt_eq_iUnion_outerLimit hx]
  simp only [forall_mem_iUnion]

end Optimlib
