/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.TangentSet

public section

open Filter Topology

namespace Optimlib

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] {S : ∀ i, Set (E i)} {x d : ∀ i, E i}

private theorem exists_tendsto_pi_iff (S : ∀ i, Set (E i)) (p : ∀ i, E i)
    (a : ℕ → ∀ i, E i) (s : ℕ → ℝ) :
    (∃ v : ℕ → ∀ i, E i, Tendsto v atTop (𝓝 p) ∧
      ∀ᶠ n in atTop, a n + s n • v n ∈ Set.univ.pi S) ↔
    ∀ i, ∃ v : ℕ → E i, Tendsto v atTop (𝓝 (p i)) ∧
      ∀ᶠ n in atTop, a n i + s n • v n ∈ S i := by
  constructor
  · rintro ⟨v, hv, hs⟩ i
    exact ⟨_, hv.apply_nhds i, hs.mono fun _ h => Set.mem_univ_pi.mp h i⟩
  · intro h
    choose v hv hs using h
    refine ⟨fun n i => v i n, tendsto_pi_nhds.mpr hv, ?_⟩
    exact (eventually_all.mpr hs).mono fun _ h => Set.mem_univ_pi.mpr h

theorem innerTangentConeAt_pi (S : ∀ i, Set (E i)) (x : ∀ i, E i) :
    innerTangentConeAt (Set.univ.pi S) x =
      Set.univ.pi fun i => innerTangentConeAt (S i) (x i) := by
  ext d
  rw [Set.mem_univ_pi]
  constructor
  · intro hd i h hh
    exact (exists_tendsto_pi_iff S d (fun _ => x) h).mp (hd h hh) i
  · intro hd h hh
    exact (exists_tendsto_pi_iff S d (fun _ => x) h).mpr fun i => hd i h hh

theorem posTangentConeAt_pi_subset (S : ∀ i, Set (E i)) (x : ∀ i, E i) :
    posTangentConeAt (Set.univ.pi S) x ⊆
      Set.univ.pi fun i => posTangentConeAt (S i) (x i) := by
  intro d hd
  obtain ⟨c, v, hv, hs, hd⟩ := mem_tangentConeAt_iff_exists_seq.mp hd
  refine Set.mem_univ_pi.mpr fun i => mem_tangentConeAt_iff_exists_seq.mpr ?_
  exact ⟨c, _, hv.apply_nhds i, hs.mono fun _ h => Set.mem_univ_pi.mp h i, hd.apply_nhds i⟩

theorem posTangentConeAt_pi
    (h : ∀ i, innerTangentConeAt (S i) (x i) = posTangentConeAt (S i) (x i)) :
    posTangentConeAt (Set.univ.pi S) x =
      Set.univ.pi fun i => posTangentConeAt (S i) (x i) := by
  refine Set.Subset.antisymm (posTangentConeAt_pi_subset S x) ?_
  rw [← Set.pi_congr rfl (fun i _ => h i), ← innerTangentConeAt_pi]
  intro d hd
  obtain ⟨t, ht⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨v, hv, hs⟩ := hd t ht
  exact mem_posTangentConeAt_of_tendsto ht hv hs

theorem innerTangentConeAt_pi_eq
    (h : ∀ i, innerTangentConeAt (S i) (x i) = posTangentConeAt (S i) (x i)) :
    innerTangentConeAt (Set.univ.pi S) x = posTangentConeAt (Set.univ.pi S) x := by
  rw [innerTangentConeAt_pi, posTangentConeAt_pi h]
  exact Set.pi_congr rfl fun i _ => h i

theorem innerSecondOrderTangentSet_pi (S : ∀ i, Set (E i)) (x d : ∀ i, E i) :
    innerSecondOrderTangentSet (Set.univ.pi S) x d =
      Set.univ.pi fun i => innerSecondOrderTangentSet (S i) (x i) (d i) := by
  ext p
  rw [Set.mem_univ_pi]
  have split (h : ℕ → ℝ) := exists_tendsto_pi_iff S p (fun n => x + h n • d)
    (fun n => h n ^ 2 / 2)
  constructor
  · intro hp i h hh
    exact (split h).mp (hp h hh) i
  · intro hp h hh
    exact (split h).mpr fun i => hp i h hh

theorem secondOrderTangentSet_pi_subset (S : ∀ i, Set (E i)) (x d : ∀ i, E i) :
    secondOrderTangentSet (Set.univ.pi S) x d ⊆
      Set.univ.pi fun i => secondOrderTangentSet (S i) (x i) (d i) := by
  rintro p ⟨h, hh, v, hv, hs⟩
  exact Set.mem_univ_pi.mpr fun i =>
    ⟨h, hh, _, hv.apply_nhds i, hs.mono fun _ h => Set.mem_univ_pi.mp h i⟩

theorem secondOrderTangentSet_pi
    (h : ∀ i, innerSecondOrderTangentSet (S i) (x i) (d i) =
      secondOrderTangentSet (S i) (x i) (d i)) :
    secondOrderTangentSet (Set.univ.pi S) x d =
      Set.univ.pi fun i => secondOrderTangentSet (S i) (x i) (d i) := by
  refine Set.Subset.antisymm (secondOrderTangentSet_pi_subset S x d) ?_
  rw [← Set.pi_congr rfl (fun i _ => h i), ← innerSecondOrderTangentSet_pi]
  exact innerSecondOrderTangentSet_subset_secondOrderTangentSet _ _ _

theorem innerSecondOrderTangentSet_pi_eq
    (h : ∀ i, innerSecondOrderTangentSet (S i) (x i) (d i) =
      secondOrderTangentSet (S i) (x i) (d i)) :
    innerSecondOrderTangentSet (Set.univ.pi S) x d = secondOrderTangentSet (Set.univ.pi S) x d := by
  rw [innerSecondOrderTangentSet_pi, secondOrderTangentSet_pi h]
  exact Set.pi_congr rfl fun i _ => h i

end Optimlib
