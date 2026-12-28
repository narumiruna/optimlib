/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Variational.NormalCone

public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace Optimlib

/-- A Clarke direction can be added to a contingent direction: use the feasible
points for the latter as moving base points for the former. -/
theorem add_mem_posTangentConeAt_of_mem_clarkeTangentConeAt {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set F} {x d v : F}
    (hd : d ∈ posTangentConeAt S x) (hv : v ∈ clarkeTangentConeAt S x) :
    d + v ∈ posTangentConeAt S x := by
  obtain ⟨t, ht, u, hu, hmem⟩ := (mem_posTangentConeAt_iff_exists_tendsto hv.1).mp hd
  classical
  let y := fun n => if x + t n • u n ∈ S then x + t n • u n else x
  have hy : y =ᶠ[atTop] fun n => x + t n • u n := hmem.mono fun _ hn => ite_eq_left hn
  have hlim : Tendsto y atTop (𝓝 x) := by
    apply Tendsto.congr' hy.symm
    simpa using (tendsto_const_nhds (x := x)).add ((tendsto_nhdsWithin_iff.mp ht).1.smul hu)
  have hS (n : ℕ) : y n ∈ S := by
    unfold y
    split
    · assumption
    · exact hv.1
  obtain ⟨w, hw, hwS⟩ := hv.2 y hlim hS t ht
  refine mem_posTangentConeAt_of_tendsto ht (hu.add hw) ?_
  filter_upwards [hy, hwS] with n hn h
  rwa [smul_add, ← add_assoc, ← hn]

end Optimlib
