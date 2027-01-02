module

public import Mathlib.Topology.UniformSpace.Real

@[expose] public section

set_option autoImplicit false

open Filter

namespace Optimlib

theorem exists_compact_repair {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {K : Set X} (hK : IsCompact K) (g : ι → X → ℝ) (hg : ∀ i, Continuous (g i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∃ y ∈ K, (∀ i, g i x ≤ ε → g i y ≤ 0) ∧
      (∀ i, 0 ≤ g i x → 0 ≤ g i y) := by
  apply Eventually.exists_gt
  apply hK.eventually_forall_of_forall_eventually
  intro y hy
  refine Eventually.mono ?_ fun _ hz => ⟨y, hy, hz⟩
  refine (eventually_all.mpr ?_).and (eventually_all.mpr ?_)
  · intro i
    rcases le_or_gt (g i y) 0 with h | h
    · exact Eventually.of_forall fun _ _ => h
    exact (continuousAt_fst.eventually_lt ((hg i).comp continuous_snd).continuousAt h).mono
      fun _ hlt hle => (hlt.not_ge hle).elim
  · intro i
    rcases le_or_gt 0 (g i y) with h | h
    · exact Eventually.of_forall fun _ _ => h
    exact (((hg i).comp continuous_snd).continuousAt.eventually_lt continuousAt_const h).mono
      fun _ hlt hle => (hlt.not_ge hle).elim

end Optimlib
