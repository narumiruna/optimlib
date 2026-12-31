module

public import Optimlib.Algorithm.PenaltySchedule
public import Optimlib.Algorithm.PenaltyInner

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped NNReal

namespace Optimlib.PenaltyState

variable {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

local notation "X" => PiLp 2 (fun i => WithLp 2 (ℝ × E i))

def count (s : PenaltyState X) (F : X → X) (m : ℝ) (L : ℝ≥0) : ℕ :=
  penaltyInnerCount F m L s.μ s.α s.η s.x

def advance (s : PenaltyState X) (F : X → X) (m : ℝ) (L : ℝ≥0) (τ : ℝ) : PenaltyState X :=
  s.update τ (penaltyInnerIterate F m L s.μ s.α s.x (s.count F m L))

def run (s : PenaltyState X) (F : X → X) (m : ℝ) (L : ℝ≥0) (τ : ℝ) (k : ℕ) : PenaltyState X :=
  (fun t => advance t F m L τ)^[k] s

theorem run_succ (s : PenaltyState X) (F : X → X) (m : ℝ) (L : ℝ≥0) (τ : ℝ) (k : ℕ) :
    s.run F m L τ (k + 1) = (s.run F m L τ k).advance F m L τ :=
  Function.iterate_succ_apply' _ _ _

variable {m ε : ℝ} {L : ℝ≥0}

theorem stops_of_stronglyMonotone [∀ i, CompleteSpace (E i)] {F : X → X} {s : PenaltyState X}
    (hm : IsStronglyMonotoneOn Set.univ F m) (hl : LipschitzWith L F)
    (hm0 : 0 < m) (hmL : m ≤ L) (h₀ : s.Valid) (hε : 0 < ε) (τ : ℝ) :
    ∃ n, StopsAt F τ ε (s.run F m L τ) n := by
  obtain ⟨p, hp, _⟩ := existsUnique_socComplementarity_of_stronglyMonotone hm hl hm0
  refine exists_stopping_time (div_pos hm0 (Nat.cast_pos.mpr Fintype.card_pos)) one_lt_two
    hm.uniformBlockP hp hl.continuous.continuousAt hε h₀ ?_
  intro k hv hg
  rw [run_succ]
  exact ⟨hg, ⟨hv.2.2.le, penaltyInnerIterate_spec hm hl hm0 hmL hv.2.1 hv.2.2 _ _⟩, rfl⟩

theorem inner_work_le {F : X → X} {s : PenaltyState X} {τ : ℝ} (hm0 : 0 < m) (hmL : m ≤ L)
    (h₀ : s.Valid) (n : ℕ) (budget : ℕ → ℕ)
    (hb : ∀ k < n, let t := s.run F m L τ k
        penaltyInnerFactor m L t.α ^ budget k * ‖penaltyInnerMap F t.μ t.α t.x‖ ≤ t.η) :
    ∑ k ∈ Finset.range n, (s.run F m L τ k).count F m L ≤ ∑ k ∈ Finset.range n, budget k := by
  have hv (k : ℕ) : (s.run F m L τ k).Valid := by
    induction k with
    | zero => exact h₀
    | succ k ih => rw [run_succ]; exact ih.update _ _
  exact Finset.sum_le_sum fun k hk =>
    (penaltyInnerCount_le_iff hm0 hmL (hv k).2.1 (hv k).2.2 F _ _ _).mpr (hb k (Finset.mem_range.mp hk))

end Optimlib.PenaltyState
