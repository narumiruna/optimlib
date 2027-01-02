module

public import Optimlib.Analysis.LatticeCount
public import Optimlib.Analysis.LatticeIndexSum

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Finset Real

theorem exists_index_catalogue :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ), 1 ≤ e → ∀ (D : ℝ), 1 ≤ D →
      ∃ T : Finset (Submodule ℤ (Fin e → ℤ)), (T.card : ℝ) ≤ C * D ^ (e + 1) ∧
        ∀ L, L ∈ T ↔ 0 < latticeIndex L ∧ (latticeIndex L : ℝ) ≤ D := by
  obtain ⟨C, hC, hsum⟩ := exists_index_sum_bound
  refine ⟨C, hC, ?_⟩
  intro e he D hD
  have hfin : {L : Submodule ℤ (Fin e → ℤ) |
      0 < latticeIndex L ∧ (latticeIndex L : ℝ) ≤ D}.Finite :=
    ((Set.finite_Ioc 0 ⌊D⌋₊).preimage' (f := latticeIndex (s := e))
      fun _ hq => finite_index_eq e hq.1).subset fun _ hL => ⟨hL.1, Nat.le_floor hL.2⟩
  refine ⟨hfin.toFinset, ?_, fun _ => hfin.mem_toFinset⟩
  have hd := zero_le_one.trans hD
  have h := hsum e he D hd hfin.toFinset fun _ hL => hfin.mem_toFinset.mp hL
  calc
    _ = ∑ _ ∈ hfin.toFinset, (1 : ℝ) := by simp
    _ ≤ D ^ e * ∑ L ∈ hfin.toFinset, √(latticeIndex L : ℝ) / (latticeIndex L : ℝ) ^ e := by
      rw [mul_sum]
      refine sum_le_sum fun L hL => ?_
      obtain ⟨hp, hle⟩ := hfin.mem_toFinset.mp hL
      have hq : (1 : ℝ) ≤ latticeIndex L := Nat.one_le_cast.mpr hp
      rw [← mul_div_assoc, one_le_div (pow_pos (zero_lt_one.trans_le hq) e)]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hle e).trans
        (le_mul_of_one_le_right (pow_nonneg hd e) (one_le_sqrt.mpr hq))
    _ ≤ D ^ e * (C * D) := mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left (sqrt_le_self_iff.mpr (Or.inr hD)) hC.le))
      (pow_nonneg hd e)
    _ = _ := by rw [pow_succ, mul_left_comm]

end Optimlib.RationalSubspace
