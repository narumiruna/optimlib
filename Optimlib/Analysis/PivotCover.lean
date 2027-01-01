module

public import Optimlib.Analysis.PivotFit
public import Optimlib.Analysis.SchurRows

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PivotRecords

open Matrix Finset SchurPivot
open scoped Matrix.Norms.L2Operator

variable {n m : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℝ

theorem exists_fit {A : Fin m → M} {c Y : M} {E : Submodule ℝ (Fin m → ℝ)}
    {x b : Fin m → ℝ} {B v u : ℝ}
    (hB : 16 ≤ B) (hn : (2 : ℝ) ^ n ≤ B) (hm : (m : ℝ) ≤ B)
    (ha : ∑ i, ‖A i‖ ≤ B) (hcase : c = 0 ∨ b = 0) (he : x ∈ E) (hx : ‖x‖ = 1)
    (hY : Y.PosSemidef) (htr : Y.trace = 1)
    (hr : ∑ i, |(A i * Y).trace - u * b i| ≤ 4 * B ^ 2 * (B ^ 56)⁻¹)
    (hz : (pencil A c (B ^ 48)⁻¹ x v).PosDef)
    (ht : (pencil A c (B ^ 48)⁻¹ x v * Y).trace ≤ 2 * (B ^ 48)⁻¹) :
    ∃ t, Fits t A c b (B ^ 48)⁻¹ E := by
  have hle : ∀ i, |x i| ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mp hx.le
  obtain ⟨i, hi⟩ := not_forall.mp (mt (pi_norm_lt_iff zero_lt_one).mpr hx.not_lt)
  obtain ⟨s, hs⟩ : ∃ s : Bool, x i = if s then 1 else -1 := by
    rcases (abs_eq zero_le_one).mp ((hle i).antisymm (not_lt.mp hi)) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨J, K, h⟩ := exists_selected hz (rank m) (show (0 : ℝ) < 1 / 8 by norm_num)
  have hK := h.greedy.partialInverse hz
  rcases h.card_le.eq_or_lt with hj | hj
  · let t : Active n m := ⟨(i, s, none, ⟨J, h.card_le⟩), Or.inl ⟨hj, rfl⟩⟩
    exact ⟨t, x, he, hs, hle, v, 0, K, hz, hK, h.small, isSymm_zero, fun _ h => nomatch h⟩
  · obtain ⟨a, haJ, _, hrows⟩ := h.exists_rows hz hj hB (by simpa using hn)
      hm hY htr ht ha hr
    let t : Active n m := ⟨(i, s, some a, ⟨J, h.card_le⟩), Or.inr ⟨hj, a, haJ, rfl⟩⟩
    obtain ⟨w, hw, hb⟩ : ∃ w : ℝ, pencil A c (B ^ 48)⁻¹ x w = pencil A c (B ^ 48)⁻¹ x v ∧
        ∀ j, w * b j = u / Y a a * b j := by
      rcases hcase with hc | hb
      · exact ⟨u / Y a a, by simp [pencil, hc], fun _ => rfl⟩
      · exact ⟨v, rfl, by simp [hb]⟩
    refine ⟨t, x, he, hs, hle, w, (Y a a)⁻¹ • Y, K, ?_⟩
    rw [hw]
    refine ⟨hz, hK, h.small, hY.isHermitian.isSymm.smul _, ?_⟩
    intro a' ha'
    obtain rfl := Option.some.inj ha'
    simpa only [hb] using hrows

end Optimlib.PivotRecords
