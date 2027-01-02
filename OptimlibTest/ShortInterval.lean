import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.ShortInterval

open Real Finset ApproximationProfile ProfileRecord RationalSubspace
open scoped BigOperators

theorem translated_unit {W R : ℝ} {H : ℕ} (hh : H = 2 ^ 25)
    (hW : W = (2 : ℝ) ^ 100) (hR : R = W ^ 3) (q c : ℝ) :
    let v : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ : Unit => (1 : ℝ))
    (𝔼 x : Unit → Fin H, if |(q + (x ()).val) - c| ≤ (R ^ 2)⁻¹ then (1 : ℝ) else 0) ≤
      W ^ (-F W R v 1 - 0.06) := by
  intro v
  have hs : 2 * (Fintype.card Unit : ℝ) ≤ W ^ (0.01 : ℝ) := by
    rw [hW, ← rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), show ((100 : ℕ) : ℝ) * 0.01 = 1
      by norm_num, rpow_one]
    norm_num
  have hH : W ^ (0.25 : ℝ) ≤ (H : ℝ) := by
    rw [hW, ← rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), show ((100 : ℕ) : ℝ) * 0.25 =
      ((25 : ℕ) : ℝ) by norm_num, rpow_natCast]
    norm_num [hh]
  have hv : R⁻¹ < ‖v‖ := by
    have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.norm_eq]
    rw [hv, inv_lt_one₀ (by rw [hR, hW]; positivity)]
    norm_num [hR, hW]
  have hδ : 0 ≤ (R ^ 2)⁻¹ := by rw [hR, hW]; positivity
  have ht := short_interval_of_scale (j := 1) (R := R) (v := v)
    (fun _ => q) c (by norm_num [hW]) hs (by simp [hR]) hH (by norm_num [hh, hW]) (by decide) hδ le_rfl hv
  simpa [v] using ht

theorem degenerate_cover (s : Finset (Unit → ℤ)) :
    RowSeparated (⊥ : Submodule ℝ (Unit → ℝ)) s 0 ∧
      RowCover (⊥ : Submodule ℝ (Unit → ℝ)) 1 := by
  refine ⟨fun _ _ _ _ _ _ _ x hx => by rw [Submodule.mem_bot] at hx; simp [hx], ?_⟩
  intro z u _
  refine ⟨fun i => ⌊u i⌋, fun x hx => by rw [Submodule.mem_bot] at hx; simp [hx], fun i => ?_⟩
  rw [abs_sub_comm]
  exact (abs_of_nonneg (Int.fract_nonneg _)).le.trans (Int.fract_lt_one _).le

theorem zero_radius {ι : Type} [Fintype ι] [DecidableEq ι] {v : EuclideanSpace ℝ ι} {W R : ℝ}
    {H : ℕ} (hW : 1 < W) (hR : 0 < R) (hsize : 2 * (Fintype.card ι : ℝ) ≤ W ^ (0.01 : ℝ))
    (hH : W ^ (0.25 : ℝ) ≤ (H : ℝ)) (hv : 1 < ‖v‖) (c : ℝ) :
    (𝔼 x : ι → Fin H, if |(∑ i, ((x i).val : ℝ) * v i) - c| ≤ 0 then (1 : ℝ) else 0) ≤
      W ^ (-F W R v 0 - 0.06) := by
  simpa only [Pi.zero_apply, zero_add] using short_interval 0 c hW hR hsize hH
    le_rfl (j := 0) (by simp) (by simpa using hv : (R ^ 0)⁻¹ < ‖v‖)

theorem fresh_pair {n m ℓ i A L : ℕ} [NeZero m] (P : DenseSDP n m)
    {B C ξ β : ℝ} {u : ℕ → ℝ} (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2)
    (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ) (hp : RecordPrecision.Parameters m B C ξ)
    {x : EuclideanSpace ℝ (Fin m)} {Y : SymmetricMatrix (Fin n)}
    (hx : ‖x.ofLp‖ = 1) (hY : Y.toMatrix.trace = 1) (hi : i ∈ Ioc 0 L) :
    let W := (2 : ℝ) ^ ℓ
    let R := (2 : ℝ) ^ RecordPrecision.bits m (P.inputBits .full ℓ) C
    let y := SymmetricMatrix.coef Y
    let p := RecordPrecision.exponent m
    PowerGrid.Bounds A L p β u (jointF W R x y) →
    Fresh W x (R ^ (40 - PowerGrid.scale A L u i))
      (PairedSavings.forward β (PowerGrid.fraction p u) i) ∧
    Fresh W y (R ^ (40 - PowerGrid.reverseScale A L p u i)) (PowerGrid.reverseExponent L p β u i) := by
  intro W R y p hg
  obtain ⟨h₁, h₂⟩ := P.record_fresh hn hd hw hp hx hY
  exact ⟨(h₁.power hg hi).1, (h₂.power hg hi).2⟩

end Optimlib.Examples.ShortInterval

#print axioms Optimlib.ProfileRecord.Fresh
#print axioms Optimlib.ProfileRecord.Fresh.transfer
#print axioms Optimlib.ProfileRecord.FreshProfile
#print axioms Optimlib.ProfileRecord.FreshProfile.power
#print axioms Optimlib.ProfileRecord.FreshProfile.small
#print axioms Optimlib.RationalSubspace.exists_height_pivot
#print axioms Optimlib.RationalSubspace.exists_integer_lift
#print axioms Optimlib.RationalSubspace.RowCover
#print axioms Optimlib.RationalSubspace.RowSeparated
#print axioms Optimlib.RationalSubspace.RowCover.restrict
#print axioms Optimlib.RationalSubspace.exists_row_cover
#print axioms Optimlib.RationalSubspace.RowSeparated.card_mul_le
#print axioms Optimlib.RationalSubspace.interval_scale
#print axioms Optimlib.RationalSubspace.exists_minor_residues
#print axioms Optimlib.RationalSubspace.short_interval_count
#print axioms Optimlib.RationalSubspace.short_interval
#print axioms Optimlib.RationalSubspace.short_interval_of_scale
#print axioms Optimlib.DenseSDP.record_fresh
#print axioms Optimlib.RationalSubspace.IntegerSlab.restrict_pair
#print axioms Optimlib.Examples.ShortInterval.translated_unit
#print axioms Optimlib.Examples.ShortInterval.degenerate_cover
#print axioms Optimlib.Examples.ShortInterval.zero_radius
#print axioms Optimlib.Examples.ShortInterval.fresh_pair
