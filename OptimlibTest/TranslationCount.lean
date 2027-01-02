import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.TranslationCount

open Optimlib.TranslationCount Real Finset
open scoped BigOperators Classical

noncomputable section

private def plane : System Unit (Fin 2 → ℤ) ℕ where
  point := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  size z := |(z 0 : ℝ)| + |(z 1 : ℝ)|
  size_zero := by simp
  size_add := by
    intro u v
    simp only [Pi.add_apply, Int.cast_add]
    exact (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans_eq (add_add_add_comm ..)
  valid k s := s = 0.18 * k
  shifts k := {
    carrier := {z | ∀ i : Fin 2, i.val < k → z i = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' := fun {u v} hu hv i hi => by rw [Pi.add_apply, hu i hi, hv i hi, add_zero]
    neg_mem' := fun {u} hu i hi => by rw [Pi.neg_apply, hu i hi, neg_zero] }

local notation "width" => (2 : ℝ) ^ (100 : ℕ)

private theorem two_steps : Steps plane univ (width) 0.36 := by
  intro T _ _ k s hs hlt
  change s = 0.18 * k at hs
  subst s
  have hk : k < 2 := by
    have : (k : ℝ) < 2 := by linarith
    exact_mod_cast this
  let f (l : Fin 1024) (i : Fin 2) : ℤ := if i.val = k then l.val else 0
  refine ⟨{ J := 1, M := 1024, w := 0.18, group := fun _ => T, next := fun _ => k + 1,
            shift := fun _ => f, progress := le_rfl, subset := fun _ => Subset.refl _,
            mass := ?_, valid := ?_, restrict := ?_, allowed := ?_, short := ?_, recover := ?_ }⟩
  · have he : (width) ^ (0.18 / 2 : ℝ) = 512 := by
      rw [← rpow_natCast_mul (by norm_num)]
      norm_num
    norm_num [he]
  · intro _
    change 0.18 * (k : ℝ) + 0.18 = 0.18 * ((k + 1 : ℕ) : ℝ)
    simp [mul_add]
  · exact fun _ _ h i hi => h i (Nat.lt_succ_of_lt hi)
  · exact fun _ _ i hi => ite_eq_right (Nat.ne_of_lt hi)
  · intro _ l
    have hpow : (1024 : ℝ) ≤ (width) ^ (0.97 : ℝ) := by
      rw [← rpow_natCast_mul (by norm_num)]
      refine le_trans (b := (2 : ℝ) ^ (10 : ℝ)) ?_ (rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
      norm_num
    apply le_trans _ hpow
    dsimp [plane, f]
    interval_cases k <;> simp
  · intro j l j' l' x _ y _ u hu v hv _ _ he
    have h := congrFun he ⟨k, hk⟩
    simp only [Pi.add_apply, hu ⟨k, hk⟩ (Nat.lt_succ_self k), hv ⟨k, hk⟩ (Nat.lt_succ_self k)] at h
    change (0 : ℤ) + _ + _ = 0 + _ + _ at h
    exact ⟨Subsingleton.elim _ _, Fin.ext (by simpa [plane, f] using h)⟩

theorem two_level_lower_bound : ∃ V : Finset (Fin 2 → ℤ), (524288 : ℝ) ≤ V.card ∧
    ∀ z ∈ V, |(z 0 : ℝ)| + |(z 1 : ℝ)| ≤ (width) ^ (0.98 : ℝ) := by
  have hsize : ((2 : ℕ) : ℝ) * (width) ^ (0.97 : ℝ) ≤ (width) ^ (0.98 : ℝ) := by
    rw [← rpow_natCast_mul (by norm_num), ← rpow_natCast_mul (by norm_num), Nat.cast_ofNat,
      ← rpow_one (2 : ℝ)]
    norm_num
  obtain ⟨V, hV, hs⟩ := two_steps.exists_translates (by norm_num) (by norm_num)
    (a := 0) (by simp [plane]) (by norm_num : (0.36 : ℝ) ≤ 0.18 * ((2 : ℕ) : ℝ)) hsize
  refine ⟨V, ?_, ?_⟩
  · rw [← rpow_natCast_mul (by norm_num)] at hV
    norm_num at hV
    exact_mod_cast hV
  · intro z hz
    obtain ⟨_, _, u, _, hu, rfl⟩ := hs z hz
    change |((0 + u : Fin 2 → ℤ) 0 : ℝ)| + |((0 + u : Fin 2 → ℤ) 1 : ℝ)| ≤ _
    rw [zero_add]; exact hu

theorem opposite_cells : (1 : ℝ) / 4 ≤
    ((-1 / 4 : ℝ) - 1 / 4) * (center 0 1 (-1 / 4) - center 0 1 (1 / 4)) := by
  have h (z : ℤ) : 1 / (4 : ℝ) ≤ |1 / 4 - (0 + (z : ℝ) * 1)| := by
    rcases lt_or_ge z 1 with h | h
    · have hz : (z : ℝ) ≤ 0 := by exact_mod_cast (show z ≤ 0 by omega)
      exact le_trans (by linarith only [hz]) (le_abs_self _)
    · have hz : 1 ≤ (z : ℝ) := by exact_mod_cast h
      exact le_trans (by linarith only [hz]) (neg_le_abs _)
  have h' : Interior 0 1 4 (-1 / 4) := by
    intro z
    simpa [neg_div, neg_sub_neg, abs_sub_comm, add_comm] using h (-z)
  have hn : center 0 1 (-1 / 4) ≠ center 0 1 (1 / 4) := by norm_num [center]
  simpa using (le_max_left _ _).trans (center_gap (by norm_num) (by norm_num) h' h hn)

open DenseSDP RecordPrecision ProfileRecord SymmetricMatrix

variable {n m ℓ : ℕ} [NeZero n] [NeZero m] {B C ξ : ℝ} (P : DenseSDP n m)
  (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2)
  (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ) (hp : Parameters m B C ξ)

local notation "N" => inputBits P GridNoise.full ℓ
local notation "R" => (2 : ℝ) ^ bits m N C
local notation "T" => horizon m B ξ
local notation "ε" => ((2 : ℝ) ^ precision m N B C ξ)⁻¹
local notation "A[" u "]" => rowMap (sample P GridNoise.full u)
local notation "high[" x "]" => HighCost ((2 : ℝ) ^ ℓ) R (ξ * m) T x

include hn hd hw hp

theorem high_primal (hb : P.b ≠ 0) :
    (𝔼 u : Draw .full n m ℓ, if ∃ x y,
      (|sdpPrimalMargin A[u] P.rhs| ≤ ε ∧ PrimalMarginPair A[u] P.rhs x (coef.symm y) ∧
        ∃ v : ℝ, 0 ≤ v ∧ ∑ i, |A[u] (coef.symm y) i - v * P.rhs i| ≤ ((R) ^ T)⁻¹) ∧
      high[x] ∧ high[y] then (1 : ℝ) else 0) ≤ ((2 : ℝ) ^ ℓ) ^ (-(ξ * m) / 2) :=
  P.record_high_le hn hd hw hp
    (fun u x y => |sdpPrimalMargin A[u] P.rhs| ≤ ε ∧ PrimalMarginPair A[u] P.rhs x (coef.symm y) ∧
      ∃ v : ℝ, 0 ≤ v ∧ ∑ i, |A[u] (coef.symm y) i - v * P.rhs i| ≤ ((R) ^ T)⁻¹)
    (.inl ⟨hb, fun _ _ _ hu => ⟨hu.1, hu.2.1⟩⟩)

theorem high_dual (hc : ¬ P.cost.toMatrix.PosSemidef) :
    (𝔼 u : Draw .full n m ℓ, if ∃ x y,
      (|sdpDualMargin A[u] P.cost| ≤ ε ∧ DualMarginPair A[u] P.cost x (coef.symm y) ∧
        ∑ i, |A[u] (coef.symm y) i| ≤ ((R) ^ T)⁻¹) ∧
      high[x] ∧ high[y] then (1 : ℝ) else 0) ≤ ((2 : ℝ) ^ ℓ) ^ (-(ξ * m) / 2) :=
  P.record_high_le hn hd hw hp
    (fun u x y => |sdpDualMargin A[u] P.cost| ≤ ε ∧ DualMarginPair A[u] P.cost x (coef.symm y) ∧
      ∑ i, |A[u] (coef.symm y) i| ≤ ((R) ^ T)⁻¹)
    (.inr ⟨hc, fun _ _ _ hu => ⟨hu.1, hu.2.1⟩⟩)

end

end Optimlib.Examples.TranslationCount

#print axioms Optimlib.Examples.TranslationCount.high_primal
#print axioms Optimlib.Examples.TranslationCount.high_dual

#print axioms Optimlib.Examples.TranslationCount.two_level_lower_bound
#print axioms Optimlib.Examples.TranslationCount.opposite_cells
#print axioms Optimlib.TranslationCount.residual
#print axioms Optimlib.TranslationCount.norm_residual
#print axioms Optimlib.TranslationCount.sub_residual_mem
#print axioms Optimlib.TranslationCount.annihilator
#print axioms Optimlib.TranslationCount.annihilator_anti
#print axioms Optimlib.TranslationCount.inner_residual
#print axioms Optimlib.TranslationCount.abs_inner_le_distance
#print axioms Optimlib.TranslationCount.normal
#print axioms Optimlib.TranslationCount.normal_bounds
#print axioms Optimlib.TranslationCount.inner_normal
#print axioms Optimlib.TranslationCount.Close
#print axioms Optimlib.TranslationCount.exists_denominator
#print axioms Optimlib.TranslationCount.card_le_box
#print axioms Optimlib.TranslationCount.width_bounds
#print axioms Optimlib.TranslationCount.System
#print axioms Optimlib.TranslationCount.Step
#print axioms Optimlib.TranslationCount.Steps
#print axioms Optimlib.TranslationCount.Steps.exists_translates
#print axioms Optimlib.TranslationCount.Shift
#print axioms Optimlib.TranslationCount.gridPoint
#print axioms Optimlib.TranslationCount.grid_le
#print axioms Optimlib.TranslationCount.weight
#print axioms Optimlib.TranslationCount.multiplicity
#print axioms Optimlib.TranslationCount.exists_class
#print axioms Optimlib.TranslationCount.group_scale
#print axioms Optimlib.TranslationCount.shift_bounds
#print axioms Optimlib.TranslationCount.Interior
#print axioms Optimlib.TranslationCount.exists_interiors
#print axioms Optimlib.TranslationCount.center
#print axioms Optimlib.TranslationCount.abs_sub_center
#print axioms Optimlib.TranslationCount.center_gap
#print axioms Optimlib.TranslationCount.cellWidth
#print axioms Optimlib.TranslationCount.Groups
#print axioms Optimlib.TranslationCount.exists_groups
#print axioms Optimlib.TranslationCount.Groups.step
#print axioms Optimlib.TranslationCount.shiftMap
#print axioms Optimlib.TranslationCount.shiftMap_apply
#print axioms Optimlib.TranslationCount.entry_le_norm
#print axioms Optimlib.TranslationCount.shiftMap_of_collision
#print axioms Optimlib.TranslationCount.Spaces
#print axioms Optimlib.TranslationCount.Stable
#print axioms Optimlib.TranslationCount.exists_stable
#print axioms Optimlib.TranslationCount.height_add_direction
#print axioms Optimlib.TranslationCount.cost_add_direction
#print axioms Optimlib.TranslationCount.Stable.projected_lower
#print axioms Optimlib.TranslationCount.Stable.center_separation
#print axioms Optimlib.TranslationCount.extend_projected
#print axioms Optimlib.TranslationCount.gridSystem
#print axioms Optimlib.TranslationCount.valid_zero
#print axioms Optimlib.TranslationCount.shifts_anti
#print axioms Optimlib.TranslationCount.Step.relax
#print axioms Optimlib.TranslationCount.Cross
#print axioms Optimlib.TranslationCount.Cross.normalized
#print axioms Optimlib.TranslationCount.discrepancy
#print axioms Optimlib.TranslationCount.gap
#print axioms Optimlib.TranslationCount.Arrangement
#print axioms Optimlib.TranslationCount.Arrangement.recover
#print axioms Optimlib.TranslationCount.Direction
#print axioms Optimlib.TranslationCount.Normalized
#print axioms Optimlib.TranslationCount.Direction.normalized
#print axioms Optimlib.TranslationCount.Geometry
#print axioms Optimlib.TranslationCount.Precision
#print axioms Optimlib.TranslationCount.Geometry.step
#print axioms Optimlib.TranslationCount.high_cost_expect_le
#print axioms Optimlib.TranslationCount.precision_of_bound
#print axioms Optimlib.TranslationCount.high_cost
#print axioms Optimlib.DenseSDP.record_high_le
