module

public import Optimlib.Analysis.PrefixMeasurements
public import Mathlib.Algebra.Order.BigOperators.Expect
import Optimlib.Analysis.FiniteCover
import Optimlib.Analysis.FiniteSampling
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.SharedMeasurements

open Module Finset
open scoped BigOperators Classical

variable {n H : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin n)

private theorem exists_direction (G : Grid n H) (U : Submodule ℝ V)
    (i : Fin (finrank ℝ U)) :
    ∃ (x : U) (k : Fin n), 0 < |(x : V) k| ∧ ‖x‖ ≤ n * |(x : V) k| ∧
      ∀ j, j ≠ i → row (G (pick U j)) x = 0 := by
  let f : U →ₗ[ℝ] ({j // j ≠ i} → ℝ) := LinearMap.pi fun j =>
    ((row (G (pick U j.val))).comp U.subtypeL).toLinearMap
  have hdim : finrank ℝ ({j // j ≠ i} → ℝ) < finrank ℝ U := by
    rw [finrank_pi]
    exact (Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)).trans_eq (Fintype.card_fin _)
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hdim)
  have hpos := norm_pos_iff.mpr hx'
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun k => |(x : V) k|) ⟨pick U i, mem_univ _⟩
  have hnorm : ‖x‖ ≤ n * |(x : V) k| := by
    change ‖(x : V)‖ ≤ _
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff, mul_pow]
    refine ⟨by positivity, ?_⟩
    have ht := sum_le_sum fun j hj => pow_le_pow_left₀ (abs_nonneg _) (hk j hj) 2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
    simp only [Real.norm_eq_abs]
    refine ht.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from Nat.zero_lt_of_lt (pick U i).isLt)
    simpa [sq] using mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg n)
  refine ⟨x, k, pos_of_mul_pos_right (hpos.trans_le hnorm) (Nat.cast_nonneg n), hnorm, ?_⟩
  intro j hj
  exact congrFun (LinearMap.mem_ker.mp hx) ⟨j, hj⟩

private theorem column_of_row {G : Grid n H} {U : Submodule ℝ V}
    {i : Fin (finrank ℝ U)} {x : U} {k : Fin n}
    (hk : 0 < |(x : V) k|) (hx : ‖x‖ ≤ n * |(x : V) k|)
    (hz : ∀ j, j ≠ i → row (G (pick U j)) x = 0) (a : Fin n → Fin H)
    (ha : |(x : V) k| / 2 ≤ |row a x|) : HasColumn (Function.update G (pick U i) a) U i := by
  have hp := (half_pos hk).trans_le ha
  refine ⟨(row a x)⁻¹ • x, ?_, ?_⟩
  · ext j
    rw [Submodule.coe_smul_of_tower, map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    change _ * row (Function.update G (pick U i) a (pick U j)) x = _
    split
    · subst j
      rw [Function.update_self, inv_mul_cancel₀ (abs_pos.mp hp)]
    · next h =>
        rw [Function.update_of_ne (show pick U j ≠ pick U i from
          fun he => h (Fin.ext (congrArg (@Fin.val n) he))), hz _ h, mul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_le_iff₀ hp]
    linarith only [hx, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n)]

private theorem row_difference (a : Fin n → Fin H) (k : Fin n) (x : V)
    {s t : Fin H} (hst : s ≠ t) :
    |x k| ≤ |row (Function.update a k s) x - row (Function.update a k t) x| := by
  rw [row_apply, row_apply, ← sum_sub_distrib, sum_eq_single k]
  · rw [Function.update_self, Function.update_self, ← sub_mul, abs_mul]
    refine le_mul_of_one_le_left (abs_nonneg _) ?_
    exact_mod_cast Int.one_le_abs (show ((s.val : ℤ) - (t.val : ℤ)) ≠ 0 from
      sub_ne_zero.mpr (by exact_mod_cast (mt Fin.ext hst)))
  · intro j _ hj
    rw [Function.update_of_ne hj, Function.update_of_ne hj, sub_self]
  simp

/-- Tao and Vu, arXiv:0903.0614, Lemma 5.1. -/
theorem column_failure [NeZero H] (U : Submodule ℝ V) (i : Fin (finrank ℝ U)) :
    (𝔼 G : Grid n H, if ¬ HasColumn G U i then (1 : ℝ) else 0) ≤ 1 / H := by
  rw [← expect_resampleMean (pick U i)]
  refine expect_le univ_nonempty fun G _ => ?_
  obtain ⟨x, k, hk, hx, hz⟩ := exists_direction G U i
  rw [resampleMean_real, ← expect_resampleMean k]
  refine expect_le univ_nonempty fun a _ => ?_
  rw [resampleMean_real, expect_eq_sum_div_card, sum_boole, card_univ, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  apply card_le_one.mpr
  intro s hs t ht
  by_contra hst
  have h₁ := lt_of_not_ge (mt (column_of_row hk hx hz _) (mem_filter.mp hs).2)
  have h₂ := lt_of_not_ge (mt (column_of_row hk hx hz _) (mem_filter.mp ht).2)
  have h := (row_difference a k (x : V) hst).trans (abs_sub _ _)
  linarith only [h, h₁, h₂]

theorem failure_le [NeZero H] (U : Submodule ℝ V) :
    (𝔼 G : Grid n H, if ¬ Valid G U then (1 : ℝ) else 0) ≤ (n : ℝ) / H := by
  refine (expect_le_of_finite_cover (fun G => ¬ Valid G U) (fun i G => ¬ HasColumn G U i)
    (fun G h => not_forall.mp (mt valid_of_columns h)) (column_failure U)).trans ?_
  rw [Fintype.card_fin, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (U.finrank_le.trans_eq finrank_euclideanSpace_fin)) (Nat.cast_nonneg _)

theorem exists_shared [NeZero H] {Ω : Type*} {J : Ω → Type*} [∀ w, Fintype (J w)]
    (S : Finset Ω) (U : ∀ w, J w → Submodule ℝ V)
    (hsize : ∀ w ∈ S, 2 * Fintype.card (J w) * n ≤ H) :
    ∃ (G : Grid n H) (T : Finset Ω), T ⊆ S ∧ S.card ≤ 2 * T.card ∧
      ∀ w ∈ T, ∀ j, Valid G (U w j) := by
  let good (G : Grid n H) (w : Ω) := ∀ j, Valid G (U w j)
  have bound (w : Ω) (hw : w ∈ S) :
      (𝔼 G : Grid n H, if ¬ good G w then (1 : ℝ) else 0) ≤ 1 / 2 := by
    refine (expect_le_of_finite_cover (fun G => ¬ good G w)
      (fun j G => ¬ Valid G (U w j)) (fun _ => not_forall.mp)
      (fun j => failure_le (U w j))).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos H)) (by norm_num)]
    have ht : 2 * (Fintype.card (J w) : ℝ) * n ≤ H := by exact_mod_cast hsize w hw
    linarith only [ht]
  have hmean :
      (𝔼 G : Grid n H, ∑ w ∈ S, if ¬ good G w then (1 : ℝ) else 0) ≤ (S.card : ℝ) * (1 / 2) := by
    rw [expect_sum_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul S _ _ bound
  obtain ⟨G, _, hG⟩ := exists_le_of_expect_le univ_nonempty hmean
  refine ⟨G, S.filter (good G), filter_subset _ _, ?_, fun _ hw => (mem_filter.mp hw).2⟩
  rw [sum_boole] at hG
  have ht : 2 * (S.filter fun w => ¬ good G w).card ≤ S.card := by
    exact_mod_cast (show 2 * ((S.filter fun w => ¬ good G w).card : ℝ) ≤ S.card by linarith)
  have hs := card_filter_add_card_filter_not (s := S) (good G)
  omega

end Optimlib.SharedMeasurements
