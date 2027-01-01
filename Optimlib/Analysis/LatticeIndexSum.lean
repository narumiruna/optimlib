module

public import Optimlib.Analysis.LatticeIndex
public import Optimlib.Analysis.IndexSums
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Finset

private noncomputable def indexWeight (s a : ℕ) : ℝ :=
  Real.sqrt (a : ℝ) / (a : ℝ) ^ s

private theorem indexWeight_mul (s a b : ℕ) (hb : 0 < b) :
    (b : ℝ) * indexWeight (s + 1) (a * b) =
      indexWeight (s + 1) a * indexWeight s b := by
  unfold indexWeight
  rw [Nat.cast_mul, Real.sqrt_mul (by positivity), mul_pow, pow_succ (b : ℝ)]
  field_simp

private theorem exists_index_sum_step {s : ℕ} {D : ℝ}
    (T : Finset (Submodule ℤ (Fin (s + 1) → ℤ)))
    (hT : ∀ L ∈ T, 0 < latticeIndex L ∧ (latticeIndex L : ℝ) ≤ D) :
    ∃ (A : Finset ℕ) (U : ℕ → Finset (Submodule ℤ (Fin s → ℤ))),
      (∀ a ∈ A, 0 < a ∧ (a : ℝ) ≤ D) ∧
      (∀ a ∈ A, ∀ J ∈ U a, 0 < latticeIndex J ∧ (latticeIndex J : ℝ) ≤ D / a) ∧
      (∑ L ∈ T, indexWeight (s + 1) (latticeIndex L)) ≤
        ∑ a ∈ A, indexWeight (s + 1) a * ∑ J ∈ U a, indexWeight s (latticeIndex J) := by
  classical
  obtain ⟨d, K, hindex, hcard⟩ := exists_index_step s
  let V (a : ℕ) := T.filter fun L => d L = a
  let U (a : ℕ) := (V a).image K
  simp_rw [hindex] at hT
  have hA : ∀ a ∈ T.image d, 0 < a ∧ (a : ℝ) ≤ D := by
    intro a ha
    obtain ⟨L, hL, rfl⟩ := mem_image.mp ha
    obtain ⟨hp, hle⟩ := hT L hL
    exact ⟨Nat.pos_of_mul_pos_right hp, (Nat.cast_le.mpr
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hp))).trans hle⟩
  have hU : ∀ a ∈ T.image d, ∀ J ∈ U a,
      0 < latticeIndex J ∧ (latticeIndex J : ℝ) ≤ D / a := by
    intro a ha J hJ
    obtain ⟨L, hL, rfl⟩ := mem_image.mp hJ
    obtain ⟨hLT, hd⟩ := mem_filter.mp hL
    obtain ⟨hp, hle⟩ := hT L hLT
    have hpos : 0 < (a : ℝ) := by exact_mod_cast (hA a ha).1
    refine ⟨Nat.pos_of_mul_pos_left hp, (le_div_iff₀ hpos).mpr ?_⟩
    rwa [Nat.cast_mul, hd, mul_comm] at hle
  refine ⟨T.image d, U, hA, hU, ?_⟩
  rw [← sum_fiberwise_of_maps_to (fun L hL => mem_image_of_mem d hL)]
  refine sum_le_sum fun a ha => ?_
  rw [← sum_fiberwise_of_maps_to (fun L hL => mem_image_of_mem K hL), mul_sum]
  refine sum_le_sum fun J hJ => ?_
  let F := (V a).filter fun L => K L = J
  have hF (L) (hL : L ∈ F) : d L = a ∧ K L = J :=
    ⟨(mem_filter.mp (mem_filter.mp hL).1).2, (mem_filter.mp hL).2⟩
  have hb := (hU a ha J hJ).1
  have hcount := hcard F a J (hA a ha).1 hb hF
  calc
    _ = (F.card : ℝ) * indexWeight (s + 1) (a * latticeIndex J) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun L hL => ?_
      rw [hindex, (hF L hL).1, (hF L hL).2]
    _ ≤ (latticeIndex J : ℝ) * indexWeight (s + 1) (a * latticeIndex J) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) (by unfold indexWeight; positivity)
    _ = _ := indexWeight_mul s a _ hb

private theorem index_sum_zero_le_one (T : Finset (Submodule ℤ (Fin 0 → ℤ))) :
    (∑ L ∈ T, indexWeight 0 (latticeIndex L)) ≤ 1 := by
  have hcard : T.card ≤ 1 := card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _
  have hone (L : Submodule ℤ (Fin 0 → ℤ)) : latticeIndex L = 1 := Nat.card_unique
  simpa [indexWeight, hone] using (Nat.cast_le (α := ℝ)).mpr hcard

private theorem index_series {s : ℕ} (hs : 1 ≤ s) :
    Summable (fun n : ℕ => 1 / (n : ℝ) ^ (s + 1)) ∧
    (∑' n : ℕ, 1 / (n : ℝ) ^ (s + 1)) ≤ 1 + 2 * (1 / 2 : ℝ) ^ s := by
  have h (T : Finset ℕ) : (∑ n ∈ T, 1 / (n : ℝ) ^ (s + 1)) ≤ 1 + 2 * (1 / 2 : ℝ) ^ s := by
    refine le_trans (le_of_eq ?_) (sum_inv_pow_le hs (T.erase 0)
      (fun _ hn => Nat.pos_of_ne_zero (mem_erase.mp hn).1))
    refine (sum_subset (erase_subset _ _) ?_).symm
    intro n hn hn'
    have : n = 0 := by simpa [hn] using hn'
    simp [this]
  have hsum := summable_of_sum_le (f := fun n : ℕ => 1 / (n : ℝ) ^ (s + 1))
    (fun _ => by positivity) h
  exact ⟨hsum, hsum.tsum_le_of_sum_le h⟩

theorem summable_index_series_excess :
    Summable (fun i : ℕ => (∑' n : ℕ, 1 / (n : ℝ) ^ (i + 2)) - 1) := by
  refine Summable.of_nonneg_of_le ?_ ?_
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  · intro i
    have h := (index_series (Nat.succ_pos i)).1.le_tsum 1 (fun _ _ => by positivity)
    simpa using sub_nonneg.mpr h
  · intro i
    have h := (index_series (Nat.succ_pos i)).2
    rw [pow_succ (1 / 2 : ℝ)] at h
    linarith

private noncomputable def indexConstant (s : ℕ) : ℝ :=
  2 * ∏ j ∈ Icc 2 s, ∑' n : ℕ, 1 / (n : ℝ) ^ j

private theorem indexConstant_nonneg (s : ℕ) : 0 ≤ indexConstant s :=
  mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => tsum_nonneg fun _ => by positivity)

private theorem indexConstant_le (s : ℕ) (hs : 1 ≤ s) :
    indexConstant s ≤ 2 * Real.exp (2 - 4 * (1 / 2 : ℝ) ^ s) := by
  induction s, hs using Nat.le_induction with
  | base => norm_num [indexConstant]
  | succ s hs ih =>
    have hb := (index_series hs).2
    rw [add_comm (1 : ℝ)] at hb
    calc
      _ = indexConstant s * (∑' n : ℕ, 1 / (n : ℝ) ^ (s + 1)) := by
        rw [indexConstant, prod_Icc_succ_top (by omega), ← mul_assoc, indexConstant]
      _ ≤ 2 * Real.exp (2 - 4 * (1 / 2 : ℝ) ^ s) * Real.exp (2 * (1 / 2 : ℝ) ^ s) :=
        mul_le_mul ih (hb.trans (Real.add_one_le_exp _)) (tsum_nonneg fun _ => by positivity)
          (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add, pow_succ]
        congr 2
        ring

private theorem index_sum_le (s : ℕ) (hs : 1 ≤ s) (D : ℝ) (hD : 0 ≤ D)
    (T : Finset (Submodule ℤ (Fin s → ℤ)))
    (hT : ∀ L ∈ T, 0 < latticeIndex L ∧ (latticeIndex L : ℝ) ≤ D) :
    (∑ L ∈ T, indexWeight s (latticeIndex L)) ≤ indexConstant s * Real.sqrt D := by
  induction s, hs using Nat.le_induction generalizing D with
  | base =>
    obtain ⟨A, U, hA, _, hsum⟩ := exists_index_sum_step T hT
    have hc : indexConstant 1 = 2 := by norm_num [indexConstant]
    rw [hc]
    refine hsum.trans (le_trans ?_ (sum_inv_sqrt_le hD A hA))
    refine sum_le_sum fun a ha => ?_
    refine (mul_le_mul_of_nonneg_left (index_sum_zero_le_one (U a))
      (by unfold indexWeight; positivity)).trans ?_
    rw [mul_one, indexWeight, pow_one, Real.sqrt_div_self, one_div]
  | succ s hs ih =>
    obtain ⟨A, U, hA, hU, hsum⟩ := exists_index_sum_step T hT
    have hc := indexConstant_nonneg s
    refine hsum.trans ?_
    calc
      _ ≤ ∑ a ∈ A, indexConstant s * Real.sqrt D * (1 / (a : ℝ) ^ (s + 1)) := by
        refine sum_le_sum fun a ha => ?_
        have hpos := (hA a ha).1
        refine (mul_le_mul_of_nonneg_left (ih (D / a) (by positivity) (U a) (hU a ha))
          (by unfold indexWeight; positivity)).trans ?_
        rw [indexWeight, Real.sqrt_div hD]
        exact le_of_eq (by field_simp)
      _ ≤ indexConstant s * Real.sqrt D * (∑' n : ℕ, 1 / (n : ℝ) ^ (s + 1)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((index_series hs).1.sum_le_tsum A (fun _ _ => by positivity)) (by positivity)
      _ = _ := by
        rw [mul_right_comm, indexConstant, indexConstant, prod_Icc_succ_top (by omega), mul_assoc 2]

theorem index_sum_le_product (s : ℕ) (hs : 1 ≤ s) (D : ℝ) (hD : 0 ≤ D)
    (T : Finset (Submodule ℤ (Fin s → ℤ)))
    (hT : ∀ L ∈ T, 0 < latticeIndex L ∧ (latticeIndex L : ℝ) ≤ D) :
    (∑ L ∈ T, Real.sqrt (latticeIndex L : ℝ) / (latticeIndex L : ℝ) ^ s) ≤
      2 * (∏ j ∈ Icc 2 s, ∑' n : ℕ, 1 / (n : ℝ) ^ j) * Real.sqrt D :=
  index_sum_le s hs D hD T hT

theorem exists_index_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ), 1 ≤ s → ∀ (D : ℝ), 0 ≤ D →
      ∀ T : Finset (Submodule ℤ (Fin s → ℤ)),
      (∀ L ∈ T, 0 < latticeIndex L ∧ (latticeIndex L : ℝ) ≤ D) →
        (∑ L ∈ T, Real.sqrt (latticeIndex L : ℝ) / (latticeIndex L : ℝ) ^ s) ≤ C * Real.sqrt D := by
  refine ⟨2 * Real.exp 2, by positivity, ?_⟩
  intro s hs D hD T hT
  refine (index_sum_le s hs D hD T hT).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine (indexConstant_le s hs).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_self _ (by positivity)))
    (by norm_num)

end Optimlib.RationalSubspace
