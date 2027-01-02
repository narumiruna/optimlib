module

public import Optimlib.Cone.PositiveSemidefinite.DenseInput
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators

noncomputable section

namespace Optimlib.DenseSDP

variable {n m r ℓ : ℕ}

def entryWeight (r : ℕ) (z : ℚ) : ℝ :=
  if (2 : ℝ) ^ r < |(z : ℝ)| then Real.logb (2 ^ r) |(z : ℝ)| else 0

theorem entryWeight_eq_zero_or_one_lt (hr : 0 < r) (z : ℚ) :
    entryWeight r z = 0 ∨ 1 < entryWeight r z := by
  have hR : 1 < (2 : ℝ) ^ r := one_lt_pow₀ (by norm_num) hr.ne'
  unfold entryWeight
  split
  · rename_i hz
    right
    rw [← Real.logb_self_eq_one hR]
    exact Real.logb_lt_logb hR (by positivity) hz
  · exact Or.inl rfl

theorem entryWeight_nonneg (hr : 0 < r) (z : ℚ) : 0 ≤ entryWeight r z := by
  rcases entryWeight_eq_zero_or_one_lt hr z with h | h
  · exact h.ge
  · exact zero_le_one.trans h.le

theorem entryWeight_le_numBits_div (hr : 0 < r) (z : ℚ) :
    entryWeight r z ≤ (z.num.natAbs.size : ℝ) / r := by
  unfold entryWeight
  split
  · rename_i hz
    have hR : 1 < (2 : ℝ) ^ r := one_lt_pow₀ (by norm_num) hr.ne'
    rw [Real.logb_le_iff_le_rpow hR (lt_trans (by positivity) hz),
      ← Real.rpow_natCast_mul (by norm_num), mul_div_cancel₀ _ (by positivity), Real.rpow_natCast,
      Rat.cast_def, abs_div, Nat.abs_cast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    refine (div_le_self (by positivity) (by exact_mod_cast z.den_pos : 1 ≤ (z.den : ℝ))).trans ?_
    exact_mod_cast (Nat.lt_size_self z.num.natAbs).le
  · positivity

theorem abs_le_of_entryWeight_le (hr : 0 < r) {g : ℝ} (hg : 0 ≤ g) {z : ℚ}
    (hw : entryWeight r z ≤ g) : |(z : ℝ)| ≤ ((2 : ℝ) ^ r) ^ (g + 1) := by
  have hR : 1 < (2 : ℝ) ^ r := one_lt_pow₀ (by norm_num) hr.ne'
  unfold entryWeight at hw
  split at hw
  · rename_i hz
    exact (Real.logb_le_iff_le_rpow hR (lt_trans (by positivity) hz)).mp
      (hw.trans (le_add_of_nonneg_right zero_le_one))
  · rename_i hz
    refine (le_of_not_gt hz).trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR.le
      (show 1 ≤ g + 1 from le_add_of_nonneg_left hg)

variable (P : DenseSDP n m)

theorem sum_entryWeight_le_sum_numBits_div (hr : 0 < r) :
    (∑ i, ∑ j, ∑ k, entryWeight r (P.A i j k)) ≤
      ((∑ i, ∑ j, ∑ k, (P.A i j k).num.natAbs.size : ℕ) : ℝ) / r := by
  simp only [Nat.cast_sum, sum_div]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
    entryWeight_le_numBits_div hr _

theorem sum_entryWeight_le (hr : 0 < r) (ℓ : ℕ) :
    (∑ i, ∑ j, ∑ k, entryWeight r (P.A i j k)) ≤ (P.inputBits .full ℓ : ℝ) / r := by
  refine (P.sum_entryWeight_le_sum_numBits_div hr).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _))
  refine le_trans ?_ (P.denseBits_le .full ℓ)
  refine le_trans ?_ (show ∑ i, matrixBits (P.A i) ≤ P.denseBits from Nat.le_add_left _ _)
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => by
    unfold rationalBits
    omega

theorem sum_upper_entryWeight_le (hr : 0 < r) (ℓ : ℕ) :
    (∑ i, ∑ j, ∑ k with j ≤ k, entryWeight r (P.A i j k)) ≤ (P.inputBits .full ℓ : ℝ) / r := by
  refine le_trans ?_ (P.sum_entryWeight_le hr ℓ)
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    sum_le_univ_sum_of_nonneg fun k => entryWeight_nonneg hr _

variable [NeZero n]

def matrixWeight (r : ℕ) (i : Fin m) : ℝ :=
  univ.sup' univ_nonempty fun jk : Fin n × Fin n => entryWeight r (P.A i jk.1 jk.2)

def largeMatrixCount (r : ℕ) (g : ℝ) : ℕ := #{i | g < P.matrixWeight r i}

theorem entryWeight_le_matrixWeight (r : ℕ) (i : Fin m) (j k : Fin n) :
    entryWeight r (P.A i j k) ≤ P.matrixWeight r i :=
  le_sup' (fun jk : Fin n × Fin n => entryWeight r (P.A i jk.1 jk.2)) (mem_univ (j, k))

theorem matrixWeight_eq_of_max (hr : 0 < r) {i : Fin m} {j k : Fin n}
    (h : ∀ a b, |(P.A i a b : ℝ)| ≤ |(P.A i j k : ℝ)|) :
    P.matrixWeight r i = entryWeight r (P.A i j k) := by
  refine le_antisymm (sup'_le _ _ ?_) (P.entryWeight_le_matrixWeight r i j k)
  rintro ⟨a, b⟩ _
  by_cases ha : (2 : ℝ) ^ r < |(P.A i a b : ℝ)|
  · simp only [entryWeight, ite_eq_left ha, ite_eq_left (ha.trans_le (h a b))]
    exact Real.logb_le_logb_of_le (one_lt_pow₀ (by norm_num) hr.ne')
      (lt_trans (by positivity) ha) (h a b)
  · simpa only [entryWeight, ite_eq_right ha] using entryWeight_nonneg hr (P.A i j k)

theorem exists_upper_matrixWeight (r : ℕ) (i : Fin m) :
    ∃ j k, j ≤ k ∧ P.matrixWeight r i = entryWeight r (P.A i j k) := by
  obtain ⟨⟨j, k⟩, _, h⟩ := exists_mem_eq_sup' univ_nonempty
    (fun jk : Fin n × Fin n => entryWeight r (P.A i jk.1 jk.2))
  rcases le_total j k with hjk | hkj
  · exact ⟨j, k, hjk, h⟩
  · exact ⟨k, j, hkj, by rw [(P.symm i).apply j k]; exact h⟩

theorem matrixWeight_nonneg (hr : 0 < r) (i : Fin m) : 0 ≤ P.matrixWeight r i :=
  (entryWeight_nonneg hr _).trans (P.entryWeight_le_matrixWeight r i 0 0)

theorem matrixWeight_eq_zero_or_one_lt (hr : 0 < r) (i : Fin m) :
    P.matrixWeight r i = 0 ∨ 1 < P.matrixWeight r i := by
  obtain ⟨j, k, _, h⟩ := P.exists_upper_matrixWeight r i
  rw [h]
  exact entryWeight_eq_zero_or_one_lt hr _

theorem abs_le_of_matrixWeight_le (hr : 0 < r) {g : ℝ} (hg : 0 ≤ g) {i : Fin m}
    (hw : P.matrixWeight r i ≤ g) (j k : Fin n) :
    |(P.A i j k : ℝ)| ≤ ((2 : ℝ) ^ r) ^ (g + 1) :=
  abs_le_of_entryWeight_le hr hg ((P.entryWeight_le_matrixWeight r i j k).trans hw)

theorem sum_matrixWeight_le_sum_upper (hr : 0 < r) :
    (∑ i, P.matrixWeight r i) ≤ ∑ i, ∑ j, ∑ k with j ≤ k, entryWeight r (P.A i j k) := by
  refine sum_le_sum fun i _ => ?_
  obtain ⟨j, k, hjk, h⟩ := P.exists_upper_matrixWeight r i
  rw [h]
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => entryWeight_nonneg hr _)
    (mem_univ j))
  exact single_le_sum (fun _ _ => entryWeight_nonneg hr _) (mem_filter.mpr ⟨mem_univ k, hjk⟩)

theorem sum_matrixWeight_le (hr : 0 < r) (ℓ : ℕ) :
    (∑ i, P.matrixWeight r i) ≤ (P.inputBits .full ℓ : ℝ) / r :=
  (P.sum_matrixWeight_le_sum_upper hr).trans (P.sum_upper_entryWeight_le hr ℓ)

theorem sum_matrixWeight_le_of_scale {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hscale : t * (P.inputBits .full ℓ : ℝ) / a ≤ (r : ℝ)) :
    (∑ i, P.matrixWeight r i) ≤ a / t := by
  have hN := P.inputBits_pos .full ℓ
  have hr : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hscale
  refine (P.sum_matrixWeight_le (Nat.cast_pos.mp hr) ℓ).trans ((div_le_div_iff₀ hr ht).mpr ?_)
  rw [mul_comm, mul_comm a]
  exact (div_le_iff₀ ha).mp hscale

theorem sum_matrixWeight_le_of_ceil (ℓ : ℕ) {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    (∑ i, P.matrixWeight (3 * ⌈C * (P.inputBits .full ℓ : ℝ) / a⌉₊) i) ≤ a / (3 * C) := by
  refine P.sum_matrixWeight_le_of_scale (ℓ := ℓ) ha (by positivity) ?_
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)

theorem largeMatrixCount_mul_max_le_sum_matrixWeight (hr : 0 < r) {g : ℝ} (hg : 0 ≤ g) :
    (P.largeMatrixCount r g : ℝ) * max 1 g ≤ ∑ i, P.matrixWeight r i := by
  rw [largeMatrixCount, ← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ (P.matrixWeight r) _ ?_).trans
    (sum_le_univ_sum_of_nonneg (P.matrixWeight_nonneg hr))
  intro i hi
  have h := (mem_filter.mp hi).2
  exact max_le ((P.matrixWeight_eq_zero_or_one_lt hr i).resolve_left (hg.trans_lt h).ne').le h.le

theorem largeMatrixCount_zero_le_sum_matrixWeight (hr : 0 < r) :
    (P.largeMatrixCount r 0 : ℝ) ≤ ∑ i, P.matrixWeight r i := by
  simpa using P.largeMatrixCount_mul_max_le_sum_matrixWeight hr (g := 0) le_rfl

theorem largeMatrixCount_zero_le (hr : 0 < r) (ℓ : ℕ) :
    (P.largeMatrixCount r 0 : ℝ) ≤ (P.inputBits .full ℓ : ℝ) / r :=
  (P.largeMatrixCount_zero_le_sum_matrixWeight hr).trans (P.sum_matrixWeight_le hr ℓ)

theorem largeMatrixCount_le (hr : 0 < r) (ℓ : ℕ) {g : ℝ} (hg : 0 < g) :
    (P.largeMatrixCount r g : ℝ) ≤ (P.inputBits .full ℓ : ℝ) / (r * g) := by
  rw [div_mul_eq_div_div, le_div_iff₀ hg]
  exact (mul_le_mul_of_nonneg_left (le_max_right 1 g) (Nat.cast_nonneg _)).trans
    ((P.largeMatrixCount_mul_max_le_sum_matrixWeight hr hg.le).trans (P.sum_matrixWeight_le hr ℓ))

theorem largeMatrixCount_mul_le_of_scale [NeZero m] {r₀ L : ℕ} {C H : ℝ}
    (hC : 0 < C) (hH : 0 < H) (hL : 0 < L)
    (hscale : 3 * C * (P.inputBits .full ℓ : ℝ) * H / m ≤ (r₀ : ℝ)) :
    (P.largeMatrixCount (r₀ * L) 0 : ℝ) ≤ m / (3 * C * H * L) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hN := P.inputBits_pos .full ℓ
  have hr : (0 : ℝ) < r₀ := lt_of_lt_of_le (by positivity) hscale
  refine (P.largeMatrixCount_zero_le (Nat.mul_pos (Nat.cast_pos.mp hr) hL) ℓ).trans ?_
  rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (3 * C * (P.inputBits .full ℓ : ℝ) * H) * L := by ring
    _ ≤ (r₀ * (m : ℝ)) * L := mul_le_mul_of_nonneg_right ((div_le_iff₀ hm).mp hscale)
      (Nat.cast_nonneg _)
    _ = _ := by ring

end Optimlib.DenseSDP
