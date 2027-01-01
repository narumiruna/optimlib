module

public import Optimlib.Analysis.PivotFit

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PivotRecords

open Matrix Finset SchurPivot

variable {n m W : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℝ

variable {t : Active n m} {base : Fin m → Matrix (Fin n) (Fin n) ℝ}
  {u : SymmetricGrid n m W} {z : {i // i ∉ entries t} → Fin W}
  {x r b : Fin m → ℝ} {c H K : Matrix (Fin n) (Fin n) ℝ} {δ w : ℝ}

private theorem draw_sub_known
    (hu : ∀ i : {i // i ∉ entries t}, Function.uncurry u i = z i)
    (i : Fin m) (j k : Fin n) :
    (draw base u i - known t base z i) j k =
      if (i, s(j, k)) ∈ entries t then ((u i s(j, k)).val : ℝ) else 0 := by
  by_cases hp : (i, s(j, k)) ∈ entries t
  · simp [draw, known, hp]
  · have hz : u i s(j, k) = z ⟨(i, s(j, k)), hp⟩ := hu ⟨(i, s(j, k)), hp⟩
    simp [draw, known, hp, hz]

private theorem pencil_sub_apply
    (hu : ∀ i : {i // i ∉ entries t}, Function.uncurry u i = z i)
    (j k : Fin n) :
    (pencil (draw base u) c δ x w - pencil (known t base z) c δ x w) j k =
      ∑ i, if (i, s(j, k)) ∈ entries t then x i * (u i s(j, k)).val else 0 := by
  rw [pencil, pencil, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub,
    ← sum_sub_distrib, Matrix.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, draw_sub_known hu, mul_ite, mul_zero]

private theorem pencil_sub_outside
    (hu : ∀ i : {i // i ∉ entries t}, Function.uncurry u i = z i)
    {j k : Fin n} (hp : s(j, k) ∉ (trailing t).sym2) :
    (pencil (draw base u) c δ x w - pencil (known t base z) c δ x w) j k = 0 := by
  rw [pencil_sub_apply hu]
  exact sum_eq_zero fun _ _ => ite_eq_right fun h => hp (entries_trailing t h)

theorem known_pencil_eq
    (hu : ∀ i : {i // i ∉ entries t}, Function.uncurry u i = z i)
    (c : M) (δ : ℝ) (x : Fin m → ℝ) (w : ℝ) (i : Fin n) (hi : i ∉ trailing t) (j : Fin n) :
    pencil (known t base z) c δ x w i j = pencil (draw base u) c δ x w i j := by
  symm
  apply sub_eq_zero.mp
  exact pencil_sub_outside hu fun h => hi (mk_mem_sym2_iff.mp h).1

private theorem residual_eq_known
    (hu : ∀ i : {i // i ∉ entries t}, Function.uncurry u i = z i)
    (hk : IsPartialInverse (pencil (draw base u) c δ x w) (trailing t) K)
    (j k : Fin n) :
    residual (pencil (draw base u) c δ x w) K j k =
      (pencil (known t base z) c δ x w * graph (pencil (draw base u) c δ x w) K) j k +
        ∑ i, if (i, s(j, k)) ∈ entries t then x i * (u i s(j, k)).val else 0 := by
  let Z := pencil (draw base u) c δ x w
  let P := pencil (known t base z) c δ x w
  have hd : (Z - P) * graph Z K = Z - P := by
    refine Eq.trans ?_ (Matrix.mul_one (Z - P))
    ext l p
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : q ∈ trailing t
    · rw [hk.graph_row hq]
    · have hzero : (Z - P) l q = 0 :=
        pencil_sub_outside hu fun h => hq (mk_mem_sym2_iff.mp h).2
      rw [hzero, zero_mul, zero_mul]
  rw [SchurPivot.residual, ← sub_eq_iff_eq_add', ← Matrix.sub_apply, ← Matrix.sub_mul, hd,
    pencil_sub_apply hu]

private theorem other_entry {i : Fin m} (hi : i ≠ t.val.1) {p : Sym2 (Fin n)} :
    (i, p) ∈ entries t ↔ ∃ a, t.val.2.2.1 = some a ∧ s(a, a) = p := by
  cases ha : t.val.2.2.1 <;> simp [entries, ha, hi, hi.symm]

private theorem trace_sub_known
    (hu : ∀ i : {i // i ∉ entries t}, Function.uncurry u i = z i)
    {i : Fin m} (hi : i ≠ t.val.1) {a : Fin n} (ha : t.val.2.2.1 = some a)
    {G : M} (hG : G a a = 1) :
    (draw base u i * G).trace - (known t base z i * G).trace = (u i s(a, a)).val := by
  have hd : draw base u i - known t base z i = single a a ((u i s(a, a)).val : ℝ) := by
    ext p q
    rw [draw_sub_known hu, single_apply]
    refine if_ctx_congr ?_ (fun h => ?_) (fun _ => rfl)
    · simp [other_entry hi, ha, and_comm]
    · rw [← h.1, ← h.2]
  rw [← trace_sub, ← Matrix.sub_mul, hd, trace_single_mul, smul_eq_mul, hG, mul_one]

private theorem star_error {s : Fin m} {d v L ε : ℝ} {f g : Fin m → ℝ}
    (hs : d = 1 ∨ d = -1) (hf : f s = d * v)
    (hres : |L + ∑ i, f i| ≤ 1 / 8)
    (he : ∀ i, i ≠ s → |g i - f i| ≤ ε) :
    |-d * (L + ∑ i ∈ univ.erase s, g i) - v| ≤ 1 / 8 + ((m - 1 : ℕ) : ℝ) * ε := by
  have hsum : |∑ i ∈ univ.erase s, (g i - f i)| ≤ ((m - 1 : ℕ) : ℝ) * ε := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ _ fun i hi => he i (mem_erase.mp hi).1).trans ?_
    rw [nsmul_eq_mul, card_erase_of_mem (mem_univ s), card_univ, Fintype.card_fin]
  rw [← add_sum_erase _ f (mem_univ s), hf] at hres
  rw [sum_sub_distrib] at hsum
  have h := (abs_add_le _ _).trans (add_le_add hres hsum)
  refine le_trans (le_of_eq ?_) h
  apply abs_eq_abs.mpr
  rcases hs with rfl | rfl
  · right; ring
  · left; ring

noncomputable def predictionBound (t : Active n m) (i : Fin m) : ℝ :=
  if i = t.val.1 then
    1 / 8 + ((m - 1 : ℕ) : ℝ) * (if t.val.2.2.1 = none then 0 else (1 : ℝ) / (8 * m))
  else (1 : ℝ) / (8 * m)

theorem predictionBound_lt (t : Active n m) (i : Fin m) : predictionBound t i < 1 / 2 := by
  have hm : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr i.pos
  rw [predictionBound]
  split
  · have hc : ((m - 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr (Nat.sub_le _ _)
    have hh : (m : ℝ) * (1 / (8 * m)) = 1 / 8 := by
      rw [div_mul_eq_div_div, mul_div_cancel₀ _ (Nat.cast_pos.mpr i.pos).ne']
    split
    · norm_num
    · have := mul_le_mul_of_nonneg_right hc (show 0 ≤ (1 : ℝ) / (8 * m) by positivity)
      linarith
  · exact lt_of_le_of_lt (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8)
      (by linarith)) (by norm_num)

theorem prediction_error
    (hu : ∀ i : {i // i ∉ entries t}, Function.uncurry u i = z i)
    (hs : x t.val.1 = t.sign) (hx : ∀ i, |x i| ≤ 1)
    (hk : IsPartialInverse (pencil (draw base u) c δ x w) (trailing t) K)
    (hsmall : ∀ i j, |residual (pencil (draw base u) c δ x w) K i j| ≤ 1 / 8)
    (hrows : ∀ a, t.val.2.2.1 = some a →
      let T := graph (pencil (draw base u) c δ x w) K
      let G := T * H * Tᵀ
      G a a = 1 ∧ (∀ i, |(draw base u i * G).trace - w * b i| < 1 / (8 * m)) ∧
        ∀ i, r i = w * b i - (known t base z i * G).trace)
    (i : Fin m) (j k : Fin n) (hp : (i, s(j, k)) ∈ entries t) :
    |prediction t x r (pencil (known t base z) c δ x w *
      graph (pencil (draw base u) c δ x w) K) i j k - (u i s(j, k)).val| ≤ predictionBound t i := by
  have hother (l : Fin m) (hl : l ≠ t.val.1) (h : (l, s(j, k)) ∈ entries t) :
      |r l - (u l s(j, k)).val| < 1 / (8 * m) := by
    obtain ⟨a, ha, hjk⟩ := (other_entry hl).mp h
    obtain ⟨hG, he, hr⟩ := hrows a ha
    rw [← hjk, hr l, ← trace_sub_known hu hl ha hG, sub_sub_sub_cancel_right, abs_sub_comm]
    exact he l
  by_cases hi : i = t.val.1
  · subst i
    have hres := hsmall j k
    rw [residual_eq_known hu hk] at hres
    rw [prediction, predictionBound, ite_eq_left rfl, ite_eq_left rfl]
    refine star_error t.sign_cases ?_ hres ?_
    · rw [ite_eq_left hp, hs]
    · intro l hl
      by_cases h : (l, s(j, k)) ∈ entries t
      · obtain ⟨a, ha, _⟩ := (other_entry hl).mp h
        rw [ha, ite_eq_right (by simp : some a ≠ none),
          ite_eq_left h, ite_eq_left h, ← mul_sub, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hx l)).trans (hother l hl h).le
      · rw [ite_eq_right h, ite_eq_right h, sub_self, abs_zero]
        split <;> positivity
  · rw [prediction, predictionBound, ite_eq_right hi, ite_eq_right hi]
    exact (hother i hi hp).le

end Optimlib.PivotRecords
