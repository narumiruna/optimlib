module

public import Optimlib.Analysis.RowFactors
public import Optimlib.Analysis.RowSampling
public import Optimlib.Analysis.RowTest
import Optimlib.Analysis.RowOccurrences

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.AuxiliaryRows.RowTest

open Finset
open scoped Classical BigOperators

variable {Ω Θ α : Type} [Fintype Ω] [Nonempty Ω] [Fintype α]
  {M L i K : ℕ} {p : ℕ → ℝ} {h : α → ℕ} {r : RowTest Ω Θ}

private theorem expect_off [DecidableEq α] (s : Finset α) (R : α → Ω → Prop) :
    (𝔼 x : α → Ω, if ∀ a ∉ s, R a (x a) then (1 : ℝ) else 0) =
      ∏ a ∈ sᶜ, (𝔼 b, if R a b then (1 : ℝ) else 0) := by
  refine (expect_all (fun a b => a ∉ s → R a b)).trans ?_
  rw [show sᶜ = univ.filter (· ∈ sᶜ) by ext; simp, prod_filter]
  apply prod_congr rfl
  intro a _
  by_cases ha : a ∈ s <;> simp [ha, expect_const univ_nonempty]

def Joint (r : RowTest Ω Θ) (M : ℕ) (p : ℕ → ℝ) (i : ℕ) (h : α → ℕ)
    (x : α → Ω) (y : ↥(occurrences M p i) → Ω) : Prop :=
  ∃ θ, (∀ a, r.upper i (h a) θ (x a)) ∧ ∀ b, r.lower i b.val.1 θ (y b)

structure Cover (r : RowTest Ω Θ) (M : ℕ) (p : ℕ → ℝ) (i D K : ℕ) (h : α → ℕ) where
  candidates : ∀ (s : Finset α) (t : Finset ↥(occurrences M p i)), ((↥s ⊕ ↥t) → Ω) → Finset Θ
  size : ∀ s t z, (candidates s t z).card ≤ K
  selected : ∀ s t z, ∀ θ ∈ candidates s t z, ∀ a,
    r.upper (i - 1) (transfer h s t a) θ (z a)
  covers : ∀ x y, r.Joint M p i h x y → ∃ s t, s.card + t.card ≤ D ∧
    ∃ θ ∈ candidates s t (restrictPair s t x y),
      (∀ a ∉ s, r.upper i (h a) θ (x a)) ∧ ∀ a ∉ t, r.lower i a.val.1 θ (y a)

omit [Nonempty Ω] [Fintype α] in
theorem value_le_joint (r : RowTest Ω Θ) (M : ℕ) (p : ℕ → ℝ) (i : ℕ) (h : α → ℕ) (x : α → Ω) :
    r.value M p i h x ≤ 𝔼 y, if r.Joint M p i h x y then (1 : ℝ) else 0 := by
  refine value_le (expect_nonneg fun _ _ => by split <;> simp) fun θ hθ => ?_
  have he : (𝔼 y : ↥(occurrences M p i) → Ω, if ∀ a, r.lower i a.val.1 θ (y a) then
      (1 : ℝ) else 0) = r.mass M p i θ := by
    refine (expect_all (fun a : ↥(occurrences M p i) => r.lower i a.val.1 θ)).trans ?_
    rw [prod_coe_sort (occurrences M p i) (fun a => 𝔼 b, if r.lower i a.1 θ b then (1 : ℝ) else 0),
      occurrences, prod_sigma]
    unfold mass failure
    refine prod_congr rfl fun j _ => ?_
    change (∏ _a ∈ range (count M p i j), 𝔼 b, if r.lower i j θ b then (1 : ℝ) else 0) = _
    rw [prod_const, card_range, sub_sub_cancel]
  rw [← he]
  apply expect_le_expect
  intro y _
  split
  · rename_i hy
    exact (ite_eq_left (show r.Joint M p i h x y from ⟨θ, hθ, hy⟩)).ge
  · split <;> simp

variable {D : ℕ}

private def passed (r : RowTest Ω Θ) (h : α → ℕ) (s : Finset α)
    (t : Finset ↥(occurrences M p i)) (θ : Θ) (x : α → Ω) (y : ↥(occurrences M p i) → Ω) : ℝ :=
  (if ∀ a ∉ s, r.upper i (h a) θ (x a) then (1 : ℝ) else 0) *
  (if ∀ a ∉ t, r.lower i a.val.1 θ (y a) then (1 : ℝ) else 0)

private def score (c : r.Cover M p i D K h) (s : Finset α) (t : Finset ↥(occurrences M p i))
    (x : α → Ω) (y : ↥(occurrences M p i) → Ω) : ℝ :=
  if s.card + t.card ≤ D then
    ∑ θ ∈ c.candidates s t (restrictPair s t x y), passed r h s t θ x y
  else 0

omit [Fintype Ω] [Nonempty Ω] in
private theorem passed_nonneg (s : Finset α) (t : Finset ↥(occurrences M p i))
    (θ : Θ) (x : α → Ω) (y : ↥(occurrences M p i) → Ω) : 0 ≤ passed r h s t θ x y := by
  unfold passed
  split_ifs <;> simp

omit [Fintype Ω] [Nonempty Ω] in
private theorem score_nonneg (c : r.Cover M p i D K h) (s : Finset α)
    (t : Finset ↥(occurrences M p i)) (x : α → Ω) (y : ↥(occurrences M p i) → Ω) :
    0 ≤ score c s t x y := by
  unfold score
  split
  · exact sum_nonneg fun _ _ => passed_nonneg ..
  · exact le_rfl

omit [Fintype Ω] [Nonempty Ω] in
private theorem joint_le_score (c : r.Cover M p i D K h) (x : α → Ω)
    (y : ↥(occurrences M p i) → Ω) :
    (if r.Joint M p i h x y then (1 : ℝ) else 0) ≤ ∑ s, ∑ t, score c s t x y := by
  split
  · rename_i hj
    obtain ⟨s, t, hd, θ, hθ, hx, hy⟩ := c.covers x y hj
    refine le_trans ?_ (single_le_sum (f := fun s => ∑ t, score c s t x y)
      (fun _ _ => sum_nonneg fun _ _ => score_nonneg ..) (mem_univ s))
    refine le_trans ?_ (single_le_sum (f := fun t => score c s t x y)
      (fun _ _ => score_nonneg ..) (mem_univ t))
    rw [score, ite_eq_left hd]
    refine le_trans ?_ (single_le_sum (f := fun θ => passed r h s t θ x y)
      (fun _ _ => passed_nonneg ..) hθ)
    rw [passed, ite_eq_left hx, ite_eq_left hy, one_mul]
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => score_nonneg ..

private theorem passed_le (hM : 1 ≤ M) (hp : Schedule L p) (hr : r.Valid L p)
    (hi : i ∈ Icc 1 L) (hh : ∀ a, h a ∈ Icc 1 i) (hα : Fintype.card α ≤ M)
    (s : Finset α) (t : Finset ↥(occurrences M p i)) (ht : t.card ≤ M)
    {z : (↥s ⊕ ↥t) → Ω} {θ : Θ} (hz : ∀ a, r.upper (i - 1) (transfer h s t a) θ (z a)) :
    (𝔼 x, 𝔼 y, passed r h s t θ x y) ≤
      (∏ a ∈ sᶜ, (p (h a) * weight (i - h a))) * r.value M p (i - 1) (transfer h s t) z := by
  have hpos (a : α) : 0 < p (h a) := hp.pos _ (mem_Icc.mpr
    ⟨(mem_Icc.mp (hh a)).1, (mem_Icc.mp (hh a)).2.trans (mem_Icc.mp hi).2⟩)
  simp only [passed, ← mul_expect, ← expect_mul]
  rw [expect_off s (fun a => r.upper i (h a) θ), expect_off t (fun a => r.lower i a.val.1 θ)]
  have hf (j : ℕ) : (𝔼 a, if r.lower i j θ a then (1 : ℝ) else 0) = 1 - r.failure i j θ := by
    simp [failure]
  simp_rw [hf]
  refine le_trans (mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => by split <;> simp)
      (fun a _ => hr.pass i hi _ (hh a) θ))
    (prod_nonneg fun a _ => sub_nonneg.mpr (r.failure_bounds i _ θ).2)) ?_
  refine (weighted_occurrences hM hp (mem_Icc.mp hi).2 h hh hα s t ht
    (b := fun j => r.failure i j θ) (fun j _ => r.failure_bounds i j θ)).trans ?_
  exact mul_le_mul_of_nonneg_left ((hr.previous_mass hi θ).trans (mass_le_value hz))
    (prod_nonneg fun a _ => mul_nonneg (hpos a).le (zero_le_one.trans (one_le_weight _)))

private theorem score_le (hM : 1 ≤ M) (hp : Schedule L p) (hr : r.Valid L p)
    (hi : i ∈ Icc 1 L) (hh : ∀ a, h a ∈ Icc 1 i) (hα : Fintype.card α ≤ M)
    (c : r.Cover M p i D K h) (s : Finset α) (t : Finset ↥(occurrences M p i)) (ht : t.card ≤ M) :
    (𝔼 x, 𝔼 y, score c s t x y) ≤ (K : ℝ) * (∏ a ∈ sᶜ, (p (h a) * weight (i - h a))) *
      𝔼 z, r.value M p (i - 1) (transfer h s t) z := by
  rw [mul_expect]
  refine expect_selected s t (score c s t) (fun z => (K : ℝ) *
    (∏ a ∈ sᶜ, (p (h a) * weight (i - h a))) * r.value M p (i - 1) (transfer h s t) z) ?_
  intro z
  have hpos : 0 ≤ ∏ a ∈ sᶜ, (p (h a) * weight (i - h a)) :=
    prod_nonneg fun a _ => mul_nonneg (hp.pos _ (mem_Icc.mpr
      ⟨(mem_Icc.mp (hh a)).1, (mem_Icc.mp (hh a)).2.trans (mem_Icc.mp hi).2⟩)).le
      (zero_le_one.trans (one_le_weight _))
  refine le_trans (b := 𝔼 x, 𝔼 y, ∑ θ ∈ c.candidates s t z, passed r h s t θ x y) ?_ ?_
  · refine expect_le_expect fun x _ => expect_le_expect fun y _ => ?_
    unfold score
    split
    · have he : restrictPair s t (fun a => if ha : a ∈ s then z (.inl ⟨a, ha⟩) else x a)
          (fun a => if ha : a ∈ t then z (.inr ⟨a, ha⟩) else y a) = z := by
        funext a
        rcases a with a | a <;> simp [restrictPair]
      rw [he]
      apply sum_le_sum
      intro θ _
      have heq {ι : Type} [DecidableEq ι] (S : Finset ι) (w : ι → Ω) (v : ↥S → Ω) (R : ι → Ω → Prop) :
          (∀ a ∉ S, R a (if ha : a ∈ S then v ⟨a, ha⟩ else w a)) ↔ ∀ a ∉ S, R a (w a) := by
        exact forall_congr' fun a => forall_congr' fun ha => by rw [dite_eq_right ha]
      simp only [passed, heq s x (fun a => z (.inl a)) (fun a => r.upper i (h a) θ),
        heq t y (fun a => z (.inr a)) (fun a => r.lower i a.val.1 θ), le_refl]
    · exact sum_nonneg fun _ _ => passed_nonneg ..
  · simp only [expect_sum_comm]
    rw [mul_assoc]
    have hs := sum_le_card_nsmul (c.candidates s t z) (fun θ => 𝔼 x, 𝔼 y, passed r h s t θ x y)
      _ (fun θ hθ => passed_le hM hp hr hi hh hα s t ht (c.selected s t z θ hθ))
    rw [nsmul_eq_mul] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (c.size s t z))
      (mul_nonneg hpos (value_nonneg ..)))

theorem Cover.expect_le (hM : 1 ≤ M) (hp : Schedule L p) (hr : r.Valid L p)
    (hi : i ∈ Icc 1 L) (hh : ∀ a, h a ∈ Icc 1 i) (hα : Fintype.card α ≤ M)
    (c : r.Cover M p i D K h) (hD : D ≤ M) :
    (𝔼 x, r.value M p i h x) ≤ ∑ s : Finset α, ∑ t : Finset ↥(occurrences M p i),
      if s.card + t.card ≤ D then
        (K : ℝ) * (∏ a ∈ sᶜ, (p (h a) * weight (i - h a))) *
          𝔼 z, r.value M p (i - 1) (transfer h s t) z
      else 0 := by
  refine le_trans (b := 𝔼 x, 𝔼 y, ∑ s, ∑ t, score c s t x y) (expect_le_expect fun x _ =>
    (r.value_le_joint M p i h x).trans (expect_le_expect fun y _ => joint_le_score c x y)) ?_
  simp only [expect_sum_comm]
  refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
  split
  · rename_i ht
    exact score_le hM hp hr hi hh hα c s t (by omega)
  · rename_i ht
    simp [score, ht]

end Optimlib.AuxiliaryRows.RowTest
