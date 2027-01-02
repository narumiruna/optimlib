module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open Finset Real

structure System (Ω G σ : Type*) [AddCommGroup G] where
  point : Ω ↪ G
  size : G → ℝ
  size_zero : size 0 = 0
  size_add : ∀ x y, size (x + y) ≤ size x + size y
  valid : σ → ℝ → Prop
  shifts : σ → AddSubgroup G

variable {Ω G σ : Type*} [AddCommGroup G] {W K s : ℝ} {a : σ} {U T : Finset Ω}

/-- Tang and Lim, arXiv:2612.27844, (26), (29)–(35). -/
structure Step (P : System Ω G σ) (T : Finset Ω) (a : σ) (W s : ℝ) where
  J : ℕ
  M : ℕ
  w : ℝ
  group : Fin J → Finset Ω
  next : Fin J → σ
  shift : Fin J → Fin M → G
  progress : 0.18 ≤ w
  mass : 2 * W ^ (w / 2) * T.card ≤ M * ∑ j, ((group j).card : ℝ)
  subset : ∀ j, group j ⊆ T
  valid : ∀ j, P.valid (next j) (s + w)
  restrict : ∀ j, P.shifts (next j) ≤ P.shifts a
  allowed : ∀ j l, shift j l ∈ P.shifts a
  short : ∀ j l, P.size (shift j l) ≤ W ^ (0.97 : ℝ)
  recover : ∀ j l j' l' x, x ∈ group j → ∀ y, y ∈ group j' →
    ∀ u ∈ P.shifts (next j), ∀ v ∈ P.shifts (next j'),
      P.size u ≤ W ^ (0.98 : ℝ) → P.size v ≤ W ^ (0.98 : ℝ) →
      P.point x + shift j l + u = P.point y + shift j' l' + v → j = j' ∧ l = l'

def Steps (P : System Ω G σ) (U : Finset Ω) (W K : ℝ) : Prop :=
  ∀ T ⊆ U, T.Nonempty → ∀ a s, P.valid a s → s < K → Nonempty (Step P T a W s)

variable {P : System Ω G σ}

private def Inside (P : System Ω G σ) (T : Finset Ω) (a : σ) (r : ℝ) (V : Finset G) : Prop :=
  ∀ z ∈ V, ∃ x ∈ T, ∃ u ∈ P.shifts a, P.size u ≤ r ∧ z = P.point x + u

open scoped Classical in
private theorem Step.join (h : Step P T a W s) {r : ℝ} (hr : r ≤ W ^ (0.98 : ℝ))
    (V : Fin h.J → Finset G) (hv : ∀ j, Inside P (h.group j) (h.next j) r (V j)) :
    ∃ Z, Inside P T a (r + W ^ (0.97 : ℝ)) Z ∧
      (Z.card : ℝ) = h.M * ∑ j, ((V j).card : ℝ) := by
  let f (b : Fin h.J × Fin h.M) := (V b.1).image (fun z => z + h.shift b.1 b.2)
  refine ⟨univ.biUnion f, ?_, ?_⟩
  · intro z hz
    obtain ⟨⟨j, l⟩, _, hz⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨x, hx, u, hu, hs, rfl⟩ := hv j y hy
    exact ⟨x, h.subset j hx, u + h.shift j l, (P.shifts a).add_mem (h.restrict j hu)
      (h.allowed j l), (P.size_add _ _).trans (add_le_add hs (h.short j l)), add_assoc _ _ _⟩
  · have hd : (↑(univ : Finset (Fin h.J × Fin h.M)) : Set _).PairwiseDisjoint f := by
      rintro ⟨j, l⟩ _ ⟨j', l'⟩ _ hne
      apply disjoint_left.mpr
      intro z hz hz'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨y', hy', he⟩ := mem_image.mp hz'
      obtain ⟨x, hx, u, hu, hs, rfl⟩ := hv j y hy
      obtain ⟨x', hx', v, hv', hs', rfl⟩ := hv j' y' hy'
      apply hne
      have heq := h.recover j l j' l' x hx x' hx' u hu v hv' (hs.trans hr) (hs'.trans hr)
        (by rw [add_right_comm, add_right_comm (P.point x')]; exact he.symm)
      exact Prod.ext heq.1 heq.2
    rw [card_biUnion hd, Fintype.sum_prod_type, Nat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [f, card_image_of_injective _ (add_left_injective _), sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.cast_mul]

private theorem expand (h : Steps P U W K) (hW : 1 < W) (k : ℕ)
    (hk : (k : ℝ) * W ^ (0.97 : ℝ) ≤ W ^ (0.98 : ℝ))
    (hT : T ⊆ U) (ha : P.valid a s) (hs : K ≤ s + 0.18 * k) :
    ∃ V, Inside P T a (k * W ^ (0.97 : ℝ)) V ∧
      (if s < K then 2 else 1) * W ^ ((K - s) / 2) * T.card ≤ (V.card : ℝ) := by
  classical
  have hW₀ := zero_lt_one.trans hW
  induction k generalizing T a s
  all_goals
    by_cases hne : T.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, by simp [Inside], by simp⟩
    by_cases hlt : s < K
    swap
    · refine ⟨T.map P.point, ?_, ?_⟩
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
        exact ⟨x, hx, 0, (P.shifts a).zero_mem, by rw [P.size_zero]; positivity, (add_zero _).symm⟩
      · rw [ite_eq_right hlt, one_mul, card_map]
        exact mul_le_of_le_one_left (Nat.cast_nonneg _)
          (rpow_le_one_of_one_le_of_nonpos hW.le (by linarith))
  · simp at hs; exact (hlt.not_ge hs).elim
  · rename_i k ih
    rw [Nat.cast_succ, add_mul, one_mul] at hk ⊢
    have hk' : (k : ℝ) * W ^ (0.97 : ℝ) ≤ W ^ (0.98 : ℝ) :=
      (le_add_of_nonneg_right (by positivity)).trans hk
    obtain ⟨b⟩ := h T hT hne a s ha hlt
    have hnext : K ≤ s + b.w + 0.18 * k := by
      rw [Nat.cast_succ] at hs
      linarith only [hs, b.progress]
    choose V hv hc using fun j => ih hk' ((b.subset j).trans hT) (b.valid j) hnext
    obtain ⟨Z, hz, hcard⟩ := b.join hk' V hv
    refine ⟨Z, hz, ?_⟩
    have hsum : W ^ ((K - (s + b.w)) / 2) * (∑ j, ((b.group j).card : ℝ)) ≤
        ∑ j, ((V j).card : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => le_trans ?_ (hc j)
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (by split <;> norm_num)) (Nat.cast_nonneg _)
    rw [hcard, ite_eq_left hlt, show (K - s) / 2 = b.w / 2 + (K - (s + b.w)) / 2 by ring,
      rpow_add hW₀, ← mul_assoc, mul_right_comm _ _ (T.card : ℝ)]
    refine (mul_le_mul_of_nonneg_right b.mass (by positivity)).trans ?_
    rw [mul_assoc, mul_comm (∑ j, ((b.group j).card : ℝ))]
    exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)

/-- Tang and Lim, arXiv:2612.27844, §4.3, (40)–(42). -/
theorem Steps.exists_translates (h : Steps P U W K) (hW : 1 < W) (hK : 0 < K)
    (ha : P.valid a 0) {k : ℕ} (hstop : K ≤ 0.18 * k)
    (hk : (k : ℝ) * W ^ (0.97 : ℝ) ≤ W ^ (0.98 : ℝ)) :
    ∃ V : Finset G, 2 * W ^ (K / 2) * U.card ≤ (V.card : ℝ) ∧
      ∀ z ∈ V, ∃ x ∈ U, ∃ u ∈ P.shifts a, P.size u ≤ W ^ (0.98 : ℝ) ∧ z = P.point x + u := by
  obtain ⟨V, hv, hc⟩ := expand h hW k hk (Subset.refl U) ha (by simpa using hstop)
  refine ⟨V, by simpa only [ite_eq_left hK, sub_zero] using hc, ?_⟩
  intro z hz
  obtain ⟨x, hx, u, hu, hs, he⟩ := hv z hz
  exact ⟨x, hx, u, hu, hs.trans hk, he⟩

end Optimlib.TranslationCount
