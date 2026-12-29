/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Kuhn
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Permutation model of a Kuhn cell

Starting at any vertex, the numbers of steps to the other vertices give distinct
ranks. Starting at the least vertex recovers the usual permutation of the free
coordinates. All intermediate vertices, not just the endpoints, must be legal.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib.Kuhn

open Finset

variable {d m : ℕ} {p q r : Vertex d} {s : Finset (Vertex d)}

/-- Position relative to `p` in the cyclic order of vertices. -/
def rank (p q : Vertex d) : ℕ := (chart p q).card

theorem rank_lt (p q : Vertex d) : rank p q < d + 1 := by
  simpa only [rank, Fintype.card_fin] using (card_lt_iff_ne_univ _).mpr (chart_ne_univ p q)

theorem Piece.recover (hs : Piece m s) (hp : p ∈ s) (hq : q ∈ s) : step p (chart p q) = q :=
  (hs.near _ hp _ hq).step_chart (hs.valid _ hp).1 (hs.valid _ hq).1

theorem Piece.nested (hs : Piece m s) (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s) :
    chart p q ⊆ chart p r ∨ chart p r ⊆ chart p q := by
  rw [← near_step_iff p, hs.recover hp hq, hs.recover hp hr]
  exact hs.near _ hq _ hr

theorem Piece.chart_subset (hs : Piece m s) (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s)
    (h : rank p q ≤ rank p r) : chart p q ⊆ chart p r := by
  rcases hs.nested hp hq hr with hqr | hrq
  · exact hqr
  · exact (eq_of_subset_of_card_le hrq h).symm.subset

theorem Piece.rank_inj (hs : Piece m s) (hp : p ∈ s) : Set.InjOn (rank p) s := by
  intro q hq r hr he
  have heq := eq_of_subset_of_card_le (hs.chart_subset hp hq hr he.le) he.ge
  rw [← hs.recover hp hq, heq, hs.recover hp hr]

/-- Every cyclic position occurs exactly once in a full cell. -/
theorem ranks_of_mem_cells (hs : s ∈ cells d m) (hp : p ∈ s) :
    s.image (rank p) = range (d + 1) := by
  obtain ⟨h, hc⟩ := mem_pieces.mp hs
  apply eq_of_subset_of_card_le (image_subset_iff.mpr fun q _ => mem_range.mpr (rank_lt p q))
  rw [card_image_iff.mpr (h.rank_inj hp), hc, card_range]

/-- At step `k`, increment the free coordinate specified by `σ k`. -/
def Walk (v : Fin (d + 1) → Vertex d) (σ : Equiv.Perm (Fin d)) : Prop :=
  ∀ (k : Fin d) i, v k.succ i = v k.castSucc i + if i = (σ k).succ then 1 else 0

private theorem exists_first (hs : Piece m s) (hne : s.Nonempty) :
    ∃ p ∈ s, ∀ q ∈ s, 0 ∉ chart p q := by
  obtain ⟨p, hp, hmin⟩ := s.exists_min_image (fun x => ∑ i, x i) hne
  refine ⟨p, hp, fun q hq h => ?_⟩
  obtain ⟨j, hj⟩ := mem_chart.mp h
  have hp0 := (hs.valid _ hp).1
  have hq0 := (hs.valid _ hq).1
  have hlt : q j < p j := by omega
  rcases (hs.near _ hp _ hq).ordered hp0 hq0 with he | he
  · exact hlt.not_ge (he j).1
  · exact (hmin q hq).not_gt (sum_lt_sum (fun i _ => (he i).1) ⟨j, mem_univ _, hlt⟩)

private theorem exists_walk (hs : s ∈ cells d m) :
    ∃ (v : Fin (d + 1) → Vertex d) (σ : Equiv.Perm (Fin d)),
      s = univ.image v ∧ (∀ k, Valid m (v k)) ∧ Walk v σ := by
  obtain ⟨h, hc⟩ := mem_pieces.mp hs
  obtain ⟨a, ha, ha0⟩ := exists_first h (card_pos.mp (by omega))
  have hex (k : Fin (d + 1)) : ∃ x ∈ s, rank a x = k.val := by
    rw [← mem_image, ranks_of_mem_cells hs ha]
    exact mem_range.mpr k.isLt
  choose v hv hr using hex
  let A (k) := chart a (v k)
  have hn {j k} (hjk : j ≤ k) : A j ⊆ A k :=
    h.chart_subset ha (hv j) (hv k) (by rw [hr, hr]; exact hjk)
  have hu (k : Fin d) : ∃ j : Fin d, A k.succ \ A k.castSucc = {j.succ} := by
    have hcard : (A k.succ \ A k.castSucc).card = 1 := by
      rw [card_sdiff_of_subset (hn (Fin.castSucc_le_succ k))]
      change rank a (v k.succ) - rank a (v k.castSucc) = 1
      rw [hr, hr, Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel_left]
    obtain ⟨i, hi⟩ := card_eq_one.mp hcard
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact ha0 _ (hv k.succ) (mem_sdiff.mp (hi.symm ▸ mem_singleton_self _)).1
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
    exact ⟨j, hi⟩
  choose τ hτ using hu
  have hτmem (k) : (τ k).succ ∈ A k.succ ∧ (τ k).succ ∉ A k.castSucc :=
    mem_sdiff.mp (by rw [hτ]; exact mem_singleton_self _)
  have hne {j k} (hjk : j < k) : τ j ≠ τ k := by
    intro he
    have hjk' : j.succ ≤ k.castSucc := hjk
    exact (hτmem k).2 (he ▸ hn hjk' (hτmem j).1)
  have hinj : Function.Injective τ := by
    intro j k he
    exact le_antisymm (le_of_not_gt fun hgt => hne hgt he.symm)
      (le_of_not_gt fun hgt => hne hgt he)
  refine ⟨v, Equiv.ofBijective τ hinj.bijective_of_finite, ?_, fun k => h.valid _ (hv k), ?_⟩
  · ext x
    rw [mem_image]
    refine ⟨fun hx => ?_, ?_⟩
    · let k : Fin (d + 1) := ⟨rank a x, rank_lt a x⟩
      exact ⟨k, mem_univ _, h.rank_inj ha (hv k) hx (hr k)⟩
    · rintro ⟨k, _, rfl⟩
      exact hv k
  · intro k i
    change v k.succ i = v k.castSucc i + if i = (τ k).succ then 1 else 0
    have hv' (l) : v l i = a i + bit (A l) i := by
      have he := congrFun (h.recover ha (hv l)) i
      simpa only [step, bit, ite_eq_right (ha0 _ (hv l)), sub_zero] using he.symm
    rw [hv', hv', bit, bit]
    have hi : i ∈ A k.succ ↔ i = (τ k).succ ∨ i ∈ A k.castSucc := by
      rw [← sdiff_union_of_subset (hn (Fin.castSucc_le_succ k)), hτ, mem_union, mem_singleton]
    by_cases he : i = (τ k).succ
    · subst i
      rw [ite_eq_left (hτmem k).1, ite_eq_right (hτmem k).2, ite_eq_left rfl, add_zero]
    · simp [hi, he]

variable {v : Fin (d + 1) → Vertex d} {σ : Equiv.Perm (Fin d)}

/-- A coordinate changes once, at its place in the permutation. -/
theorem Walk.value (hw : Walk v σ) (k : Fin (d + 1)) (j : Fin d) :
    v k (σ j).succ = v 0 (σ j).succ + if j.val < k.val then 1 else 0 := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [hw, ih]
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.succ_inj, EmbeddingLike.apply_eq_iff_eq]
    split_ifs <;> omega

private theorem Walk.mem_cells (hw : Walk v σ) (hv : ∀ i, Valid m (v i)) :
    univ.image v ∈ cells d m := by
  have hle {j k} (h : j ≤ k) (i) : v j i ≤ v k i ∧ v k i ≤ v j i + 1 := by
    cases i using Fin.cases with
    | zero => simp [(hv j).1, (hv k).1]
    | succ i =>
      obtain ⟨l, rfl⟩ := σ.surjective i
      rw [hw.value j, hw.value k]
      split_ifs <;> omega
  have hne {j k} (h : j < k) : v j ≠ v k := by
    intro he
    let l : Fin d := ⟨j.val, by omega⟩
    have eq := congrFun he (σ l).succ
    rw [hw.value j, hw.value k, ite_eq_left (show l.val < k.val from h),
      ite_eq_right (show ¬ l.val < j.val from lt_irrefl _)] at eq
    omega
  have hinj : Function.Injective v := by
    intro j k he
    exact le_antisymm (le_of_not_gt fun hgt => hne hgt he.symm)
      (le_of_not_gt fun hgt => hne hgt he)
  refine mem_pieces.mpr ⟨⟨?_, ?_⟩, by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hv i
  · intro x hx y hy i l
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    obtain ⟨k, _, rfl⟩ := mem_image.mp hy
    rcases le_total j k with h | h <;> have := hle h i <;> have := hle h l <;> omega

/-- The finite-set model consists exactly of the legal permutation walks. -/
theorem mem_cells_iff : s ∈ cells d m ↔
    ∃ (v : Fin (d + 1) → Vertex d) (σ : Equiv.Perm (Fin d)),
      s = univ.image v ∧ (∀ k, Valid m (v k)) ∧ Walk v σ := by
  refine ⟨exists_walk, ?_⟩
  rintro ⟨v, σ, rfl, hv, hw⟩
  exact hw.mem_cells hv

theorem rotate_ne (hd : 0 < d) (i : Fin (d + 1)) : finRotate _ i ≠ i := by
  intro he
  have hv := coe_finRotate i
  rw [he] at hv
  split_ifs at hv with h
  · rw [h, Fin.val_last] at hv
    omega
  · omega

/-- In positive dimension a full cell is never confined to the boundary. -/
theorem not_boundary_of_mem_cells (hd : 0 < d) (hs : s ∈ cells d m) : ¬ Boundary m s := by
  obtain ⟨v, σ, rfl, _, hw⟩ := mem_cells_iff.mp hs
  rintro ⟨i, hi⟩
  have hz (k) := hi (v k) (mem_image_of_mem v (mem_univ k))
  have he (j : Fin (d + 1)) (hj : j ≠ 0) : finRotate _ i = j ↔ i = j := by
    obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    obtain ⟨k, rfl⟩ := σ.surjective l
    have h0 := hz k.castSucc
    have h1 := hz k.succ
    unfold gap at h0 h1
    rw [hw, hw] at h1
    split_ifs at h1 <;> omega
  by_cases hi0 : i = 0
  · exact rotate_ne hd i ((he _ (by rw [← hi0]; exact rotate_ne hd i)).mp rfl).symm
  · exact rotate_ne hd i ((he i hi0).mpr rfl)

end Optimlib.Kuhn
