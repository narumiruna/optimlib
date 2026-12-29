/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.ComplementaritySecondBoth
public import Optimlib.Cone.SecondOrder.ComplementaritySecondBoundary

/-!
Theorem 4.5 of Chen, Ye, Zhang and Zhou (2019).
-/

@[expose] public section

noncomputable section

open NormedSpace
open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "K" => (secondOrderCone E : Set V)
local notation "Ω" => socComplementaritySet E

private theorem swap_second {x y d w p q : V}
    (h : (p, q) ∈ secondOrderTangentSet Ω (x, y) (d, w)) :
    (q, p) ∈ secondOrderTangentSet Ω (y, x) (w, d) := by
  obtain ⟨t, ht, u, v, hu, hv, hm⟩ := mem_secondOrderTangentSet_prod_iff.mp h
  exact mem_secondOrderTangentSet_prod_iff.mpr ⟨t, ht, v, u, hv, hu,
    hm.mono fun _ hi => (mem_socComplementaritySet_swap _ _).mpr hi⟩

theorem mem_secondOrderTangentSet_socComplementaritySet_swap (x y d w p q : V) :
    (q, p) ∈ secondOrderTangentSet Ω (y, x) (w, d) ↔
      (p, q) ∈ secondOrderTangentSet Ω (x, y) (d, w) :=
  ⟨swap_second, swap_second⟩

def socBoundarySecondCondition (x d w p q : V) : Prop :=
  (0 < ⟪socReflect x, d⟫ ∧ w = 0 ∧ q = 0) ∨
  (⟪socReflect x, d⟫ = 0 ∧ w = 0 ∧
    ((p ∈ secondOrderTangentSet K x d ∧ q = 0) ∨
      (p ∈ frontier (secondOrderTangentSet K x d) ∧ ∃ c : ℝ, 0 ≤ c ∧ q = c • socReflect x))) ∨
  (⟪socReflect x, d⟫ = 0 ∧ (∃ c : ℝ, 0 < c ∧ w = c • socReflect x) ∧
    p ∈ frontier (secondOrderTangentSet K x d) ∧
    q.snd = (-q.fst) • normalize x.snd - (2 * w.fst) • unitFirst x.snd d.snd)

variable [CompleteSpace E]

/-- Case (i). -/
theorem mem_secondOrderTangentSet_socComplementaritySet_interior_left {x : V}
    (hx : ‖x.snd‖ < x.fst) (d p q : V) :
    (p, q) ∈ secondOrderTangentSet Ω (x, 0) (d, 0) ↔ q = 0 := by
  have h : (x, 0) ∈ Ω :=
    ⟨(mem_secondOrderCone x).mpr hx.le, (secondOrderCone E).zero_mem, inner_zero_right _⟩
  have ht := (mem_posTangentConeAt_socComplementaritySet_interior_left hx d 0).mpr rfl
  rw [mem_secondOrderTangentSet_socComplementaritySet_iff h ht, sub_zero,
    socProjectionSecondDirectionalDeriv_of_interior hx, sub_eq_self]

/-- Case (ii). -/
theorem mem_secondOrderTangentSet_socComplementaritySet_interior_right {y : V}
    (hy : ‖y.snd‖ < y.fst) (w p q : V) :
    (p, q) ∈ secondOrderTangentSet Ω (0, y) (0, w) ↔ p = 0 := by
  rw [mem_secondOrderTangentSet_socComplementaritySet_swap y 0 w 0 q p,
    mem_secondOrderTangentSet_socComplementaritySet_interior_left hy]

/-- Case (v). -/
theorem mem_secondOrderTangentSet_socComplementaritySet_right_interior {y w : V}
    (hy : y.fst = ‖y.snd‖) (hp : 0 < y.fst) (hw : 0 < ⟪socReflect y, w⟫) (p q : V) :
    (p, q) ∈ secondOrderTangentSet Ω (0, y) (0, w) ↔ p = 0 := by
  rw [mem_secondOrderTangentSet_socComplementaritySet_swap y 0 w 0 q p,
    mem_secondOrderTangentSet_socComplementaritySet_left_interior hy hp hw]

/-- Case (v). -/
theorem mem_secondOrderTangentSet_socComplementaritySet_right_zero {y w : V}
    (hy : y.fst = ‖y.snd‖) (hp : 0 < y.fst) (hw : ⟪socReflect y, w⟫ = 0) (p q : V) :
    (p, q) ∈ secondOrderTangentSet Ω (0, y) (0, w) ↔
      (q ∈ secondOrderTangentSet K y w ∧ p = 0) ∨
      (q ∈ frontier (secondOrderTangentSet K y w) ∧ ∃ c : ℝ, 0 ≤ c ∧ p = c • socReflect y) := by
  rw [mem_secondOrderTangentSet_socComplementaritySet_swap y 0 w 0 q p,
    mem_secondOrderTangentSet_socComplementaritySet_left_zero hy hp hw]

/-- Case (v). -/
theorem mem_secondOrderTangentSet_socComplementaritySet_right_pos {y d w : V}
    (hy : y.fst = ‖y.snd‖) (hp : 0 < y.fst) (hw : ⟪socReflect y, w⟫ = 0)
    (hd : ∃ c : ℝ, 0 < c ∧ d = c • socReflect y) (p q : V) :
    (p, q) ∈ secondOrderTangentSet Ω (0, y) (d, w) ↔
      q ∈ frontier (secondOrderTangentSet K y w) ∧
        p.snd = (-p.fst) • normalize y.snd - (2 * d.fst) • unitFirst y.snd w.snd := by
  rw [mem_secondOrderTangentSet_socComplementaritySet_swap y 0 w d q p,
    mem_secondOrderTangentSet_socComplementaritySet_left_pos hy hp hw hd]

/-- Case (vi). -/
theorem mem_secondOrderTangentSet_socComplementaritySet_zero {d w : V} (hdw : (d, w) ∈ Ω)
    (p q : V) : (p, q) ∈ secondOrderTangentSet Ω (0, 0) (d, w) ↔ (p, q) ∈ posTangentConeAt Ω (d, w) := by
  have h : (0, 0) ∈ Ω :=
    ⟨(secondOrderCone E).zero_mem, (secondOrderCone E).zero_mem, inner_zero_right _⟩
  have ht := (mem_posTangentConeAt_socComplementaritySet_zero d w).mpr hdw
  rw [mem_secondOrderTangentSet_socComplementaritySet_iff h ht, sub_zero,
    socProjectionSecondDirectionalDeriv_zero, mem_posTangentConeAt_socComplementaritySet_iff hdw]

/-- Case (iv). -/
theorem mem_secondOrderTangentSet_socComplementaritySet_left {x d w : V}
    (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst) (hdw : (d, w) ∈ posTangentConeAt Ω (x, 0))
    (p q : V) : (p, q) ∈ secondOrderTangentSet Ω (x, 0) (d, w) ↔
      socBoundarySecondCondition x d w p q := by
  constructor
  · intro h
    rcases (mem_posTangentConeAt_socComplementaritySet_left hx hp d w).mp hdw with
      ⟨hd, rfl⟩ | ⟨hd, c, hc, hw⟩
    · rcases ((mem_posTangentConeAt_soc_boundary hx hp d).mp hd).eq_or_lt with he | hi
      · exact .inr (.inl ⟨he.symm, rfl,
          (mem_secondOrderTangentSet_socComplementaritySet_left_zero hx hp he.symm p q).mp h⟩)
      · exact .inl ⟨hi, rfl,
          (mem_secondOrderTangentSet_socComplementaritySet_left_interior hx hp hi p q).mp h⟩
    · rcases hc.eq_or_lt with he | hc
      · rw [← he, zero_smul] at hw
        subst w
        exact .inr (.inl ⟨hd, rfl,
          (mem_secondOrderTangentSet_socComplementaritySet_left_zero hx hp hd p q).mp h⟩)
      · have hw' : ∃ c : ℝ, 0 < c ∧ w = c • socReflect x := ⟨c, hc, hw⟩
        exact .inr (.inr ⟨hd, hw',
          (mem_secondOrderTangentSet_socComplementaritySet_left_pos hx hp hd hw' p q).mp h⟩)
  · rintro (⟨hd, rfl, h⟩ | ⟨hd, rfl, h⟩ | ⟨hd, hw, h⟩)
    · exact (mem_secondOrderTangentSet_socComplementaritySet_left_interior hx hp hd p q).mpr h
    · exact (mem_secondOrderTangentSet_socComplementaritySet_left_zero hx hp hd p q).mpr h
    · exact (mem_secondOrderTangentSet_socComplementaritySet_left_pos hx hp hd hw p q).mpr h

/-- Chen, Ye, Zhang and Zhou (2019), Theorem 4.5. -/
theorem mem_secondOrderTangentSet_socComplementaritySet_cases {x y d w : V}
    (hxy : (x, y) ∈ Ω) (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) (p q : V) :
    (p, q) ∈ secondOrderTangentSet Ω (x, y) (d, w) ↔
      (‖x.snd‖ < x.fst ∧ y = 0 ∧ q = 0) ∨
      (x = 0 ∧ ‖y.snd‖ < y.fst ∧ p = 0) ∨
      (0 < x.fst ∧ 0 < y.fst ∧ p ∈ frontier (secondOrderTangentSet K x d) ∧
        q ∈ frontier (secondOrderTangentSet K y w) ∧
        (x.fst * w.fst - y.fst * d.fst) • (unitFirst y.snd w.snd - unitFirst x.snd d.snd) -
          p.fst • y.snd - q.fst • x.snd = x.fst • q.snd + y.fst • p.snd) ∨
      (x.fst = ‖x.snd‖ ∧ 0 < x.fst ∧ y = 0 ∧ socBoundarySecondCondition x d w p q) ∨
      (x = 0 ∧ y.fst = ‖y.snd‖ ∧ 0 < y.fst ∧ socBoundarySecondCondition y w d q p) ∨
      (x = 0 ∧ y = 0 ∧ (p, q) ∈ posTangentConeAt Ω (d, w)) := by
  by_cases hx : x = 0
  · subst x
    rw [mem_secondOrderTangentSet_socComplementaritySet_swap y 0 w d q p]
    have ht := (mem_posTangentConeAt_socComplementaritySet_swap y 0 w d).mp hdw
    by_cases hy : y = 0
    · subst y
      rw [mem_secondOrderTangentSet_socComplementaritySet_swap,
        mem_secondOrderTangentSet_socComplementaritySet_zero
          ((mem_posTangentConeAt_socComplementaritySet_zero d w).mp hdw)]
      simp
    have hp := soc_pos_of_ne_zero hxy.2.1 hy
    rcases ((mem_secondOrderCone y).mp hxy.2.1).eq_or_lt with he | hi
    · rw [mem_secondOrderTangentSet_socComplementaritySet_left he.symm hp ht]
      simp [he.symm, hy, he ▸ hp]
    · have hd := (mem_posTangentConeAt_socComplementaritySet_interior_left hi w d).mp ht
      subst d
      rw [mem_secondOrderTangentSet_socComplementaritySet_interior_left hi]
      simp [hi, hi.ne', hy]
  have hp := soc_pos_of_ne_zero hxy.1 hx
  by_cases hy : y = 0
  · subst y
    rcases ((mem_secondOrderCone x).mp hxy.1).eq_or_lt with he | hi
    · rw [mem_secondOrderTangentSet_socComplementaritySet_left he.symm hp hdw]
      simp [he.symm, hx, he ▸ hp]
    · have hw := (mem_posTangentConeAt_socComplementaritySet_interior_left hi d w).mp hdw
      subst w
      rw [mem_secondOrderTangentSet_socComplementaritySet_interior_left hi]
      simp [hi, hi.ne', hx]
  have hq := soc_pos_of_ne_zero hxy.2.1 hy
  rw [mem_secondOrderTangentSet_socComplementaritySet_both hxy hp hq hdw]
  simp [hx, hy, hp, hq]

end Optimlib
