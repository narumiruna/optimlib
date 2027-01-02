module

public import Optimlib.Analysis.TranslationCells
public import Optimlib.Analysis.TranslationCenter
public import Optimlib.Analysis.TranslationClass
public import Optimlib.Analysis.TranslationCount
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open Finset Real

variable {Ω ι κ η : Type*} {W : ℝ} {T : Finset Ω} {q : Ω → ℕ} {label : Ω → κ}
  {near : Ω → η} {coords : Ω → ι → ℝ}

noncomputable def cellWidth (W : ℝ) (q : ℕ) : ℝ :=
  ((W ^ (1 / 100 : ℝ)) ^ (14 : ℕ))⁻¹ / q

/-- Tang and Lim, arXiv:2612.27844, §4.1, (25)–(29). -/
structure Groups (W : ℝ) (T : Finset Ω) (q : Ω → ℕ) (label : Ω → κ)
    (near : Ω → η) (coords : Ω → ι → ℝ) where
  seed : Ω
  seed_mem : seed ∈ T
  pos : 1 ≤ q seed
  r : ℝ
  J : ℕ
  group : Fin J → Finset Ω
  mass : 2 * W ^ (weight W (q seed) / 2) * T.card ≤
    (multiplicity W (q seed) : ℝ) * ∑ j, ((group j).card : ℝ)
  nonempty : ∀ j, (group j).Nonempty
  subset : ∀ j, group j ⊆ T
  common : ∀ j, ∀ x ∈ group j, q x = q seed ∧ label x = label seed
  interior : ∀ j, ∀ x ∈ group j, ∀ i,
    Interior r (cellWidth W (q seed)) (W ^ (1 / 100 : ℝ)) (coords x i)
  same : ∀ j j', ∀ x ∈ group j, ∀ y ∈ group j',
    j = j' ↔ near x = near y ∧ ∀ i, center r (cellWidth W (q seed)) (coords x i) =
      center r (cellWidth W (q seed)) (coords y i)

theorem exists_groups [Fintype κ] [Fintype ι] {d : ℕ} (hW : 1 < W)
    (hk : 16 * (Fintype.card κ : ℝ) ≤ W ^ (0.09 : ℝ)) (hd : 1 ≤ d) (hi : Fintype.card ι ≤ d)
    (hH : 4 * (d : ℝ) < W ^ (1 / 100 : ℝ)) (hne : T.Nonempty)
    (hq : ∀ x ∈ T, 1 ≤ q x) (label : Ω → κ) (near : Ω → η) (coords : Ω → ι → ℝ) :
    Nonempty (Groups W T q label near coords) := by
  classical
  obtain ⟨x, hx, hmass⟩ := exists_class hW hk T hne q label hq
  let S := T.filter fun y => q y = q x ∧ label y = label x
  let k := cellWidth W (q x)
  have hw : 0 < k := by
    have := zero_lt_one.trans hW
    have := hq x hx
    unfold k cellWidth
    positivity
  obtain ⟨r, t, ht, hhalf, hint⟩ := exists_interiors hd hi hw hH S coords
  let f (y : Ω) := (near y, fun i => center r k (coords y i))
  let I := t.image f
  let e := (Fintype.equivFin I).symm
  let g (j : Fin (Fintype.card I)) := t.filter fun y => f y = (e j).val
  have hsum : ∑ j, ((g j).card : ℝ) = t.card := by
    rw [← Nat.cast_sum]
    apply congrArg Nat.cast
    calc
      _ = ∑ i : I, (t.filter fun y => f y = i.val).card :=
        e.sum_comp (fun i => (t.filter fun y => f y = i.val).card)
      _ = ∑ i ∈ I, (t.filter fun y => f y = i).card :=
        sum_coe_sort I (fun i => (t.filter fun y => f y = i).card)
      _ = t.card := (card_eq_sum_card_image f t).symm
  refine ⟨⟨x, hx, hq x hx, r, _, g, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hsum]
    have hh : (S.card : ℝ) ≤ 2 * t.card := by exact_mod_cast hhalf
    have hupper := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (multiplicity W (q x)))
    linarith only [hmass.trans hupper]
  · intro j
    obtain ⟨y, hy, hf⟩ := mem_image.mp (e j).property
    exact ⟨y, mem_filter.mpr ⟨hy, hf⟩⟩
  · exact fun j y hy => (mem_filter.mp (ht (mem_filter.mp hy).1)).1
  · exact fun j y hy => (mem_filter.mp (ht (mem_filter.mp hy).1)).2
  · exact fun j y hy => hint y (mem_filter.mp hy).1
  · intro j j' y hy z hz
    have he : j = j' ↔ f y = f z := by
      rw [(mem_filter.mp hy).2, (mem_filter.mp hz).2, ← Subtype.ext_iff, e.injective.eq_iff]
    rw [he, Prod.mk.injEq, funext_iff]

variable {G σ : Type*} [AddCommGroup G] {P : System Ω G σ} {a : σ} {s : ℝ}

noncomputable def Groups.step (h : Groups W T q label near coords) (hW : 1 < W)
    (next : Fin h.J → σ) (shift : Fin h.J → Fin (multiplicity W (q h.seed)) → G)
    (hv : ∀ j, P.valid (next j) (s + weight W (q h.seed)))
    (hr : ∀ j, P.shifts (next j) ≤ P.shifts a)
    (ha : ∀ j l, shift j l ∈ P.shifts a)
    (hb : ∀ j l, P.size (shift j l) ≤ W ^ (0.97 : ℝ))
    (hc : ∀ j l j' l' x, x ∈ h.group j → ∀ y, y ∈ h.group j' →
      ∀ u ∈ P.shifts (next j), ∀ v ∈ P.shifts (next j'),
        P.size u ≤ W ^ (0.98 : ℝ) → P.size v ≤ W ^ (0.98 : ℝ) →
        P.point x + shift j l + u = P.point y + shift j' l' + v → j = j' ∧ l = l') :
    Step P T a W s where
  J := h.J
  M := multiplicity W (q h.seed)
  w := weight W (q h.seed)
  group := h.group
  next := next
  shift := shift
  progress := le_add_of_nonneg_left (logb_nonneg hW (by exact_mod_cast h.pos))
  mass := h.mass
  subset := h.subset
  valid := hv
  restrict := hr
  allowed := ha
  short := hb
  recover := hc

end Optimlib.TranslationCount
