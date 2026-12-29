/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.KuhnCounting
public import Optimlib.Convex.Entropy

/-!
# Sperner parity and small fully labeled simplices

A marked boundary facet has its last barycentric coordinate zero. Removing the last
ordered coordinate identifies these facets with the fully colored cells one dimension
lower. Together with the incidence count, this gives odd parity in every dimension.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

open Finset

variable {d m : ℕ}

namespace Kuhn

open scoped Classical

/-- Include a grid in the last facet of the next dimension by appending `m`. -/
def lift (m : ℕ) (x : Vertex d) : Vertex (d + 1) := Fin.snoc x (m : ℤ)

@[simp] theorem lift_castSucc (m : ℕ) (x : Vertex d) (i : Fin (d + 1)) :
    lift m x i.castSucc = x i := Fin.snoc_castSucc _ _ _

@[simp] theorem lift_last (m : ℕ) (x : Vertex d) :
    lift m x (Fin.last (d + 1)) = m := Fin.snoc_last _ _

@[simp] theorem lift_zero (m : ℕ) (x : Vertex d) : lift m x 0 = x 0 := by
  simpa only [Fin.castSucc_zero] using lift_castSucc m x 0

theorem lift_injective (m : ℕ) : Function.Injective (lift (d := d) m) := by
  intro x y he
  funext i
  simpa only [lift_castSucc] using congrFun he i.castSucc

theorem gap_lift {x : Vertex d} (h0 : x 0 = 0) (m : ℕ) (i : Fin (d + 1)) :
    gap m (lift m x) i.castSucc = gap m x i := by
  rw [gap_castSucc, lift_castSucc]
  cases i using Fin.lastCases with
  | last => rw [Fin.succ_last, lift_last, gap_last, h0, zero_add]
  | cast i => rw [Fin.succ_castSucc, lift_castSucc, gap_castSucc]

theorem valid_lift_iff {x : Vertex d} : Valid m (lift m x) ↔ Valid m x := by
  constructor
  · intro h
    have h0 := (lift_zero m x).symm.trans h.1
    exact ⟨h0, fun i => by rw [← gap_lift h0]; exact h.2 _⟩
  · intro h
    refine ⟨(lift_zero m x).trans h.1, fun i => ?_⟩
    cases i using Fin.lastCases with
    | last => simp only [gap_last, lift_zero, h.1, lift_last, zero_add, sub_self, le_refl]
    | cast i => rw [gap_lift h.1]; exact h.2 i

theorem piece_lift_iff {s : Finset (Vertex d)} : Piece m (s.image (lift m)) ↔ Piece m s := by
  constructor
  · intro h
    refine ⟨fun x hx => valid_lift_iff.mp (h.valid _ (mem_image_of_mem _ hx)), ?_⟩
    intro p hp q hq i j
    simpa only [lift_castSucc] using h.near _ (mem_image_of_mem _ hp) _
      (mem_image_of_mem _ hq) i.castSucc j.castSucc
  · intro h
    constructor
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact valid_lift_iff.mpr (h.valid _ hx)
    · intro y hy z hz i j
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
      have he := h.near _ hp _ hq
      have h0p := (h.valid _ hp).1
      have h0q := (h.valid _ hq).1
      cases i using Fin.lastCases <;> cases j using Fin.lastCases
      · simp
      · rename_i j
        simpa only [lift_last, lift_castSucc, h0p, h0q, sub_self] using he 0 j
      · rename_i i
        simpa only [lift_last, lift_castSucc, h0p, h0q, sub_self] using he i 0
      · rename_i i j
        simpa only [lift_castSucc] using he i j

variable {color : Coloring (d + 1)}

/-- Restrict the labels to the last facet. The default is used only off the grid
for a Sperner labeling. -/
def lower (m : ℕ) (color : Coloring (d + 1)) : Coloring d := fun x =>
  if h : color (lift m x) ≠ Fin.last (d + 1) then (color (lift m x)).castPred h else 0

theorem Sperner.lower_color (hc : Sperner m color) {x : Vertex d} (hx : Valid m x) :
    (lower m color x).castSucc = color (lift m x) := by
  have hn : color (lift m x) ≠ Fin.last (d + 1) := by
    intro he
    have h := hc _ (valid_lift_iff.mpr hx)
    rw [he, gap_last, lift_zero, lift_last, hx.1, zero_add, sub_self] at h
    exact lt_irrefl _ h
  rw [lower, dite_eq_left hn, Fin.castSucc_castPred]

theorem Sperner.lower (hc : Sperner m color) : Sperner m (Kuhn.lower m color) := by
  intro x hx
  rw [← gap_lift hx.1, hc.lower_color hx]
  exact hc _ (valid_lift_iff.mpr hx)

/-- Only the last boundary facet can contain all the first `d + 1` colors. -/
theorem Sperner.last_of_markedBoundary (hc : Sperner m color) {s}
    (hs : s ∈ markedBoundary m color) : ∀ y ∈ s, y (Fin.last (d + 1)) = m := by
  obtain ⟨hm, i, hi⟩ := mem_filter.mp hs
  obtain ⟨hf, he⟩ := mem_filter.mp hm
  have hvalid := (mem_pieces.mp hf).1.valid
  have hlast : i = Fin.last (d + 1) := by
    by_contra hn
    have hmem : i ∈ s.image color := by rw [he]; exact mem_erase.mpr ⟨hn, mem_univ _⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hmem
    exact (hc _ (hvalid _ hx)).ne' (hi _ hx)
  subst i
  intro y hy
  have := hi y hy
  rw [gap_last, (hvalid _ hy).1, zero_add, sub_eq_zero] at this
  exact this.symm

private theorem univ_castSucc :
    (univ : Finset (Fin (d + 1))).image Fin.castSucc = univ.erase (Fin.last (d + 1)) := by
  ext i
  rw [mem_image, mem_erase]
  refine ⟨?_, fun h => ⟨i.castPred h.1, mem_univ _, Fin.castSucc_castPred i h.1⟩⟩
  rintro ⟨j, _, rfl⟩
  exact ⟨(Fin.castSucc_lt_last _).ne, mem_univ _⟩

private theorem lift_mem_iff (hc : Sperner m color) (s : Finset (Vertex d)) :
    s.image (lift m) ∈ markedBoundary m color ↔ s ∈ fullCells m (lower m color) := by
  have hface : s.image (lift m) ∈ facets (d + 1) m ↔ s ∈ cells d m := by
    rw [mem_pieces, mem_pieces, piece_lift_iff, card_image_of_injective _ (lift_injective m)]
  have hm (hs : s ∈ cells d m) : (s.image (lift m)).image color = univ.erase (Fin.last (d + 1)) ↔
      s.image (lower m color) = univ := by
    rw [← univ_castSucc, ← image_inj (Fin.castSucc_injective (d + 1)), image_image, image_image]
    have he : s.image (color ∘ lift m) = s.image (Fin.castSucc ∘ lower m color) :=
      image_congr fun x hx => (hc.lower_color ((mem_pieces.mp hs).1.valid x hx)).symm
    rw [he]
  simp only [markedBoundary, marked, fullCells, mem_filter, hface]
  refine ⟨fun h => ⟨h.1.1, (hm h.1.1).mp h.1.2⟩, fun h => ⟨⟨h.1, (hm h.1).mpr h.2⟩, ?_⟩⟩
  refine ⟨Fin.last (d + 1), fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  rw [gap_last, lift_last, lift_zero, ((mem_pieces.mp h.1).1.valid _ hx).1, zero_add, sub_self]

/-- The boundary contribution is exactly the image of the lower-dimensional count. -/
theorem Sperner.markedBoundary_eq (hc : Sperner m color) :
    markedBoundary m color = (fullCells m (Kuhn.lower m color)).image (Finset.image (lift m)) := by
  ext s
  rw [mem_image]
  constructor
  · intro hs
    let t := s.image (fun y i => y (Fin.castSucc (n := d + 1) i))
    have he : t.image (lift m) = s := by
      unfold t
      rw [image_image]
      suffices s.image (lift m ∘ (fun y i => y (Fin.castSucc (n := d + 1) i))) = s.image id by
        simpa only [image_id] using this
      apply image_congr
      intro y hy
      funext i
      cases i using Fin.lastCases with
      | last => exact (lift_last _ _).trans (hc.last_of_markedBoundary hs y hy).symm
      | cast i => exact lift_castSucc _ _ i
    exact ⟨t, (lift_mem_iff hc t).mp (he.symm ▸ hs), he⟩
  · rintro ⟨t, ht, rfl⟩
    exact (lift_mem_iff hc t).mpr ht

theorem Sperner.card_markedBoundary (hc : Sperner m color) :
    (markedBoundary m color).card = (fullCells m (Kuhn.lower m color)).card := by
  rw [hc.markedBoundary_eq, card_image_of_injective _ (image_injective (lift_injective m))]

/-- In dimension zero the sole vertex forms the sole fully labeled cell. -/
theorem fullCells_zero (m : ℕ) (color : Coloring 0) :
    fullCells m color = {{(0 : Vertex 0)}} := by
  ext s
  rw [fullCells, mem_filter, mem_pieces, mem_singleton]
  constructor
  · rintro ⟨⟨h, he⟩, _⟩
    obtain ⟨x, rfl⟩ := card_eq_one.mp he
    have hx : x = 0 := by
      funext i
      rw [show i = 0 from Fin.ext (by change i.val = 0; omega)]
      exact (h.valid _ (mem_singleton_self _)).1
    rw [hx]
  · rintro rfl
    refine ⟨⟨⟨?_, ?_⟩, card_singleton _⟩, ?_⟩
    · simp [valid_iff]; exact fun _ _ _ => le_rfl
    · simp [Near]
    · rw [image_singleton]
      exact eq_univ_of_card _ (by rw [card_singleton, Fintype.card_fin])

/-- **Sperner parity** on the ordered Kuhn grid, in every dimension. -/
theorem odd_fullCells (hm : 0 < m) {label : Coloring d} (hc : Sperner m label) :
    Odd (fullCells m label).card := by
  induction d with
  | zero => rw [fullCells_zero, card_singleton]; exact odd_one
  | succ d ih =>
    rw [Nat.odd_iff, fullCells_mod_two (Nat.succ_pos _) hm, hc.card_markedBoundary]
    exact Nat.odd_iff.mp (ih hc.lower)

/-- Normalize the adjacent differences to a probability vector. -/
noncomputable def barycentric (m : ℕ) (x : Vertex d) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun i => (gap m x i : ℝ) / m

theorem Valid.barycentric_mem (hm : 0 < m) {x : Vertex d} (hx : Valid m x) :
    barycentric m x ∈ probabilitySimplex (Fin (d + 1)) := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  refine ⟨fun i => div_nonneg (show 0 ≤ (gap m x i : ℝ) by exact_mod_cast hx.2 i) hp.le, ?_⟩
  simp only [barycentric, PiLp.toLp_apply, ← sum_div, ← Int.cast_sum, sum_gap, Int.cast_natCast,
    div_self hp.ne']

/-- Mesh size in each barycentric coordinate. -/
theorem Near.barycentric_sub_le {p q : Vertex d} (h : Near p q) (m : ℕ) (i) :
    |barycentric m p i - barycentric m q i| ≤ 1 / (m : ℝ) := by
  have h0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  simp only [barycentric, PiLp.toLp_apply, div_sub_div_same, abs_div, abs_of_nonneg h0]
  apply div_le_div_of_nonneg_right _ h0
  have hi : |gap m p i - gap m q i| ≤ 1 := by
    have := h.gap_sub_le m i
    exact abs_le.mpr ⟨by omega, h.symm.gap_sub_le _ _⟩
  exact_mod_cast hi

end Kuhn

/-- Pick one nearby vertex of each color in the probability simplex. The labeling is
arbitrary apart from the requirement that the selected coordinate be positive. -/
theorem exists_sperner_cluster (hm : 0 < m)
    (color : EuclideanSpace ℝ (Fin (d + 1)) → Fin (d + 1))
    (hcolor : ∀ x ∈ probabilitySimplex (Fin (d + 1)), 0 < x (color x)) :
    ∃ v : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)),
      (∀ i, v i ∈ probabilitySimplex (Fin (d + 1))) ∧
      (∀ i, color (v i) = i) ∧
      ∀ i j k, |v i k - v j k| ≤ 1 / (m : ℝ) := by
  let label : Kuhn.Coloring d := color ∘ Kuhn.barycentric m
  have hc : Kuhn.Sperner m label := by
    intro x hx
    have hp : 0 < (m : ℝ) := by exact_mod_cast hm
    have h : 0 < (Kuhn.gap m x (label x) : ℝ) / m := hcolor _ (hx.barycentric_mem hm)
    exact Int.cast_pos.mp ((div_pos_iff_of_pos_right hp).mp h)
  obtain ⟨c, h⟩ := card_pos.mp (Kuhn.odd_fullCells hm hc).pos
  obtain ⟨hcell, hfull⟩ := mem_filter.mp h
  have hpiece := (Kuhn.mem_pieces.mp hcell).1
  have hex (i) : ∃ x ∈ c, label x = i := mem_image.mp (hfull.symm ▸ mem_univ i)
  choose x hx he using hex
  exact ⟨fun i => Kuhn.barycentric m (x i), fun i => (hpiece.valid _ (hx i)).barycentric_mem hm,
    he, fun i j => (hpiece.near _ (hx i) _ (hx j)).barycentric_sub_le m⟩

end Optimlib
