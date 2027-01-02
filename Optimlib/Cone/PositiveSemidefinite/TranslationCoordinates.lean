module

public import Optimlib.Cone.PositiveSemidefinite.TranslationSite

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

private theorem center_extend_iff {ι : Type*} {d : ℕ} (e : ι ↪ Fin d) (x y : ι → ℝ) (r k : ℝ) :
    (∀ i, center r k (Function.extend e x 0 i) = center r k (Function.extend e y 0 i)) ↔
      ∀ i, center r k (x i) = center r k (y i) := by
  constructor
  · intro h i
    simpa only [e.injective.extend_apply] using h (e i)
  · intro h i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [e.injective.extend_apply, e.injective.extend_apply, h j]
    · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]

variable {Ω ι κ α : Type*} [Fintype ι] [Fintype κ]

local notation "X" => EuclideanSpace ℝ ι
local notation "Y" => EuclideanSpace ℝ κ

/-- Tang and Lim, arXiv:2612.27844, §4.1, (28)–(29). -/
theorem choose_coordinates {d : ℕ} (hi : Fintype.card ι ≤ d) (hj : Fintype.card κ ≤ d)
    (E : Submodule ℝ (ι → ℝ)) (F : Submodule ℝ (κ → ℝ))
    {W : ℝ} {T : Finset Ω} {q : Ω → ℕ} {tag : Ω → α} (fine : α → Bool) (x : Ω → X) (y : Ω → Y)
    (h : ∀ u ∈ T, if fine (tag u) then Close (W ^ (1 / 100 : ℝ)) E (x u) (q u)
      else Close (W ^ (1 / 100 : ℝ)) F (y u) (q u)) :
    ∃ (near : Ω → X × Y) (coords : Ω → Fin d → ℝ),
      ∀ g : Groups W T q tag near coords,
      let b := fine (tag g.seed)
      (∀ i, ∀ u ∈ g.group i,
        Inside E W g.r (q g.seed) b (x u) ∧ Inside F W g.r (q g.seed) (!b) (y u)) ∧
      (∀ i j, ∀ u ∈ g.group i, ∀ v ∈ g.group j, i = j ↔
        Same E W g.r (q g.seed) b (x u) (x v) ∧ Same F W g.r (q g.seed) (!b) (y u) (y v)) := by
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin d) := Function.Embedding.nonempty_of_card_le
    (hi.trans_eq (Fintype.card_fin d).symm)
  obtain ⟨f⟩ : Nonempty (κ ↪ Fin d) := Function.Embedding.nonempty_of_card_le
    (hj.trans_eq (Fintype.card_fin d).symm)
  let near (u : Ω) : X × Y := if fine (tag u) then
    (snap E (W ^ (1 / 100 : ℝ)) (q u) (x u), 0)
    else (0, snap F (W ^ (1 / 100 : ℝ)) (q u) (y u))
  let coords (u : Ω) := if fine (tag u) then Function.extend f (y u).ofLp 0
    else Function.extend e (x u).ofLp 0
  refine ⟨near, coords, fun g => ?_⟩
  constructor
  · intro i u hu
    obtain ⟨hq, ht⟩ := g.common i u hu
    have hc := h u (g.subset i hu)
    have ha := g.interior i u hu
    cases hb : fine (tag g.seed) <;> simp [Inside, coords, hq, ht, hb] at hc ha ⊢
    · exact ⟨fun j => by simpa only [e.injective.extend_apply] using ha (e j), hc⟩
    · exact ⟨hc, fun j => by simpa only [f.injective.extend_apply] using ha (f j)⟩
  · intro i j u hu v hv
    obtain ⟨huq, hut⟩ := g.common i u hu
    obtain ⟨hvq, hvt⟩ := g.common j v hv
    rw [g.same i j u hu v hv]
    cases hb : fine (tag g.seed) <;>
      simp [near, coords, Same, huq, hut, hvq, hvt, hb, center_extend_iff, and_comm]

end Optimlib.TranslationCount
