module

public import Optimlib.Analysis.TranslationError
public import Optimlib.Analysis.TranslationGroups
public import Optimlib.Cone.PositiveSemidefinite.TranslationSystem
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.TranslationCount

open TranslationError PenalizedMinimizer
open scoped RealInnerProductSpace

variable {n m W J q : ℕ} {s : ℝ}

local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "Y" => EuclideanSpace ℝ (Sym2 (Fin n))
local notation "Grid" => SymmetricGrid n m W
local notation "P" => gridSystem n m W
local notation "H" => (W : ℝ) ^ (1 / 100 : ℝ)
local notation "L" => Fin (multiplicity W q)

/-- Tang and Lim, arXiv:2612.27844, (33), evaluated at normalized vectors. -/
def discrepancy (c : X × Y) (h b : ℝ) (l : ℕ) (z : Shift n m) (x : X) (y : Y) : ℝ :=
  ⟪x, shiftMap z y⟫ - (h ^ 90 * (⟪x, c.1⟫ - ⟪c.2, y⟫) + shift h b (l + 1))

def gap (x x' : X) (y y' : Y) (c c' : X × Y) : ℝ :=
  ⟪x - x', c.1 - c'.1⟫ + ⟪c.2 - c'.2, y - y'⟫

/-- Tang and Lim, arXiv:2612.27844, (30)–(34), Appendix C.3, (109)–(110). -/
structure Arrangement (a : Spaces n m) (s : ℝ) (q : ℕ) (g : Fin J → Finset Grid)
    (x : Grid → X) (y : Grid → Y) where
  next : Fin J → Spaces n m
  c : Fin J → X × Y
  D : Fin J → Fin (multiplicity W q) → Shift n m
  valid : ∀ j, (gridSystem n m W).valid (next j) (s + weight W q)
  extends_le : ∀ j, a ≤ next j
  allowed : ∀ j l, D j l ∈ (gridSystem n m W).shifts a
  short : ∀ j l, ‖shiftMap (D j l)‖ ≤ (W : ℝ) ^ (0.97 : ℝ)
  near : ∀ j, ∀ u ∈ g j, ∀ v ∈ g j,
    distance (x u) (next j).1 * distance (y v) (next j).2 ≤ H / 2 * (((H) ^ 39)⁻¹ / (q : ℝ) ^ 2)
  rounding : ∀ j l, ∀ u ∈ g j, ∀ v ∈ g j,
    |discrepancy (c j) H q l.val (D j l) (x u) (y v)| ≤ H / 2 * ((H) ^ 62 / (q : ℝ) ^ 2)
  separate : ∀ j j', j ≠ j' → ∀ u ∈ g j, ∀ v ∈ g j',
    ((H) ^ 29)⁻¹ / (q : ℝ) ^ 2 ≤ gap (x u) (x v) (y u) (y v) (c j) (c j')
  errors : ∀ j l j' l', j ≠ j' → ∀ u ∈ g j, ∀ v ∈ g j',
    ∀ z ∈ (gridSystem n m W).shifts (next j), ∀ z' ∈ (gridSystem n m W).shifts (next j'),
      ‖shiftMap z‖ ≤ (H) ^ 98 → ‖shiftMap z'‖ ≤ (H) ^ 98 →
      let R := discrepancy (c j) H q l.val (D j l + z)
      let R' := discrepancy (c j') H q l'.val (D j' l' + z')
      R (x v) (y u) - R' (x v) (y u) - (R (x u) (y v) - R' (x u) (y v)) ≤
        H * ((H) ^ 75 + (H) ^ 88) * gap (x u) (x v) (y u) (y v) (c j) (c j')

variable {a : Spaces n m} {g : Fin J → Finset (SymmetricGrid n m W)}
  {x : SymmetricGrid n m W → EuclideanSpace ℝ (Fin m)}
  {y : SymmetricGrid n m W → EuclideanSpace ℝ (Sym2 (Fin n))}
  (h : Arrangement a s q g x y) {j j' : Fin J} {u v : SymmetricGrid n m W} {z z' : Shift n m}

private theorem Arrangement.total_error (l : L) (hu : u ∈ g j) (hv : v ∈ g j)
    (hz : z ∈ (P).shifts (h.next j)) (hb : ‖shiftMap z‖ ≤ (H) ^ 98) :
    |discrepancy (h.c j) H q l.val (h.D j l + z) (x u) (y v)| ≤
      H / 2 * ((H) ^ 62 / (q : ℝ) ^ 2 + (H) ^ 98 * (((H) ^ 39)⁻¹ / (q : ℝ) ^ 2)) := by
  have ha : shiftMap z ∈ annihilator (h.next j).1 (h.next j).2 := hz
  have he := abs_inner_le_distance ha (x u) (y v)
  rw [mul_assoc] at he
  have h₁ : 0 ≤ distance (x u) (h.next j).1 := Metric.infDist_nonneg
  have h₂ : 0 ≤ distance (y v) (h.next j).2 := Metric.infDist_nonneg
  have hlate := he.trans (mul_le_mul hb (h.near j u hu v hv) (mul_nonneg h₁ h₂) (by positivity))
  rw [discrepancy, map_add, add_apply, inner_add_right, add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add (h.rounding j l u hu v hv) hlate).trans_eq ?_)
  rw [mul_add, mul_left_comm ((H) ^ 98)]

/-- Tang and Lim, arXiv:2612.27844, Lemma 8, (35)–(39). -/
theorem Arrangement.recover (hH : 8 ≤ H) (hq : 0 < (q : ℝ)) (l l' : L)
    (hu : u ∈ g j) (hv : v ∈ g j') (hz : z ∈ (P).shifts (h.next j))
    (hz' : z' ∈ (P).shifts (h.next j')) (hb : ‖shiftMap z‖ ≤ (H) ^ 98)
    (hb' : ‖shiftMap z'‖ ≤ (H) ^ 98)
    (hle : ⟪x u, shiftMap (h.D j l + z - (h.D j' l' + z')) (y v)⟫ ≤ 1 / 4 / (q : ℝ) ^ 2)
    (hge : ⟪x v, shiftMap (h.D j' l' + z' - (h.D j l + z)) (y u)⟫ ≤ 1 / 4 / (q : ℝ) ^ 2) :
    j = j' ∧ l = l' := by
  have small (k : ℕ) (hk : 0 < k) : 1 / 4 / (q : ℝ) ^ 2 * (q : ℝ) ^ 2 < (H) ^ k / 4 := by
    rw [div_mul_cancel₀ _ (by positivity)]
    exact div_lt_div_of_pos_right (one_lt_pow₀ (by linarith only [hH]) hk.ne') (by norm_num)
  rw [map_sub, sub_apply, inner_sub_right] at hle hge
  have hj : j = j' := by
    by_contra hne
    have herr := h.errors j l j' l' hne u hu v hv z hz z' hz' hb hb'
    have hsep := separation_lt hH hq le_rfl (small 61 (by decide)) (h.separate j j' hne u hu v hv)
    simp only [discrepancy, gap, inner_sub_right, inner_sub_left] at herr hsep
    linarith only [hsep, herr, hle, hge]
  subst j'
  have he := h.total_error l hu hv hz hb
  have he' := h.total_error l' hu hv hz' hb'
  have hf := h.total_error l hv hu hz hb
  have hf' := h.total_error l' hv hu hz' hb'
  simp only [abs_le, discrepancy] at he he' hf hf'
  refine ⟨rfl, Fin.ext (Nat.succ.inj (shift_index_eq (by linarith only [hH]) hq
    (abs_sub_lt hH hq le_rfl (small 72 (by decide)) ?_)))⟩
  exact abs_le.mpr ⟨by linarith only [hge, hf.2, hf'.1], by linarith only [hle, he.1, he'.2]⟩

end Optimlib.TranslationCount
