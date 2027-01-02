module

public import Optimlib.Cone.PositiveSemidefinite.TranslationGeometry
import Optimlib.Cone.PositiveSemidefinite.TranslationArrangement
import Optimlib.Cone.PositiveSemidefinite.TranslationCoordinates

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

variable {n m W : ℕ}

local notation "H" => (W : ℝ) ^ (1 / 100 : ℝ)
local notation "N" => (n : ℝ) ^ (20 : ℕ)
local notation "d" => n * (n + 1) / 2
local notation "ι" => Fin m
local notation "κ" => Sym2 (Fin n)
local notation "Tag" => Fin (2 * m) × Fin (2 * (d)) × Bool

private theorem dim_bounds (hn : 2 ≤ n) {p : ℕ} (hp : p ≤ n ^ 2) :
    (p : ℝ) ≤ N ∧ 10 * (p : ℝ) ^ 2 ≤ N := by
  have hn₀ : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₁ := one_le_two.trans hn₀
  have h : (p : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hp
  refine ⟨h.trans (pow_le_pow_right₀ hn₁ (by decide)), ?_⟩
  have h₁ := (show (10 : ℝ) ≤ 2 ^ 4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hn₀ 4)
  refine (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h 2)
    (sq_nonneg _) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ hn₁ (by decide)

/-- Tang and Lim, arXiv:2612.27844, Appendix C, (23)–(34) and (105)–(110). -/
theorem geometry (hn : 2 ≤ n) (hm : 1 ≤ m) (hd : m < d) (hw : (n : ℝ) ^ 100000 ≤ W) :
    Geometry n m W := by
  have hdim : Fintype.card (κ) = d := by
    rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1)]
  have hdim' : d ≤ n ^ 2 := Nat.div_le_of_le_mul (by nlinarith only [hn])
  have hscale := scale_of_width hn hw
  constructor
  · intro a s hv _ hE hF
    obtain ⟨e, he, hx⟩ := hE.directions hv.1 hn hm (Fintype.card_fin m)
      (hd.le.trans hdim') hscale.width
    obtain ⟨f, hf, hy⟩ := hF.directions hv.2.1 hn (hm.trans hd.le) hdim hdim' hscale.width
    exact ⟨e, f, he, hf, hx, hy⟩
  intro a s hv _ hE hF T _ x y e f q tag h
  have hx : Fintype.card (ι) ≤ d := (Fintype.card_fin _).le.trans hd.le
  obtain ⟨near, coords, hco⟩ := choose_coordinates (W := W) (T := T) (tag := tag) (q := q)
    hx hdim.le a.1 a.2 (fun t : Tag => t.2.2) x y (fun u hu => (h u hu).2.2.2.2.2.2.1)
  refine ⟨near, coords, fun g => ?_⟩
  obtain ⟨hin, hsame⟩ := hco g
  obtain ⟨h₁, h₁'⟩ := dim_bounds hn (hx.trans hdim')
  obtain ⟨h₂, h₂'⟩ := dim_bounds hn (hdim.le.trans hdim')
  have hprod : (Fintype.card (ι) : ℝ) * Fintype.card (κ) ≤ N := by
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hx.trans hdim.ge))
      (Nat.cast_nonneg _))
    rw [← sq]
    linarith only [h₂', sq_nonneg (Fintype.card (κ) : ℝ)]
  have hbound : (n : ℝ) ^ 10 * (H) ^ 3 ≤ N * (H) ^ 3 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega))
      (by decide)) (by positivity)
  obtain ⟨he, hf, -⟩ := h g.seed g.seed_mem
  let u := e (tag g.seed).1
  let v := f (tag g.seed).2.1
  have hu : Direction a.1 (N * (H) ^ 3) u := ⟨he.1, he.2.1.trans hbound, he.2.2⟩
  have hv' : Direction a.2 (N * (H) ^ 3) v := ⟨hf.1, hf.2.1.trans hbound, hf.2.2⟩
  have hmem (i) (w) (hw : w ∈ g.group i) :
      Normalized a.1 u (x w) ∧ Normalized a.2 v (y w) ∧
      ∀ t : ℕ, 1 ≤ t → t < q g.seed → ¬ Close H a.1 (x w) t ∧ ¬ Close H a.2 (y w) t := by
    have hh := h w (g.subset i hw)
    obtain ⟨hq, ht⟩ := g.common i w hw
    rw [hq, ht] at hh
    exact ⟨hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.2.2.2⟩
  let b := (tag g.seed).2.2
  have hxp (i) : Nonempty (Patch a.1 W N g.r (q g.seed) b u x (g.group i)) :=
    hE.patch hv.1 hscale g.pos h₁ h₁' (g.nonempty i) hu
      (fun w h => (hmem i w h).1) (fun w h => (hin i w h).1)
      (fun w hw z hz => ((hsame i i w hw z hz).mp rfl).1)
      (fun w h t ht ht' => ((hmem i w h).2.2 t ht ht').1)
  have hyp (i) : Nonempty (Patch a.2 W N g.r (q g.seed) (!b) v y (g.group i)) :=
    hF.patch hv.2.1 hscale g.pos h₂ h₂' (g.nonempty i) hv'
      (fun w h => (hmem i w h).2.1) (fun w h => (hin i w h).2)
      (fun w hw z hz => ((hsame i i w hw z hz).mp rfl).2)
      (fun w h t ht ht' => ((hmem i w h).2.2 t ht ht').2)
  exact arrangement_of_patches hscale g.pos h₁ h₂ hprod hv hE hF
    (fun i => Classical.choice (hxp i)) (fun i => Classical.choice (hyp i)) hin hsame

end Optimlib.TranslationCount
