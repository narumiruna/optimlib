/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

set_option autoImplicit false

open Metric
open scoped ENNReal

namespace Optimlib

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
variable {F : X → Set Y} {x : X} {y : Y} {κ L : ℝ}

def MetricRegularAt (F : X → Set Y) (x : X) (y : Y) (κ : ℝ) : Prop :=
  y ∈ F x ∧ 0 < κ ∧ ∃ r : ℝ, 0 < r ∧ ∀ a b, dist a x < r → dist b y < r →
    infEDist a {z | b ∈ F z} ≤ ENNReal.ofReal κ * infEDist b (F a)

def MetricSubregularAt (F : X → Set Y) (x : X) (y : Y) (κ : ℝ) : Prop :=
  y ∈ F x ∧ 0 < κ ∧ ∃ r : ℝ, 0 < r ∧ ∀ a, dist a x < r →
    infEDist a {z | y ∈ F z} ≤ ENNReal.ofReal κ * infEDist y (F a)

def AubinWithAt (F : X → Set Y) (x : X) (y : Y) (L : ℝ) : Prop :=
  y ∈ F x ∧ 0 ≤ L ∧ ∃ r : ℝ, 0 < r ∧ ∀ a a' b, dist a x < r → dist a' x < r →
    dist b y < r → b ∈ F a → ∃ b' ∈ F a', dist b b' ≤ L * dist a a'

def AubinAt (F : X → Set Y) (x : X) (y : Y) : Prop :=
  ∃ L : ℝ, AubinWithAt F x y L

noncomputable def aubinModulus (F : X → Set Y) (x : X) (y : Y) : ℝ≥0∞ :=
  ⨅ L : ℝ, ⨅ _ : AubinWithAt F x y L, ENNReal.ofReal L

theorem AubinWithAt.aubinModulus_le (h : AubinWithAt F x y L) :
    aubinModulus F x y ≤ ENNReal.ofReal L :=
  iInf₂_le L h

theorem aubinModulus_lt_top_iff : aubinModulus F x y < ∞ ↔ AubinAt F x y := by
  simp [aubinModulus, AubinAt, iInf_lt_iff]

theorem AubinWithAt.mono (h : AubinWithAt F x y L) (hle : L ≤ κ) : AubinWithAt F x y κ := by
  obtain ⟨hy, hL, r, hr, hw⟩ := h
  refine ⟨hy, hL.trans hle, r, hr, fun a a' b ha ha' hb hba => ?_⟩
  obtain ⟨b', hb', hd⟩ := hw a a' b ha ha' hb hba
  exact ⟨b', hb', hd.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)⟩

theorem MetricRegularAt.subregular (h : MetricRegularAt F x y κ) :
    MetricSubregularAt F x y κ := by
  obtain ⟨hy, hk, r, hr, hw⟩ := h
  exact ⟨hy, hk, r, hr, fun a ha => hw a y ha (by simpa)⟩

theorem MetricRegularAt.aubinWithAt_inverse (h : MetricRegularAt F x y κ) (hκL : κ < L) :
    AubinWithAt (fun b => {a | b ∈ F a}) y x L := by
  obtain ⟨hy, hk, r, hr, hw⟩ := h
  refine ⟨hy, (hk.trans hκL).le, r, hr, fun b b' a _ hb' ha hba => ?_⟩
  by_cases he : b = b'
  · subst b'
    exact ⟨a, hba, by simp⟩
  have hp := mul_pos (hk.trans hκL) (dist_pos.mpr he)
  have hlt : infEDist a {z | b' ∈ F z} < ENNReal.ofReal (L * dist b b') := by
    calc
      _ ≤ ENNReal.ofReal κ * infEDist b' (F a) := hw a b' ha hb'
      _ ≤ ENNReal.ofReal κ * edist b' b :=
        mul_le_mul_of_nonneg_left (infEDist_le_edist_of_mem hba) zero_le
      _ < _ := by
        rw [edist_comm, edist_dist, ← ENNReal.ofReal_mul hk.le, ENNReal.ofReal_lt_ofReal_iff hp]
        exact mul_lt_mul_of_pos_right hκL (dist_pos.mpr he)
  obtain ⟨a', ha', hd⟩ := infEDist_lt_iff.mp hlt
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hp] at hd
  exact ⟨a', ha', hd.le⟩

theorem AubinWithAt.metricRegularAt_inverse (h : AubinWithAt F x y L) (hL : 0 < L) :
    MetricRegularAt (fun b => {a | b ∈ F a}) y x L := by
  obtain ⟨hy, _, r, hr, hw⟩ := h
  have hp : 0 < r / 4 := by positivity
  have hne := (ENNReal.ofReal_pos.mpr hL).ne'
  refine ⟨hy, hL, min (r / 4) (L * (r / 4)), lt_min hp (mul_pos hL hp), ?_⟩
  intro b a' hb ha'
  obtain ⟨hb₁, hb₂⟩ := lt_min_iff.mp hb
  have ha₁ := (lt_min_iff.mp ha').1
  have ha'r : dist a' x < r := by linarith
  change infEDist b (F a') ≤ ENNReal.ofReal L * infEDist a' {a | b ∈ F a}
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl hne) (.inl ENNReal.ofReal_ne_top),
    le_infEDist]
  intro a ha
  rw [ENNReal.div_le_iff_le_mul (.inl hne) (.inl ENNReal.ofReal_ne_top), mul_comm,
    edist_comm, edist_dist, ← ENNReal.ofReal_mul hL.le]
  suffices ∃ b' ∈ F a', dist b b' ≤ L * dist a a' by
    obtain ⟨b', hb', hd⟩ := this
    refine (infEDist_le_edist_of_mem hb').trans ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hd
  by_cases har : dist a x < r
  · exact hw a a' b har ha'r (by linarith) ha
  obtain ⟨b', hb', hd⟩ := hw x a' y (by simpa) ha'r (by simpa) hy
  have hfar : r / 4 + dist x a' ≤ dist a a' := by
    rw [dist_comm x a']
    linarith [dist_triangle a a' x]
  refine ⟨b', hb', (dist_triangle b y b').trans ?_⟩
  exact (add_le_add hb₂.le hd).trans (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hfar hL.le)

theorem exists_metricRegularAt_iff_aubinAt_inverse :
    (∃ κ, MetricRegularAt F x y κ) ↔ AubinAt (fun b => {a | b ∈ F a}) y x := by
  constructor
  · rintro ⟨κ, h⟩
    exact ⟨κ + 1, h.aubinWithAt_inverse (lt_add_one _)⟩
  · rintro ⟨L, h⟩
    exact ⟨L + 1, (h.mono (lt_add_one L).le).metricRegularAt_inverse
      (add_pos_of_nonneg_of_pos h.2.1 one_pos)⟩

end Optimlib
