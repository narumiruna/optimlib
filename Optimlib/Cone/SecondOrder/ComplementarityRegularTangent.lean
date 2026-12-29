/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.ComplementarityLineality
public import Optimlib.Variational.TangentAddition
import Mathlib.Tactic.Module

/-!
# Clarke tangents to the second-order cone complementarity set

The six cases of Chen, Ye, Zhang and Zhou (2019), Proposition 5.1. To perturb a
moving base pair near a nonzero boundary point, we keep the slack of the first
cone constraint fixed and rescale the reflected ray of the second point.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "Ω" => socComplementaritySet E

private theorem swap_clarke {x y d w : V} (h : (d, w) ∈ clarkeTangentConeAt Ω (x, y)) :
    (w, d) ∈ clarkeTangentConeAt Ω (y, x) := by
  refine ⟨(mem_socComplementaritySet_swap x y).mpr h.1, fun z hz hmem t ht => ?_⟩
  obtain ⟨u, hu, huS⟩ := h.2 (fun n => (z n).swap) ((continuous_swap.tendsto _).comp hz)
    (fun n => (mem_socComplementaritySet_swap _ _).mpr (hmem n)) t ht
  refine ⟨fun n => (u n).swap, (continuous_swap.tendsto _).comp hu, ?_⟩
  exact huS.mono fun n hn => (mem_socComplementaritySet_swap
    ((z n).2 + t n • (u n).1) ((z n).1 + t n • (u n).2)).mpr hn

/-- Swapping both coordinates preserves Clarke tangency. -/
theorem mem_clarkeTangentConeAt_socComplementaritySet_swap (x y d w : V) :
    (w, d) ∈ clarkeTangentConeAt Ω (y, x) ↔ (d, w) ∈ clarkeTangentConeAt Ω (x, y) :=
  ⟨swap_clarke, swap_clarke⟩

private theorem interior_zero {x y : V} (h : (x, y) ∈ Ω) (hx : ‖x.snd‖ < x.fst) :
    y = 0 := by
  by_contra hy
  exact hx.ne' (socComplementarity_boundary h ((norm_nonneg _).trans_lt hx)
    (soc_pos_of_ne_zero h.2.1 hy)).1

-- Rationalizing the norm increment gives a velocity continuous even at step zero.
private def slackVelocity (a d : V) (t : ℝ) : V :=
  WithLp.toLp 2 ((2 * ⟪a.snd, d.snd⟫ + t * ‖d.snd‖ ^ 2) /
    (‖a.snd + t • d.snd‖ + ‖a.snd‖), d.snd)

private theorem slack_preserved {a : V} (ha : 0 < ‖a.snd‖) (d : V) (t : ℝ) :
    (a + t • slackVelocity a d t).fst - ‖(a + t • slackVelocity a d t).snd‖ =
      a.fst - ‖a.snd‖ := by
  have hp := add_pos_of_nonneg_of_pos (norm_nonneg (a.snd + t • d.snd)) ha
  simp [slackVelocity]
  field_simp
  nlinarith [show ‖a.snd + t • d.snd‖ ^ 2 =
      ‖a.snd‖ ^ 2 + 2 * (t * ⟪a.snd, d.snd⟫) + t ^ 2 * ‖d.snd‖ ^ 2 by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]]

private theorem tendsto_slackVelocity {x d : V} (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst)
    (hd : ⟪socReflect x, d⟫ = 0) {a : ℕ → V} {t : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => slackVelocity (a n) d (t n)) atTop (𝓝 d) := by
  have hs := ((WithLp.continuous_snd 2 ℝ E).tendsto _).comp ha
  have hn : 0 < ‖x.snd‖ := hx ▸ hp
  have hnum := (((tendsto_const_nhds (x := (2 : ℝ))).mul
    (hs.inner (𝕜 := ℝ) (tendsto_const_nhds (x := d.snd)))).add
      (ht.mul_const (‖d.snd‖ ^ 2)))
  have hden := (hs.add (ht.smul_const d.snd)).norm.add hs.norm
  rw [zero_smul, add_zero] at hden
  have hf := hnum.div hden (add_pos hn hn).ne'
  rw [socReflect_inner, sub_eq_zero, hx] at hd
  rw [zero_mul, add_zero, ← hd, ← two_mul, ← mul_assoc, mul_div_cancel_left₀ _
    (mul_pos two_pos hn).ne'] at hf
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.tendsto _).comp
    (hf.prodMk_nhds (tendsto_const_nhds (x := d.snd)))

private theorem reflect_add_smul (x d : V) (t : ℝ) :
    socReflect (x + t • d) = socReflect x + t • socReflect d := by
  simp [WithLp.ext_iff, socReflect, add_comm]

private theorem tendsto_reflect {a : ℕ → V} {x : V} (ha : Tendsto a atTop (𝓝 x)) :
    Tendsto (fun n => socReflect (a n)) atTop (𝓝 (socReflect x)) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.tendsto _).comp
    ((((WithLp.continuous_fst 2 ℝ E).tendsto _).comp ha).prodMk_nhds
      (((WithLp.continuous_snd 2 ℝ E).tendsto _).comp ha).neg)

private theorem perturb_pair {a b u : V} {t k : ℝ} (hab : (a, b) ∈ Ω) (ha : 0 < a.fst)
    (hs : (a + t • u).fst - ‖(a + t • u).snd‖ = a.fst - ‖a.snd‖)
    (hk : 0 < 1 + t * k) :
    (a + t • u, b + t • (k • b + ((1 + t * k) * (b.fst / a.fst)) • socReflect u)) ∈ Ω := by
  have hm : a + t • u ∈ secondOrderCone E :=
    (mem_secondOrderCone _).mpr (sub_nonneg.mp
      ((sub_nonneg.mpr ((mem_secondOrderCone a).mp hab.1)).trans hs.ge))
  by_cases hb : b = 0
  · simp [hb]
    exact ⟨hm, (secondOrderCone E).zero_mem, inner_zero_right _⟩
  have hp := soc_pos_of_ne_zero hab.2.1 hb
  obtain ⟨he, _, hb'⟩ := socComplementarity_boundary hab ha hp
  have he' := sub_eq_zero.mp (hs.trans (sub_eq_zero.mpr he))
  have hEq : b + t • (k • b + ((1 + t * k) * (b.fst / a.fst)) • socReflect u) =
      ((1 + t * k) * (b.fst / a.fst)) • socReflect (a + t • u) := by
    rw [reflect_add_smul]
    linear_combination (norm := module) (1 + t * k) • hb'
  rw [hEq]
  refine ⟨hm, (secondOrderCone E).smul_mem ?_ (mul_pos hk (div_pos hp ha)).le, ?_⟩
  · rw [mem_secondOrderCone]
    change ‖-(a + t • u).snd‖ ≤ (a + t • u).fst
    rw [norm_neg, he']
  · rw [real_inner_comm, real_inner_smul_left, socReflect_inner, he',
      real_inner_self_eq_norm_sq, sq, sub_self, mul_zero]

private theorem clarke_boundary_velocity {x y d : V} (h : (x, y) ∈ Ω)
    (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst) (hd : ⟪socReflect x, d⟫ = 0) (k : ℝ) :
    (d, k • y + (y.fst / x.fst) • socReflect d) ∈ clarkeTangentConeAt Ω (x, y) := by
  refine ⟨h, fun z hz hmem t ht => ?_⟩
  have ht₀ := (tendsto_nhdsWithin_iff.mp ht).1
  have hu := tendsto_slackVelocity hx hp hd hz.fst_nhds ht₀
  have ha := ((WithLp.continuous_fst 2 ℝ E).tendsto _).comp hz.fst_nhds
  have hb := ((WithLp.continuous_fst 2 ℝ E).tendsto _).comp hz.snd_nhds
  have hs := (((WithLp.continuous_snd 2 ℝ E).tendsto _).comp hz.fst_nhds).norm
  have hk := (tendsto_const_nhds (x := (1 : ℝ))).add (ht₀.mul_const k)
  rw [zero_mul, add_zero] at hk
  have hw := (hz.snd_nhds.const_smul k).add
    ((hk.mul (hb.div ha hp.ne')).smul (tendsto_reflect hu))
  rw [one_mul] at hw
  refine ⟨_, hu.prodMk_nhds hw, ?_⟩
  filter_upwards [ha.eventually_const_lt hp, hs.eventually_const_lt (hx ▸ hp),
    hk.eventually_const_lt one_pos] with n hn hs' hk'
  exact perturb_pair (hmem n) hn (slack_preserved hs' d (t n)) hk'

variable [CompleteSpace E]

/-- Near an interior point paired with zero, the first component is free. -/
theorem mem_clarkeTangentConeAt_socComplementaritySet_interior_left {x : V}
    (hx : ‖x.snd‖ < x.fst) (d w : V) :
    (d, w) ∈ clarkeTangentConeAt Ω (x, 0) ↔ w = 0 := by
  constructor
  · exact fun h => (mem_posTangentConeAt_socComplementaritySet_interior_left hx d w).mp
      (clarkeTangentConeAt_subset_posTangentConeAt _ _ h)
  rintro rfl
  have hi := (mem_interior_secondOrderCone x).mpr hx
  refine ⟨⟨interior_subset hi, (secondOrderCone E).zero_mem, inner_zero_right _⟩,
    fun z hz hmem t ht => ⟨fun _ => (d, 0), tendsto_const_nhds, ?_⟩⟩
  have hlim : Tendsto (fun n => (z n).1 + t n • d) atTop (𝓝 x) := by
    simpa using hz.fst_nhds.add ((tendsto_nhdsWithin_iff.mp ht).1.smul_const d)
  filter_upwards [hz.fst_nhds.eventually (isOpen_interior.mem_nhds hi),
    hlim.eventually (mem_interior_iff_mem_nhds.mp hi)] with n hn hn'
  have hy := interior_zero (hmem n) ((mem_interior_secondOrderCone _).mp hn)
  change ((z n).1 + t n • d, (z n).2 + t n • (0 : V)) ∈ Ω
  rw [hy, smul_zero, add_zero]
  exact ⟨hn', (secondOrderCone E).zero_mem, inner_zero_right _⟩

/-- Near zero paired with an interior point, the second component is free. -/
theorem mem_clarkeTangentConeAt_socComplementaritySet_interior_right {y : V}
    (hy : ‖y.snd‖ < y.fst) (d w : V) :
    (d, w) ∈ clarkeTangentConeAt Ω (0, y) ↔ d = 0 := by
  rw [mem_clarkeTangentConeAt_socComplementaritySet_swap y 0 w d,
    mem_clarkeTangentConeAt_socComplementaritySet_interior_left hy]

/-- At two nonzero points every contingent direction is a Clarke direction. -/
theorem mem_clarkeTangentConeAt_socComplementaritySet_both {x y : V} (hxy : (x, y) ∈ Ω)
    (hx : 0 < x.fst) (hy : 0 < y.fst) (d w : V) :
    (d, w) ∈ clarkeTangentConeAt Ω (x, y) ↔
      ⟪d, y⟫ = 0 ∧ ⟪w, x⟫ = 0 ∧ ∃ c : ℝ, x.fst • socReflect w - y.fst • d = c • x := by
  constructor
  · exact fun h => (mem_posTangentConeAt_socComplementaritySet_both hxy hx hy d w).mp
      (clarkeTangentConeAt_subset_posTangentConeAt _ _ h)
  rintro ⟨hd, _, c, hc⟩
  obtain ⟨hxb, _, he⟩ := socComplementarity_boundary hxy hx hy
  rw [he, real_inner_smul_right, real_inner_comm, mul_eq_zero_iff_left (div_pos hy hx).ne'] at hd
  have hw : w = (c / y.fst) • y + (y.fst / x.fst) • socReflect d := by
    have href : x.fst • w - y.fst • socReflect d = c • socReflect x := by
      have h := congrArg socReflect hc
      simpa [WithLp.ext_iff, Prod.ext_iff, socReflect, sub_eq_add_neg, add_comm] using h
    apply smul_right_injective V hx.ne'
    have hs : (x.fst * (c / y.fst)) • y = c • socReflect x := by
      conv_lhs => arg 2; rw [he]
      rw [smul_smul, show x.fst * (c / y.fst) * (y.fst / x.fst) = c by field_simp]
    dsimp only
    rw [smul_add, smul_smul, hs, smul_smul, mul_div_cancel₀ _ hx.ne']
    exact sub_eq_iff_eq_add.mp href
  rw [hw]
  exact clarke_boundary_velocity hxy hxb hx hd _

/-- At a nonzero boundary point paired with zero, Clarke directions move only
along the boundary. The two branches of the contingent cone exclude each
other's transverse directions. -/
theorem mem_clarkeTangentConeAt_socComplementaritySet_left {x : V}
    (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst) (d w : V) :
    (d, w) ∈ clarkeTangentConeAt Ω (x, 0) ↔ ⟪socReflect x, d⟫ = 0 ∧ w = 0 := by
  constructor
  · intro h
    have hi : ⟪socReflect x, socUnit E⟫ = x.fst := by simp [socReflect, socUnit]
    have ht := (mem_posTangentConeAt_socComplementaritySet_left hx hp d w).mp
      (clarkeTangentConeAt_subset_posTangentConeAt _ _ h)
    have hn : 0 ≤ ⟪socReflect x, d⟫ := ht.elim
      (fun h => (mem_posTangentConeAt_soc_boundary hx hp _).mp h.1) (fun h => h.1.ge)
    have hu : (socUnit E, 0) ∈ posTangentConeAt Ω (x, 0) :=
      (mem_posTangentConeAt_socComplementaritySet_left hx hp _ _).mpr
        (.inl ⟨(mem_posTangentConeAt_soc_boundary hx hp _).mpr (hi.symm ▸ hp.le), rfl⟩)
    have hw := add_mem_posTangentConeAt_of_mem_clarkeTangentConeAt hu h
    rw [Prod.mk_add_mk, zero_add, mem_posTangentConeAt_socComplementaritySet_left hx hp,
      inner_add_right, hi, or_iff_left (fun h => (add_pos_of_pos_of_nonneg hp hn).ne' h.1)] at hw
    have hr : (0, socReflect x) ∈ posTangentConeAt Ω (x, 0) :=
      (mem_posTangentConeAt_socComplementaritySet_left hx hp _ _).mpr
        (.inr ⟨inner_zero_right _, 1, one_pos.le, (one_smul _ _).symm⟩)
    have hd := add_mem_posTangentConeAt_of_mem_clarkeTangentConeAt hr h
    have hne : socReflect x ≠ 0 := fun e => hp.ne' (congrArg WithLp.fst e)
    rw [Prod.mk_add_mk, zero_add, hw.2, add_zero,
      mem_posTangentConeAt_socComplementaritySet_left hx hp,
      or_iff_right (fun h => hne h.2)] at hd
    exact ⟨hd.1, hw.2⟩
  · rintro ⟨hd, rfl⟩
    have h : (x, 0) ∈ Ω :=
      ⟨(mem_secondOrderCone _).mpr hx.ge, (secondOrderCone E).zero_mem, inner_zero_right _⟩
    simpa using clarke_boundary_velocity h hx hp hd 0

/-- The reflected hyperplane criterion with the first point at zero. -/
theorem mem_clarkeTangentConeAt_socComplementaritySet_right {y : V}
    (hy : y.fst = ‖y.snd‖) (hp : 0 < y.fst) (d w : V) :
    (d, w) ∈ clarkeTangentConeAt Ω (0, y) ↔ ⟪socReflect y, w⟫ = 0 ∧ d = 0 := by
  rw [mem_clarkeTangentConeAt_socComplementaritySet_swap y 0 w d,
    mem_clarkeTangentConeAt_socComplementaritySet_left hy hp]

private theorem zero_clarke_snd {d w : V} (h : (d, w) ∈ clarkeTangentConeAt Ω (0, 0)) :
    w = 0 := by
  have hd := (mem_posTangentConeAt_socComplementaritySet_zero d w).mp
    (clarkeTangentConeAt_subset_posTangentConeAt _ _ h)
  have hu : (socUnit E, 0) ∈ posTangentConeAt Ω (0, 0) :=
    (mem_posTangentConeAt_socComplementaritySet_zero _ _).mpr
      ⟨by simp [socUnit], (secondOrderCone E).zero_mem, inner_zero_right _⟩
  have hw := add_mem_posTangentConeAt_of_mem_clarkeTangentConeAt hu h
  rw [Prod.mk_add_mk, zero_add, mem_posTangentConeAt_socComplementaritySet_zero] at hw
  apply interior_zero hw
  simpa [socUnit] using (lt_add_of_pos_of_le one_pos ((mem_secondOrderCone d).mp hd.1))

/-- At the vertex no nonzero direction works from both interior axes. -/
theorem mem_clarkeTangentConeAt_socComplementaritySet_zero (d w : V) :
    (d, w) ∈ clarkeTangentConeAt Ω (0, 0) ↔ d = 0 ∧ w = 0 := by
  constructor
  · exact fun h => ⟨zero_clarke_snd (swap_clarke h), zero_clarke_snd h⟩
  rintro ⟨rfl, rfl⟩
  refine ⟨⟨(secondOrderCone E).zero_mem, (secondOrderCone E).zero_mem, inner_zero_right _⟩,
    fun z _ hmem _ _ => ⟨fun _ => 0, tendsto_const_nhds, .of_forall fun n => ?_⟩⟩
  simpa using hmem n

/-- For a feasible SOC complementarity pair the Clarke tangent consists exactly
of the contingent directions whose negatives are also contingent. -/
theorem clarkeTangentConeAt_socComplementaritySet {x y : V} (hxy : (x, y) ∈ Ω) :
    clarkeTangentConeAt Ω (x, y) =
      {d | d ∈ posTangentConeAt Ω (x, y) ∧ -d ∈ posTangentConeAt Ω (x, y)} := by
  change clarkeTangentConeAt Ω (x, y) = socTangentLineality x y
  ext ⟨d, w⟩
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y
      rw [mem_clarkeTangentConeAt_socComplementaritySet_zero, mem_socTangentLineality_zero]
    rcases ((mem_secondOrderCone y).mp hxy.2.1).lt_or_eq with hi | he
    · rw [mem_clarkeTangentConeAt_socComplementaritySet_interior_right hi,
        mem_socTangentLineality_interior_right hi]
    have hp := soc_pos_of_ne_zero hxy.2.1 hy
    rw [mem_clarkeTangentConeAt_socComplementaritySet_right he.symm hp,
      mem_socTangentLineality_right he.symm hp, and_comm]
  have hp := soc_pos_of_ne_zero hxy.1 hx
  by_cases hy : y = 0
  · subst y
    rcases ((mem_secondOrderCone x).mp hxy.1).lt_or_eq with hi | he
    · rw [mem_clarkeTangentConeAt_socComplementaritySet_interior_left hi,
        mem_socTangentLineality_interior_left hi]
    rw [mem_clarkeTangentConeAt_socComplementaritySet_left he.symm hp,
      mem_socTangentLineality_left he.symm hp]
  have hq := soc_pos_of_ne_zero hxy.2.1 hy
  rw [mem_clarkeTangentConeAt_socComplementaritySet_both hxy hp hq,
    mem_socTangentLineality_both hxy hp hq]

end Optimlib
