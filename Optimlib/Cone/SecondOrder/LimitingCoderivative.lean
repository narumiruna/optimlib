/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.RegularCoderivative

/-!
# Limiting coderivative of the Lorentz cone projection away from zero

Outrata and Sun (2008), Theorem 2(i)–(iii) and Theorem 3. At each nonzero
boundary point the two adjacent smooth regions contribute two endpoints.
The regular coderivative fills the segment only for a nonnegative frame pairing.
No lower bound on the spatial dimension is needed: the nonzero boundary cases
already imply a nonzero spatial component.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter NormedSpace
open scoped RealInnerProductSpace Topology

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

private theorem tendsto_normalized_snd {a : ℕ → V} {z : V} (ha : Tendsto a atTop (𝓝 z))
    (hz : 0 < ‖z.snd‖) :
    Tendsto (fun n => normalize (a n).snd) atTop (𝓝 (normalize z.snd)) := by
  have h := ((WithLp.continuous_snd 2 ℝ E).tendsto _).comp ha
  exact (h.norm.inv₀ hz.ne').smul h

private theorem tendsto_frame_max {a : ℕ → E} {w : E} (ha : Tendsto a atTop (𝓝 w)) :
    Tendsto (fun n => socFrameMax (a n)) atTop (𝓝 (socFrameMax w)) := by
  exact (((WithLp.prod_continuous_toLp 2 ℝ E).tendsto _).comp
    (tendsto_const_nhds.prodMk_nhds ha)).const_smul (1 / 2 : ℝ)

private theorem tendsto_mixed {a c : ℕ → V} {z v : V} (ha : Tendsto a atTop (𝓝 z))
    (hc : Tendsto c atTop (𝓝 v)) (hz : 0 < ‖z.snd‖) :
    Tendsto (fun n => socProjectionMixedDeriv (normalize (a n).snd)
      (((a n).fst + ‖(a n).snd‖) / (2 * ‖(a n).snd‖)) (c n)) atTop
      (𝓝 (socProjectionMixedDeriv (normalize z.snd) ((z.fst + ‖z.snd‖) / (2 * ‖z.snd‖)) v)) := by
  have hw := tendsto_normalized_snd ha hz
  have hr := (((WithLp.continuous_snd 2 ℝ E).tendsto _).comp ha).norm
  have ht := ((((WithLp.continuous_fst 2 ℝ E).tendsto _).comp ha).add hr).div
    (hr.const_mul 2) (by positivity)
  have hf := ((WithLp.continuous_fst 2 ℝ E).tendsto _).comp hc
  have hs := ((WithLp.continuous_snd 2 ℝ E).tendsto _).comp hc
  have hi := hw.inner (𝕜 := ℝ) hs
  exact ((hf.add hi).smul (tendsto_frame_max hw)).add
    (((WithLp.prod_continuous_toLp 2 ℝ E).tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds (ht.smul (hs.sub (hi.smul hw)))))

variable [FiniteDimensional ℝ E]

theorem socProjectionRegularCoderivative_subset_limiting (z v : V) :
    socProjectionRegularCoderivative z v ⊆ socProjectionLimitingCoderivative z v := by
  intro u hu
  exact (mem_socProjectionLimitingCoderivative_iff z u v).mpr
    ⟨_, _, _, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, fun _ => hu⟩

theorem mem_socProjectionLimitingCoderivative_interior {z : V} (hz : ‖z.snd‖ < z.fst)
    (u v : V) : u ∈ socProjectionLimitingCoderivative z v ↔ u = v := by
  refine ⟨?_, fun h => socProjectionRegularCoderivative_subset_limiting z v
    ((mem_socProjectionRegularCoderivative_interior hz u v).mpr h)⟩
  rw [mem_socProjectionLimitingCoderivative_iff]
  rintro ⟨a, b, c, ha, hb, hc, hm⟩
  apply tendsto_nhds_unique_of_eventuallyEq hb hc
  have hf := ((WithLp.continuous_fst 2 ℝ E).tendsto _).comp ha
  have hr := (((WithLp.continuous_snd 2 ℝ E).tendsto _).comp ha).norm
  filter_upwards [hr.eventually_lt hf hz] with n hn
  exact (mem_socProjectionRegularCoderivative_interior (z := a n) hn _ _).mp (hm n)

theorem mem_socProjectionLimitingCoderivative_neg_interior {z : V} (hz : z.fst < -‖z.snd‖)
    (u v : V) : u ∈ socProjectionLimitingCoderivative z v ↔ u = 0 := by
  refine ⟨?_, fun h => socProjectionRegularCoderivative_subset_limiting z v
    ((mem_socProjectionRegularCoderivative_neg_interior hz u v).mpr h)⟩
  rw [mem_socProjectionLimitingCoderivative_iff]
  rintro ⟨a, b, c, ha, hb, hc, hm⟩
  apply tendsto_nhds_unique_of_eventuallyEq hb tendsto_const_nhds
  have hf := ((WithLp.continuous_fst 2 ℝ E).tendsto _).comp ha
  have hr := (((WithLp.continuous_snd 2 ℝ E).tendsto _).comp ha).norm
  filter_upwards [hf.eventually_lt hr.neg hz] with n hn
  exact (mem_socProjectionRegularCoderivative_neg_interior (z := a n) hn _ _).mp (hm n)

theorem mem_socProjectionLimitingCoderivative_middle {z : V}
    (hl : -‖z.snd‖ < z.fst) (hu : z.fst < ‖z.snd‖) (u v : V) :
    u ∈ socProjectionLimitingCoderivative z v ↔
      u = socProjectionMixedDeriv (normalize z.snd) ((z.fst + ‖z.snd‖) / (2 * ‖z.snd‖)) v := by
  refine ⟨?_, fun h => socProjectionRegularCoderivative_subset_limiting z v
    ((mem_socProjectionRegularCoderivative_middle hl hu u v).mpr h)⟩
  rw [mem_socProjectionLimitingCoderivative_iff]
  rintro ⟨a, b, c, ha, hb, hc, hm⟩
  apply tendsto_nhds_unique_of_eventuallyEq hb (tendsto_mixed ha hc (by linarith))
  have hf := ((WithLp.continuous_fst 2 ℝ E).tendsto _).comp ha
  have hr := (((WithLp.continuous_snd 2 ℝ E).tendsto _).comp ha).norm
  filter_upwards [hr.neg.eventually_lt hf hl, hf.eventually_lt hr hu] with n h₁ h₂
  exact (mem_socProjectionRegularCoderivative_middle (z := a n) h₁ h₂ _ _).mp (hm n)

/-- Outrata and Sun, Theorem 2(i): the smooth derivative is its own adjoint. -/
theorem mem_socProjectionLimitingCoderivative_smooth {z : V}
    (hp : z.fst ≠ ‖z.snd‖) (hn : z.fst ≠ -‖z.snd‖) (u v : V) :
    u ∈ socProjectionLimitingCoderivative z v ↔ u = socProjectionDirectionalDeriv z v := by
  rw [← mem_socProjectionRegularCoderivative_smooth hp hn]
  rcases hp.lt_or_gt with hu | hu
  · rcases hn.lt_or_gt with hl | hl
    · rw [mem_socProjectionLimitingCoderivative_neg_interior hl,
        mem_socProjectionRegularCoderivative_neg_interior hl]
    · rw [mem_socProjectionLimitingCoderivative_middle hl hu,
        mem_socProjectionRegularCoderivative_middle hl hu]
  · rw [mem_socProjectionLimitingCoderivative_interior hu,
      mem_socProjectionRegularCoderivative_interior hu]

/- Approach a boundary point by changing only its scalar coordinate. -/
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem scalar_seq {z : V} {s : Set ℝ} (hz : z.fst ∈ closure s) :
    ∃ a : ℕ → V, Tendsto a atTop (𝓝 z) ∧ ∀ n, (a n).fst ∈ s ∧ (a n).snd = z.snd := by
  obtain ⟨t, ht, h⟩ := mem_closure_iff_seq_limit.mp hz
  exact ⟨fun n => WithLp.toLp 2 (t n, z.snd),
    ((WithLp.prod_continuous_toLp 2 ℝ E).tendsto _).comp (h.prodMk_nhds tendsto_const_nhds),
    fun n => ⟨ht n, rfl⟩⟩

private theorem mixed_mem_limiting {z : V} (hr : 0 < ‖z.snd‖)
    (hl : -‖z.snd‖ ≤ z.fst) (hu : z.fst ≤ ‖z.snd‖) (v : V) :
    socProjectionMixedDeriv (normalize z.snd) ((z.fst + ‖z.snd‖) / (2 * ‖z.snd‖)) v ∈
      socProjectionLimitingCoderivative z v := by
  obtain ⟨a, ha, hs⟩ := scalar_seq (z := z) (s := Set.Ioo (-‖z.snd‖) ‖z.snd‖)
    (by rw [closure_Ioo (by linarith)]; exact ⟨hl, hu⟩)
  rw [mem_socProjectionLimitingCoderivative_iff]
  refine ⟨a, _, _, ha, tendsto_mixed ha tendsto_const_nhds hr, tendsto_const_nhds, fun n => ?_⟩
  obtain ⟨⟨h₁, h₂⟩, he⟩ := hs n
  exact (mem_socProjectionRegularCoderivative_middle (z := a n) (by rwa [he])
    (by rwa [he]) _ _).mpr rfl

/- Each frame has scalar coordinate 1/2, so the coefficient of a point on its ray
is recovered continuously, without extracting a second subsequence. -/
omit [FiniteDimensional ℝ E] in
private theorem frame_limit {a b c : ℕ → V} {x y d : V}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) (hc : Tendsto c atTop (𝓝 d))
    (hf : ∀ n, (c n).fst = 1 / 2)
    (h : ∃ᶠ n in atTop, (∃ r : ℝ, 0 ≤ r ∧ a n = r • c n) ∧ 0 ≤ ⟪b n, c n⟫) :
    (∃ r : ℝ, 0 ≤ r ∧ x = r • d) ∧ 0 ≤ ⟪y, d⟫ := by
  have hr := (((WithLp.continuous_fst 2 ℝ E).tendsto _).comp ha).const_mul 2
  have he : ∃ᶠ n in atTop, 0 ≤ 2 * (a n).fst ∧ a n = (2 * (a n).fst) • c n := by
    refine h.mono fun n hn => ?_
    obtain ⟨r, hr, he⟩ := hn.1
    rw [he, WithLp.smul_fst, hf, smul_eq_mul, show 2 * (r * (1 / 2)) = r by ring]
    exact ⟨hr, rfl⟩
  exact ⟨⟨_, ge_of_tendsto_of_frequently hr (he.mono fun _ hi => hi.1),
    tendsto_nhds_unique_of_frequently_eq ha (hr.smul hc) (he.mono fun _ hi => hi.2)⟩,
    ge_of_tendsto_of_frequently (hb.inner hc) (h.mono fun _ hi => hi.2)⟩

/-- Theorem 2(ii): the two smooth limits and the regular coderivative on the cone boundary. -/
theorem mem_socProjectionLimitingCoderivative_boundary {z : V}
    (hz : z.fst = ‖z.snd‖) (hp : 0 < z.fst) (u v : V) :
    u ∈ socProjectionLimitingCoderivative z v ↔
      u = v ∨ u = socProjectionMixedDeriv (normalize z.snd) 1 v ∨
        u ∈ socProjectionRegularCoderivative z v := by
  have hr : 0 < ‖z.snd‖ := hz ▸ hp
  have ht : (z.fst + ‖z.snd‖) / (2 * ‖z.snd‖) = 1 := by
    rw [hz, ← two_mul, div_self (by positivity)]
  constructor
  · rw [mem_socProjectionLimitingCoderivative_iff]
    rintro ⟨a, b, c, ha, hb, hc, hm⟩
    have hf := ((WithLp.continuous_fst 2 ℝ E).tendsto _).comp ha
    have hs : ∀ᶠ n in atTop, b n = c n ∨ b n = socProjectionMixedDeriv
        (normalize (a n).snd) (((a n).fst + ‖(a n).snd‖) / (2 * ‖(a n).snd‖)) (c n) ∨
        (∃ r : ℝ, 0 ≤ r ∧ c n - b n = r • socFrameMin (normalize (a n).snd)) ∧
          0 ≤ ⟪b n, socFrameMin (normalize (a n).snd)⟫ := by
      filter_upwards [hf.eventually_const_lt hp] with n hn
      change 0 < (a n).fst at hn
      rcases lt_trichotomy (a n).fst ‖(a n).snd‖ with h | h | h
      · exact Or.inr (Or.inl ((mem_socProjectionRegularCoderivative_middle
          (by linarith) h _ _).mp (hm n)))
      · exact Or.inr (Or.inr ((mem_socProjectionRegularCoderivative_boundary h hn _ _).mp (hm n)))
      · exact Or.inl ((mem_socProjectionRegularCoderivative_interior h _ _).mp (hm n))
    have h := hs.frequently
    rw [frequently_or_distrib, frequently_or_distrib] at h
    rcases h with h | h | h
    · exact Or.inl (tendsto_nhds_unique_of_frequently_eq hb hc h)
    · rw [← ht]
      exact Or.inr (Or.inl (tendsto_nhds_unique_of_frequently_eq hb (tendsto_mixed ha hc hr) h))
    · right; right
      rw [mem_socProjectionRegularCoderivative_boundary hz hp]
      exact frame_limit (hc.sub hb) hb (tendsto_frame_max (tendsto_normalized_snd ha hr).neg)
        (fun _ => by simp [socFrameMax]) h
  · rintro (rfl | rfl | h)
    · obtain ⟨a, ha, hs⟩ := scalar_seq (z := z) (s := Set.Ioi ‖z.snd‖)
        (by rw [closure_Ioi]; exact hz.ge)
      rw [mem_socProjectionLimitingCoderivative_iff]
      refine ⟨a, _, _, ha, tendsto_const_nhds, tendsto_const_nhds, fun n => ?_⟩
      exact (mem_socProjectionRegularCoderivative_interior (z := a n)
        (by rw [(hs n).2]; exact (hs n).1) _ _).mpr rfl
    · rw [← ht]
      exact mixed_mem_limiting hr (by linarith) hz.le v
    · exact socProjectionRegularCoderivative_subset_limiting z v h

/-- Theorem 2(iii): the two smooth limits and the regular coderivative on the negative boundary. -/
theorem mem_socProjectionLimitingCoderivative_neg_boundary {z : V}
    (hz : z.fst = -‖z.snd‖) (hp : z.fst < 0) (u v : V) :
    u ∈ socProjectionLimitingCoderivative z v ↔
      u = 0 ∨ u = socProjectionMixedDeriv (normalize z.snd) 0 v ∨
        u ∈ socProjectionRegularCoderivative z v := by
  have hr : 0 < ‖z.snd‖ := by linarith
  have ht : (z.fst + ‖z.snd‖) / (2 * ‖z.snd‖) = 0 := by
    rw [hz, neg_add_cancel, zero_div]
  constructor
  · rw [mem_socProjectionLimitingCoderivative_iff]
    rintro ⟨a, b, c, ha, hb, hc, hm⟩
    have hf := ((WithLp.continuous_fst 2 ℝ E).tendsto _).comp ha
    have hs : ∀ᶠ n in atTop, b n = 0 ∨ b n = socProjectionMixedDeriv
        (normalize (a n).snd) (((a n).fst + ‖(a n).snd‖) / (2 * ‖(a n).snd‖)) (c n) ∨
        (∃ r : ℝ, 0 ≤ r ∧ b n = r • socFrameMax (normalize (a n).snd)) ∧
          0 ≤ ⟪c n - b n, socFrameMax (normalize (a n).snd)⟫ := by
      filter_upwards [hf.eventually_lt_const hp] with n hn
      change (a n).fst < 0 at hn
      rcases lt_trichotomy (a n).fst (-‖(a n).snd‖) with h | h | h
      · exact Or.inl ((mem_socProjectionRegularCoderivative_neg_interior h _ _).mp (hm n))
      · exact Or.inr (Or.inr ((mem_socProjectionRegularCoderivative_neg_boundary h hn _ _).mp
          (hm n)))
      · exact Or.inr (Or.inl ((mem_socProjectionRegularCoderivative_middle h
          (by linarith) _ _).mp (hm n)))
    have h := hs.frequently
    rw [frequently_or_distrib, frequently_or_distrib] at h
    rcases h with h | h | h
    · exact Or.inl (tendsto_nhds_unique_of_frequently_eq hb tendsto_const_nhds h)
    · rw [← ht]
      exact Or.inr (Or.inl (tendsto_nhds_unique_of_frequently_eq hb (tendsto_mixed ha hc hr) h))
    · right; right
      rw [mem_socProjectionRegularCoderivative_neg_boundary hz hp]
      exact frame_limit hb (hc.sub hb) (tendsto_frame_max (tendsto_normalized_snd ha hr))
        (fun _ => by simp [socFrameMax]) h
  · rintro (rfl | rfl | h)
    · obtain ⟨a, ha, hs⟩ := scalar_seq (z := z) (s := Set.Iio (-‖z.snd‖))
        (by rw [closure_Iio]; exact hz.le)
      rw [mem_socProjectionLimitingCoderivative_iff]
      refine ⟨a, _, _, ha, tendsto_const_nhds, tendsto_const_nhds, fun n => ?_⟩
      exact (mem_socProjectionRegularCoderivative_neg_interior (z := a n)
        (by rw [(hs n).2]; exact (hs n).1) _ _).mpr rfl
    · rw [← ht]
      exact mixed_mem_limiting hr hz.ge (by linarith) v
    · exact socProjectionRegularCoderivative_subset_limiting z v h

omit [FiniteDimensional ℝ E] in
private theorem frame_segment_iff {c : V} (hc : ‖c‖ ^ 2 = 1 / 2) (x v : V)
    (hv : 0 ≤ ⟪v, c⟫) :
    (∃ r : ℝ, 0 ≤ r ∧ x = r • c) ∧ 0 ≤ ⟪v - x, c⟫ ↔
      x ∈ segment ℝ 0 ((2 * ⟪v, c⟫) • c) := by
  have hcc : ⟪c, c⟫ = 1 / 2 := (real_inner_self_eq_norm_sq c).trans hc
  have hi := Set.image_mul_right_Icc (zero_le_one' ℝ) (mul_nonneg zero_le_two hv)
  rw [zero_mul, one_mul] at hi
  have he : segment ℝ 0 ((2 * ⟪v, c⟫) • c) = (fun r : ℝ => r • c) '' Set.Icc 0 (2 * ⟪v, c⟫) := by
    rw [segment_eq_image', ← hi, Set.image_image]
    simp only [sub_zero, zero_add, smul_smul]
  rw [he]
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, hh⟩
    rw [inner_sub_left, real_inner_smul_left, hcc] at hh
    exact ⟨r, ⟨hr, by linarith⟩, rfl⟩
  · rintro ⟨r, ⟨hr, hs⟩, rfl⟩
    refine ⟨⟨r, hr, rfl⟩, ?_⟩
    rw [inner_sub_left, real_inner_smul_left, hcc]
    linarith

omit [FiniteDimensional ℝ E] in
private theorem frame_nonneg {x v c : V}
    (h : (∃ r : ℝ, 0 ≤ r ∧ x = r • c) ∧ 0 ≤ ⟪v - x, c⟫) : 0 ≤ ⟪v, c⟫ := by
  obtain ⟨⟨r, hr, rfl⟩, hv⟩ := h
  rw [inner_sub_left, real_inner_smul_left, sub_nonneg] at hv
  exact (mul_nonneg hr real_inner_self_nonneg).trans hv

omit [FiniteDimensional ℝ E] in
private theorem sub_mem_frame_segment (u v w : V) :
    v - u ∈ segment ℝ 0 w ↔ u ∈ segment ℝ v (v - w) := by
  rw [segment_eq_image', segment_eq_image']
  simp only [sub_zero, zero_add, sub_right_comm v w v, sub_self, zero_sub, smul_neg,
    ← sub_eq_add_neg, Set.mem_image]
  exact exists_congr fun _ => and_congr_right fun _ => by
    rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add', eq_comm]

/-- Theorem 3(i), nonnegative pairing: all points of the segment occur. -/
theorem socProjectionLimitingCoderivative_boundary_of_nonneg {z : V}
    (hz : z.fst = ‖z.snd‖) (hp : 0 < z.fst) (v : V)
    (hv : 0 ≤ ⟪v, socFrameMin (normalize z.snd)⟫) :
    socProjectionLimitingCoderivative z v =
      segment ℝ v (socProjectionMixedDeriv (normalize z.snd) 1 v) := by
  have hr : 0 < ‖z.snd‖ := hz ▸ hp
  have hc := norm_socFrameMin_sq (norm_normalize (norm_pos_iff.mp hr))
  ext u
  have h := frame_segment_iff hc (v - u) v hv
  rw [sub_sub_cancel, sub_mem_frame_segment] at h
  rw [mem_socProjectionLimitingCoderivative_boundary hz hp,
    mem_socProjectionRegularCoderivative_boundary hz hp, h, socProjectionMixedDeriv_one]
  rw [or_iff_right_of_imp (by rintro rfl; exact Or.inr (left_mem_segment _ _ _)),
    or_iff_right_of_imp (by rintro rfl; exact right_mem_segment _ _ _)]

/-- Theorem 3(i), negative pairing: only the two smooth limits occur. -/
theorem socProjectionLimitingCoderivative_boundary_of_neg {z : V}
    (hz : z.fst = ‖z.snd‖) (hp : 0 < z.fst) (v : V)
    (hv : ⟪v, socFrameMin (normalize z.snd)⟫ < 0) :
    socProjectionLimitingCoderivative z v =
      {v, socProjectionMixedDeriv (normalize z.snd) 1 v} := by
  ext u
  rw [mem_socProjectionLimitingCoderivative_boundary hz hp,
    mem_socProjectionRegularCoderivative_boundary hz hp, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine or_congr_right (or_iff_left_of_imp fun h => ?_)
  have hh := frame_nonneg (x := v - u) (v := v) (c := socFrameMin (normalize z.snd))
    (by rwa [sub_sub_cancel])
  exact (hv.not_ge hh).elim

/-- Theorem 3(ii), nonnegative pairing: all points of the segment occur. -/
theorem socProjectionLimitingCoderivative_neg_boundary_of_nonneg {z : V}
    (hz : z.fst = -‖z.snd‖) (hp : z.fst < 0) (v : V)
    (hv : 0 ≤ ⟪v, socFrameMax (normalize z.snd)⟫) :
    socProjectionLimitingCoderivative z v =
      segment ℝ 0 (socProjectionMixedDeriv (normalize z.snd) 0 v) := by
  have hr : 0 < ‖z.snd‖ := by linarith
  have hc := norm_socFrameMax_sq (norm_normalize (norm_pos_iff.mp hr))
  ext u
  rw [mem_socProjectionLimitingCoderivative_neg_boundary hz hp,
    mem_socProjectionRegularCoderivative_neg_boundary hz hp, frame_segment_iff hc u v hv,
    socProjectionMixedDeriv_zero]
  rw [or_iff_right_of_imp (by rintro rfl; exact Or.inr (left_mem_segment _ _ _)),
    or_iff_right_of_imp (by rintro rfl; exact right_mem_segment _ _ _)]

/-- Theorem 3(ii), negative pairing: only the two smooth limits occur. -/
theorem socProjectionLimitingCoderivative_neg_boundary_of_neg {z : V}
    (hz : z.fst = -‖z.snd‖) (hp : z.fst < 0) (v : V)
    (hv : ⟪v, socFrameMax (normalize z.snd)⟫ < 0) :
    socProjectionLimitingCoderivative z v =
      {0, socProjectionMixedDeriv (normalize z.snd) 0 v} := by
  ext u
  rw [mem_socProjectionLimitingCoderivative_neg_boundary hz hp,
    mem_socProjectionRegularCoderivative_neg_boundary hz hp, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact or_congr_right (or_iff_left_of_imp fun h => (hv.not_ge (frame_nonneg h)).elim)

end Optimlib
