/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Variational.NormalLimit

/-!
# Limiting normals to an intersection

A small step along a regular normal gives a local projection estimate. A squared penalty
for the difference of two points then gives separate normals with approximately the desired
sum. Normalizing before taking limits rules out unbounded cancellation under the qualification.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology RealInnerProductSpace Pointwise

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {S T : Set H} {x v : H}

/-- Each one-point minimization in the penalty problem gives a quadratic upper bound
on the normal pairing. -/
private theorem regular_of_min_quadratics {a b u : H} {c : ℝ} (ha : a ∈ S)
    (h : ∀ z ∈ S, c * ‖u - a‖ ^ 2 + ‖b - a‖ ^ 2 ≤ c * ‖u - z‖ ^ 2 + ‖b - z‖ ^ 2) :
    c • (u - a) + (b - a) ∈ regularNormalConeAt S a := by
  refine ⟨ha, fun ε hε => ?_⟩
  have ht : Tendsto (fun z => (c + 1) * ‖z - a‖) (𝓝[S] a) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((tendsto_id (x := 𝓝 a)).sub_const a).norm.const_mul (c + 1)
  filter_upwards [ht.eventually_lt_const hε, self_mem_nhdsWithin] with z hz hzS
  have hq := h z hzS
  rw [← sub_sub_sub_cancel_right u z a, ← sub_sub_sub_cancel_right b z a,
    norm_sub_sq_real (u - a), norm_sub_sq_real (b - a)] at hq
  rw [inner_add_left, real_inner_smul_left]
  linarith [mul_le_mul_of_nonneg_right hz.le (norm_nonneg (z - a)),
    mul_nonneg hε.le (norm_nonneg (z - a))]

/-- As the projection weight tends to zero, a subsequence of minimizing pairs converges
to a diagonal pair that does at least as well as the competitor `(x, x)`. -/
private theorem exists_penalty_pair (hS : IsCompact S) (hT : IsCompact T) (hx : x ∈ S ∩ T)
    {u : H} {ρ : ℝ}
    (hclose : ∀ z ∈ S ∩ T, ‖u - z‖ ^ 2 ≤ ‖u - x‖ ^ 2 → ‖z - x‖ < ρ) :
    ∃ a b : H, ‖a - x‖ < ρ ∧ ‖b - x‖ < ρ ∧
      u - a ∈ regularNormalConeAt S a + regularNormalConeAt T b := by
  obtain ⟨c, _, hc, hc₀⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let F (n : ℕ) (p : H × H) := c n * ‖u - p.1‖ ^ 2 + ‖p.2 - p.1‖ ^ 2
  have hK := hS.prod hT
  have hp (n : ℕ) : ∃ p ∈ S ×ˢ T, IsMinOn (F n) (S ×ˢ T) p :=
    hK.exists_isMinOn ⟨(x, x), hx.1, hx.2⟩ (by unfold F; fun_prop)
  choose p hpS hpmin using hp
  have hcomp (n : ℕ) : c n * ‖u - (p n).1‖ ^ 2 + ‖(p n).2 - (p n).1‖ ^ 2 ≤
      c n * ‖u - x‖ ^ 2 := by
    simpa [F] using hpmin n (show (x, x) ∈ S ×ˢ T from ⟨hx.1, hx.2⟩)
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, φ, hφ, ht⟩ := hK.tendsto_subseq hpS
  have h₁ : Tendsto (fun k => (p (φ k)).1) atTop (𝓝 a) := ht.fst_nhds
  have h₂ : Tendsto (fun k => (p (φ k)).2) atTop (𝓝 b) := ht.snd_nhds
  have he : b = a := by
    have hlim := (hc₀.comp hφ.tendsto_atTop).mul_const (‖u - x‖ ^ 2)
    rw [zero_mul] at hlim
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply (sq_nonpos_iff _).mp
    refine le_of_tendsto_of_tendsto ((h₂.sub h₁).norm.pow 2) hlim (.of_forall fun k => ?_)
    exact (le_add_of_nonneg_left (mul_nonneg (hc _).le (sq_nonneg _))).trans (hcomp (φ k))
  subst b
  have hz := hclose a ⟨ha, hb⟩ (le_of_tendsto ((h₁.const_sub u).norm.pow 2)
    (.of_forall fun k => le_of_mul_le_mul_left
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (hcomp (φ k))) (hc _)))
  obtain ⟨k, hak, hbk⟩ := (((h₁.sub_const x).norm.eventually_lt_const hz).and
    ((h₂.sub_const x).norm.eventually_lt_const hz)).exists
  let n := φ k
  let y := (p n).1
  let z := (p n).2
  have hy : c n • (u - y) + (z - y) ∈ regularNormalConeAt S y :=
    regular_of_min_quadratics (hpS n).1 fun w hw => hpmin n
      (show (w, z) ∈ S ×ˢ T from ⟨hw, (hpS n).2⟩)
  have hw : y - z ∈ regularNormalConeAt T z := by
    have h := regular_of_min_quadratics (b := y) (u := u) (c := 0) (hpS n).2 (by
      intro w hw
      rw [norm_sub_rev y w, norm_sub_rev y (p n).2]
      simpa [F, y] using hpmin n (show (y, w) ∈ S ×ˢ T from ⟨(hpS n).1, hw⟩))
    simpa only [zero_smul, zero_add] using h
  have hpos := inv_nonneg.mpr (hc n).le
  refine ⟨y, z, hak, hbk, Set.mem_add.mpr ⟨_, smul_mem_regularNormalConeAt hpos hy,
    _, smul_mem_regularNormalConeAt hpos hw, ?_⟩⟩
  rw [← smul_add, add_assoc, sub_add_sub_cancel, sub_self, add_zero, inv_smul_smul₀ (hc n).ne']

/-- Every competitor no farther than `x` from the shifted point lies within `t * ε` of `x`. -/
private theorem exists_projection_step (hv : v ∈ regularNormalConeAt S x) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ z ∈ S,
      ‖x + t • v - z‖ ^ 2 ≤ ‖x + t • v - x‖ ^ 2 → ‖z - x‖ < t * ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hv.2 (ε / 4) (by positivity)))
  have hR : 0 < 2 * ‖v‖ + 1 := by positivity
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min one_pos (div_pos hδ hR))
  obtain ⟨ht₁, htδ⟩ := lt_min_iff.mp ht'
  refine ⟨t, ht, ht₁, fun z hz hle => ?_⟩
  have hnear : dist z x < δ := by
    rw [dist_eq_norm]
    have hbound := norm_sub_le (x + t • v - x) (x + t • v - z)
    rw [sub_sub_sub_cancel_left] at hbound
    have hnorm := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hbound hnorm
    linarith [(lt_div_iff₀ hR).mp htδ]
  rw [← sub_sub_sub_cancel_right (x + t • v) z x, add_sub_cancel_left,
    norm_sub_sq_real, real_inner_smul_left] at hle
  by_contra! hfar
  have hpos := (mul_pos ht hε).trans_le hfar
  linarith [mul_le_mul_of_nonneg_left (h hnear hz) ht.le,
    mul_le_mul_of_nonneg_right hfar hpos.le, sq_pos_of_pos hpos]

/-- Approximate a regular normal to an intersection by a sum at nearby, possibly distinct,
base points. This step does not yet require a qualification. -/
private theorem exists_nearby_normal_sum (hS : IsCompact S) (hT : IsCompact T)
    (hv : v ∈ regularNormalConeAt (S ∩ T) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b u w : H, u ∈ regularNormalConeAt S a ∧ w ∈ regularNormalConeAt T b ∧
      ‖a - x‖ ≤ ε ∧ ‖b - x‖ ≤ ε ∧ ‖u + w - v‖ ≤ ε := by
  obtain ⟨t, ht, ht₁, hclose⟩ := exists_projection_step hv hε
  obtain ⟨a, b, ha, hb, hsum⟩ := exists_penalty_pair hS hT hv.1 hclose
  obtain ⟨u, hu, w, hw, he⟩ := Set.mem_add.mp hsum
  have hpos := inv_nonneg.mpr ht.le
  have hte := mul_le_of_le_one_left hε.le ht₁.le
  refine ⟨a, b, _, _, smul_mem_regularNormalConeAt hpos hu,
    smul_mem_regularNormalConeAt hpos hw, ha.le.trans hte, hb.le.trans hte, ?_⟩
  rw [← smul_add, he, add_sub_right_comm, smul_add, inv_smul_smul₀ ht.ne',
    add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hpos, norm_sub_rev,
    inv_mul_le_iff₀ ht]
  exact ha.le

variable [FiniteDimensional ℝ H]

/-- Normalize one summand and the sum together. A zero limiting scale would produce
opposite limiting normals, the first of norm one. -/
private theorem mem_normal_sum_of_tendsto (hx : x ∈ S ∩ T)
    (hcq : limitingNormalConeAt S x ∩ -limitingNormalConeAt T x = {0})
    {a b u w : ℕ → H} (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 x))
    (hu : ∀ n, u n ∈ regularNormalConeAt S (a n)) (hw : ∀ n, w n ∈ regularNormalConeAt T (b n))
    (hv : Tendsto (fun n => u n + w n) atTop (𝓝 v)) :
    v ∈ limitingNormalConeAt S x + limitingNormalConeAt T x := by
  let r (n : ℕ) := (1 + ‖u n‖)⁻¹
  have hr (n : ℕ) : 0 ≤ r n := by unfold r; positivity
  have hunit (n : ℕ) : r n + ‖r n • u n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (hr n), ← mul_one (r n), mul_assoc, one_mul,
      ← mul_add]
    exact inv_mul_cancel₀ (by positivity)
  let p (n : ℕ) := (r n, r n • u n)
  have hp (n : ℕ) : p n ∈ Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : H) 1 := by
    refine ⟨⟨hr n, (le_add_of_nonneg_right (norm_nonneg _)).trans_eq (hunit n)⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_add_of_nonneg_left (hr n)).trans_eq (hunit n)
  obtain ⟨⟨s, z⟩, ⟨hs, _⟩, φ, hφ, ht⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).tendsto_subseq hp
  have hs' : Tendsto (fun k => r (φ k)) atTop (𝓝 s) := ht.fst_nhds
  have hz : Tendsto (fun k => r (φ k) • u (φ k)) atTop (𝓝 z) := ht.snd_nhds
  have hw' : Tendsto (fun k => r (φ k) • w (φ k)) atTop (𝓝 (s • v - z)) := by
    simpa only [Function.comp_apply, smul_add, add_sub_cancel_left] using
      (hs'.smul (hv.comp hφ.tendsto_atTop)).sub hz
  have hzS : z ∈ limitingNormalConeAt S x :=
    ⟨hx.1, _, _, ha.comp hφ.tendsto_atTop, hz, fun k => smul_mem_regularNormalConeAt (hr _) (hu _)⟩
  have hzT : s • v - z ∈ limitingNormalConeAt T x :=
    ⟨hx.2, _, _, hb.comp hφ.tendsto_atTop, hw', fun k => smul_mem_regularNormalConeAt (hr _) (hw _)⟩
  have hne : s ≠ 0 := by
    intro he
    have hlim : s + ‖z‖ = 1 := tendsto_nhds_unique (hs'.add hz.norm)
      (tendsto_const_nhds.congr' (.of_forall fun k => (hunit (φ k)).symm))
    rw [he, zero_smul, zero_sub] at hzT
    have hzero : z ∈ limitingNormalConeAt S x ∩ -limitingNormalConeAt T x :=
      ⟨hzS, Set.mem_neg.mpr hzT⟩
    rw [hcq, Set.mem_singleton_iff] at hzero
    simp [he, hzero] at hlim
  have hpos := inv_nonneg.mpr hs.1
  refine Set.mem_add.mpr ⟨_, smul_mem_limitingNormalConeAt hpos hzS,
    _, smul_mem_limitingNormalConeAt hpos hzT, ?_⟩
  rw [← smul_add, add_sub_cancel, inv_smul_smul₀ hne]

private theorem exists_compact_germ (hS : IsLocallyClosedAt S x) :
    ∃ K : Set H, IsCompact K ∧ K =ᶠ[𝓝 x] S := by
  obtain ⟨r, hr, hK⟩ := exists_isCompact_inter_closedBall hS
  refine ⟨_, hK, eventuallyEqSet_iff.mpr ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy
  exact and_iff_left hy

/-- Limiting normals to an intersection split into limiting normals to the factors
if the sets are locally closed and have no nonzero opposite limiting normals. -/
theorem limitingNormalConeAt_inter_subset (hS : IsLocallyClosedAt S x) (hT : IsLocallyClosedAt T x)
    (hcq : limitingNormalConeAt S x ∩ -limitingNormalConeAt T x = {0}) :
    limitingNormalConeAt (S ∩ T) x ⊆ limitingNormalConeAt S x + limitingNormalConeAt T x := by
  obtain ⟨K, hK, heS⟩ := exists_compact_germ hS
  obtain ⟨L, hL, heT⟩ := exists_compact_germ hT
  rw [← limitingNormalConeAt_congr (heS.inter heT)]
  rw [← limitingNormalConeAt_congr heS, ← limitingNormalConeAt_congr heT] at hcq ⊢
  rintro v ⟨hx, y, d, hy, hd, hreg⟩
  obtain ⟨ε, _, hε, hε₀⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose a b u w hu hw ha hb hsum using fun n => exists_nearby_normal_sum hK hL (hreg n) (hε n)
  refine mem_normal_sum_of_tendsto hx hcq ?_ ?_ hu hw ?_
  · simpa using (squeeze_zero_norm ha hε₀).add hy
  · simpa using (squeeze_zero_norm hb hε₀).add hy
  · simpa using (squeeze_zero_norm hsum hε₀).add hd

end Optimlib
