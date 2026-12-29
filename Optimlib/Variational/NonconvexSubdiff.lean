/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Optimlib.Convex.Biconjugate
public import Optimlib.Variational.NormalLimit

/-!
# Epigraph normals and nonconvex subgradients

Subgradients are defined only at finite values. A regular normal with negative last coordinate
lies over the graph, so normalizing it gives a regular subgradient. Taking limits requires
convergence of the function values as well as the points and subgradients.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology RealInnerProductSpace

namespace Optimlib

/-- The real epigraph with the product inner product, in point-height order. -/
def lpEpigraph {E : Type*} (f : E → EReal) : Set (WithLp 2 (E × ℝ)) :=
  WithLp.ofLp ⁻¹' realEpigraph f

@[simp] theorem mem_lpEpigraph {E : Type*} {f : E → EReal} {x : E} {r : ℝ} :
    WithLp.toLp 2 (x, r) ∈ lpEpigraph f ↔ f x ≤ (r : EReal) := Iff.rfl

/-- Lower semicontinuity makes the lifted epigraph closed. -/
theorem isClosed_lpEpigraph {E : Type*} [TopologicalSpace E] {f : E → EReal}
    (hf : LowerSemicontinuous f) : IsClosed (lpEpigraph f) :=
  (lowerSemicontinuous_iff_isClosed_realEpigraph.mp hf).preimage
    (WithLp.prod_continuous_ofLp 2 E ℝ)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {f : H → EReal} {x v : H} {a r : ℝ}

/-- Fréchet subgradients are regular epigraph normals with last coordinate `-1`. -/
def regularSubdiff (f : H → EReal) (x : H) : Set H :=
  {v | f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ WithLp.toLp 2 (v, (-1 : ℝ)) ∈
    regularNormalConeAt (lpEpigraph f) (WithLp.toLp 2 (x, (f x).toReal))}

/-- Limiting subgradients use limiting epigraph normals with last coordinate `-1`. -/
def limitingSubdiff (f : H → EReal) (x : H) : Set H :=
  {v | f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ WithLp.toLp 2 (v, (-1 : ℝ)) ∈
    limitingNormalConeAt (lpEpigraph f) (WithLp.toLp 2 (x, (f x).toReal))}

/-- Horizon subgradients are the horizontal limiting epigraph normals. -/
def horizonSubdiff (f : H → EReal) (x : H) : Set H :=
  {v | f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ WithLp.toLp 2 (v, (0 : ℝ)) ∈
    limitingNormalConeAt (lpEpigraph f) (WithLp.toLp 2 (x, (f x).toReal))}

theorem mem_regularSubdiff_iff : v ∈ regularSubdiff f x ↔
    f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ WithLp.toLp 2 (v, (-1 : ℝ)) ∈
      regularNormalConeAt (lpEpigraph f) (WithLp.toLp 2 (x, (f x).toReal)) := Iff.rfl

theorem mem_limitingSubdiff_iff : v ∈ limitingSubdiff f x ↔
    f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ WithLp.toLp 2 (v, (-1 : ℝ)) ∈
      limitingNormalConeAt (lpEpigraph f) (WithLp.toLp 2 (x, (f x).toReal)) := Iff.rfl

theorem mem_horizonSubdiff_iff : v ∈ horizonSubdiff f x ↔
    f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ WithLp.toLp 2 (v, (0 : ℝ)) ∈
      limitingNormalConeAt (lpEpigraph f) (WithLp.toLp 2 (x, (f x).toReal)) := Iff.rfl

/-- A regular subgradient is also limiting, by the constant sequence. -/
theorem regularSubdiff_subset_limitingSubdiff (f : H → EReal) (x : H) :
    regularSubdiff f x ⊆ limitingSubdiff f x := fun _ h =>
  ⟨h.1, h.2.1, regularNormalConeAt_subset_limitingNormalConeAt _ _ h.2.2⟩

/-- A strictly negative last coordinate rules out slack in the epigraph height: otherwise
small downward steps would contradict the regular normal estimate. -/
theorem eq_of_mem_regularNormalConeAt_lpEpigraph (ha : a < 0)
    (h : WithLp.toLp 2 (v, a) ∈ regularNormalConeAt (lpEpigraph f) (WithLp.toLp 2 (x, r))) :
    f x = (r : EReal) := by
  refine (mem_lpEpigraph.mp h.1).eq_or_lt.resolve_right fun hlt => ?_
  have ht : Tendsto (fun t : ℝ => r - t) (𝓝[>] 0) (𝓝 r) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (a := 0) (s := Set.Ioi (0 : ℝ))
      (tendsto_id.const_sub r))
  have hp := ((WithLp.prod_continuous_toLp 2 H ℝ).tendsto _).comp
    ((tendsto_const_nhds (x := x)).prodMk_nhds ht)
  have hε := hp.eventually (eventually_nhdsWithin_iff.mp (h.2 (-a / 2) (by linarith)))
  obtain ⟨t, ht₀, hf, hb⟩ := (eventually_mem_nhdsWithin.and
    (((EReal.tendsto_coe.mpr ht).eventually_const_lt hlt).and hε)).exists
  have htpos : 0 < t := ht₀
  specialize hb (mem_lpEpigraph.mpr hf.le)
  change ⟪WithLp.toLp 2 (v, a), WithLp.toLp 2 (x - x, r - t - r)⟫ ≤
    -a / 2 * ‖WithLp.toLp 2 (x - x, r - t - r)‖ at hb
  rw [sub_self, sub_right_comm, sub_self, zero_sub, WithLp.norm_toLp_snd, norm_neg,
    Real.norm_of_nonneg htpos.le, WithLp.prod_inner_apply] at hb
  change ⟪v, (0 : H)⟫ + ⟪a, -t⟫ ≤ _ at hb
  rw [inner_zero_right, Real.inner_apply] at hb
  nlinarith [mul_neg_of_neg_of_pos ha htpos]

/-- Normalize the last coordinate of a regular epigraph normal to `-1`. -/
theorem mem_regularSubdiff_of_mem_regularNormalConeAt_lpEpigraph (ha : a < 0)
    (h : WithLp.toLp 2 (v, a) ∈ regularNormalConeAt (lpEpigraph f) (WithLp.toLp 2 (x, r))) :
    (-a)⁻¹ • v ∈ regularSubdiff f x := by
  have he := eq_of_mem_regularNormalConeAt_lpEpigraph ha h
  rw [mem_regularSubdiff_iff, he, EReal.toReal_coe]
  refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, ?_⟩
  have hs := smul_mem_regularNormalConeAt (inv_nonneg.mpr (neg_nonneg.mpr ha.le)) h
  rw [← WithLp.toLp_smul, Prod.smul_mk, smul_eq_mul,
    show (-a)⁻¹ * a = -1 by rw [inv_neg, neg_mul, inv_mul_cancel₀ ha.ne]] at hs
  exact hs

/-- The limiting subdifferential is closed under convergence of points, values and slopes
when the limiting value is finite. -/
theorem mem_limitingSubdiff_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {y w : ι → H}
    (ht : f x ≠ ⊤) (hb : f x ≠ ⊥) (hy : Tendsto y l (𝓝 x))
    (hf : Tendsto (f ∘ y) l (𝓝 (f x))) (hw : Tendsto w l (𝓝 v))
    (h : ∀ᶠ i in l, w i ∈ limitingSubdiff f (y i)) : v ∈ limitingSubdiff f x := by
  have hr := (EReal.tendsto_toReal ht hb).comp hf
  have hp := ((WithLp.prod_continuous_toLp 2 H ℝ).tendsto _).comp (hy.prodMk_nhds hr)
  have hu := ((WithLp.prod_continuous_toLp 2 H ℝ).tendsto _).comp
    (hw.prodMk_nhds (tendsto_const_nhds (x := (-1 : ℝ))))
  exact ⟨ht, hb, mem_limitingNormalConeAt_of_tendsto
    (mem_lpEpigraph.mpr (EReal.coe_toReal ht hb).ge) hp hu (h.mono fun _ hi => hi.2.2)⟩

/-- Limiting subgradients are precisely limits of regular ones along sequences recovering
both the point and its function value. No semicontinuity is needed. -/
theorem mem_limitingSubdiff_iff_exists_tendsto : v ∈ limitingSubdiff f x ↔
    f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ ∃ y w : ℕ → H, Tendsto y atTop (𝓝 x) ∧
      Tendsto (f ∘ y) atTop (𝓝 (f x)) ∧ Tendsto w atTop (𝓝 v) ∧
      ∀ n, w n ∈ regularSubdiff f (y n) := by
  constructor
  · rintro ⟨ht, hb, _, p, u, hp, hu, hn⟩
    have hy : Tendsto (fun n => (p n).fst) atTop (𝓝 x) :=
      ((WithLp.continuous_fst 2 H ℝ).tendsto _).comp hp
    have hr : Tendsto (fun n => (p n).snd) atTop (𝓝 (f x).toReal) :=
      ((WithLp.continuous_snd 2 H ℝ).tendsto _).comp hp
    have hv : Tendsto (fun n => (u n).fst) atTop (𝓝 v) :=
      ((WithLp.continuous_fst 2 H ℝ).tendsto _).comp hu
    have ha : Tendsto (fun n => (u n).snd) atTop (𝓝 (-1)) :=
      ((WithLp.continuous_snd 2 H ℝ).tendsto _).comp hu
    have hneg := ha.eventually_lt_const (by norm_num : (-1 : ℝ) < 0)
    have hf : Tendsto (fun n => f (p n).fst) atTop (𝓝 (f x)) := by
      have hc := EReal.tendsto_coe.mpr hr
      rw [EReal.coe_toReal ht hb] at hc
      exact hc.congr' (hneg.mono fun n h =>
        (eq_of_mem_regularNormalConeAt_lpEpigraph (x := (p n).fst) (v := (u n).fst)
          (r := (p n).snd) h (hn n)).symm)
    have hw : Tendsto (fun n => (-(u n).snd)⁻¹ • (u n).fst) atTop (𝓝 v) := by
      simpa using (ha.neg.inv₀ (by norm_num)).smul hv
    obtain ⟨N, hN⟩ := eventually_atTop.mp hneg
    have hφ := tendsto_add_atTop_nat N
    exact ⟨ht, hb, _, _, hy.comp hφ, hf.comp hφ, hw.comp hφ, fun n =>
      mem_regularSubdiff_of_mem_regularNormalConeAt_lpEpigraph (r := (p (n + N)).snd)
        (hN (n + N) (Nat.le_add_left _ _)) (hn (n + N))⟩
  · rintro ⟨ht, hb, y, w, hy, hf, hw, h⟩
    exact mem_limitingSubdiff_of_tendsto ht hb hy hf hw
      (.of_forall fun n => regularSubdiff_subset_limitingSubdiff _ _ (h n))

private theorem inner_epigraph (v x : H) (r : ℝ) (p : WithLp 2 (H × ℝ)) :
    ⟪WithLp.toLp 2 (v, (-1 : ℝ)), p - WithLp.toLp 2 (x, r)⟫ =
      ⟪v, p.fst - x⟫ - (p.snd - r) := by
  rw [WithLp.prod_inner_apply]
  change ⟪v, p.fst - x⟫ + ⟪(-1 : ℝ), p.snd - r⟫ = _
  rw [Real.inner_apply, neg_one_mul, ← sub_eq_add_neg]

/-- A test height given by an affine function minus a norm has a linear displacement bound. -/
private theorem norm_test_height_le (v d : H) {ε : ℝ} (hε : 0 < ε) :
    ‖WithLp.toLp 2 (d, ⟪v, d⟫ - ε * ‖d‖)‖ ≤ (1 + ‖v‖ + ε) * ‖d‖ := by
  let t := ⟪v, d⟫ - ε * ‖d‖
  have h := norm_add_le (WithLp.toLp 2 (d, (0 : ℝ))) (WithLp.toLp 2 ((0 : H), t))
  rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add, WithLp.norm_toLp_fst,
    WithLp.norm_toLp_snd, Real.norm_eq_abs] at h
  refine h.trans ?_
  have hle := abs_sub ⟪v, d⟫ (ε * ‖d‖)
  rw [abs_of_nonneg (mul_nonneg hε.le (norm_nonneg _))] at hle
  dsimp only [t]
  linarith [abs_real_inner_le_norm v d]

private theorem eventually_lower_bound (hv : v ∈ regularSubdiff f x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, f x + ((⟪v, y - x⟫ - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y := by
  let r := (f x).toReal
  have hr : (r : EReal) = f x := EReal.coe_toReal hv.1 hv.2.1
  let t (y : H) := r + (⟪v, y - x⟫ - ε * ‖y - x‖)
  have ht : Tendsto t (𝓝 x) (𝓝 r) := by
    have hd : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 x)).sub_const x
    simpa [t] using ((tendsto_const_nhds (x := v)).inner (𝕜 := ℝ) hd |>.sub
      (hd.norm.const_mul ε)).const_add r
  have hp := ((WithLp.prod_continuous_toLp 2 H ℝ).tendsto _).comp
    ((tendsto_id (x := 𝓝 x)).prodMk_nhds ht)
  let C := 1 + ‖v‖ + ε
  have hC : 0 < C := by unfold C; positivity
  have hδ : 0 < ε / 2 / C := div_pos (half_pos hε) hC
  filter_upwards [hp.eventually (eventually_nhdsWithin_iff.mp (hv.2.2.2 _ hδ))] with y hy
  rw [← hr, ← EReal.coe_add]
  by_contra! hbad
  specialize hy (mem_lpEpigraph.mpr hbad.le)
  change ⟪WithLp.toLp 2 (v, (-1 : ℝ)), WithLp.toLp 2 (y, t y) - WithLp.toLp 2 (x, r)⟫ ≤
    ε / 2 / C * ‖WithLp.toLp 2 (y - x, t y - r)‖ at hy
  rw [inner_epigraph, WithLp.toLp_fst, WithLp.toLp_snd] at hy
  dsimp only [t] at hy
  rw [add_sub_cancel_left] at hy
  have hbound := hy.trans (mul_le_mul_of_nonneg_left (norm_test_height_le v (y - x) hε) hδ.le)
  change _ ≤ ε / 2 / C * (C * ‖y - x‖) at hbound
  rw [← mul_assoc, div_mul_cancel₀ _ hC.ne'] at hbound
  have hne : y ≠ x := by
    rintro rfl
    simp [hr] at hbad
  linarith [mul_pos hε (norm_sub_pos_iff.mpr hne)]

/-- The Fréchet condition in the original space: an affine lower bound up to an arbitrarily
small multiple of the displacement, on a neighborhood that may depend on the error. -/
theorem mem_regularSubdiff_iff_eventually : v ∈ regularSubdiff f x ↔
    f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x,
      f x + ((⟪v, y - x⟫ - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y := by
  refine ⟨fun h => ⟨h.1, h.2.1, fun _ => eventually_lower_bound h⟩, ?_⟩
  rintro ⟨ht, hb, h⟩
  have hr := EReal.coe_toReal ht hb
  refine ⟨ht, hb, mem_lpEpigraph.mpr hr.ge, fun ε hε => ?_⟩
  let q := WithLp.toLp 2 (x, (f x).toReal)
  have hp : Tendsto WithLp.fst (𝓝[lpEpigraph f] q) (𝓝 x) :=
    ((WithLp.continuous_fst 2 H ℝ).tendsto q).mono_left nhdsWithin_le_nhds
  filter_upwards [hp.eventually (h ε hε), self_mem_nhdsWithin] with p hlow hmem
  have hle := hlow.trans (show f p.fst ≤ (p.snd : EReal) from hmem)
  rw [← hr, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  rw [inner_epigraph]
  have hfst : ‖p.fst - x‖ ≤ ‖p - q‖ := WithLp.norm_fst_le H (p - q)
  exact le_trans (by linarith : _ ≤ ε * ‖p.fst - x‖) (mul_le_mul_of_nonneg_left hfst hε.le)

/-- A finite local minimum admits zero as a regular subgradient. -/
theorem zero_mem_regularSubdiff_of_isLocalMin (ht : f x ≠ ⊤) (hb : f x ≠ ⊥)
    (h : IsLocalMin f x) : 0 ∈ regularSubdiff f x := by
  refine mem_regularSubdiff_iff_eventually.mpr ⟨ht, hb, fun ε hε => ?_⟩
  filter_upwards [show ∀ᶠ y in 𝓝 x, f x ≤ f y from h] with y hy
  rw [inner_zero_left]
  exact le_trans (add_le_of_nonpos_right (EReal.coe_nonpos.mpr
    (sub_nonpos.mpr (mul_nonneg hε.le (norm_nonneg _))))) hy

/-- A finite local minimum admits zero as a limiting subgradient. -/
theorem zero_mem_limitingSubdiff_of_isLocalMin (ht : f x ≠ ⊤) (hb : f x ≠ ⊥)
    (h : IsLocalMin f x) : 0 ∈ limitingSubdiff f x :=
  regularSubdiff_subset_limitingSubdiff _ _ (zero_mem_regularSubdiff_of_isLocalMin ht hb h)

section Indicators

variable {S : Set H}

private theorem mem_lpEpigraph_indicator_iff {E : Type*} {S : Set E} {x : E} :
    WithLp.toLp 2 (x, r) ∈ lpEpigraph (convexIndicator S) ↔ x ∈ S ∧ 0 ≤ r := by
  by_cases hx : x ∈ S <;> simp [hx]

/-- Horizontal tests at fixed height discard the last component of an indicator normal. -/
private theorem fst_mem_regularNormalConeAt {p u : WithLp 2 (H × ℝ)}
    (hu : u ∈ regularNormalConeAt (lpEpigraph (convexIndicator S)) p) :
    u.fst ∈ regularNormalConeAt S p.fst := by
  obtain ⟨hx, hr⟩ := (mem_lpEpigraph_indicator_iff (S := S) (x := p.fst) (r := p.snd)).mp hu.1
  refine ⟨hx, fun ε hε => ?_⟩
  have ht : Tendsto (fun y => WithLp.toLp 2 (y, p.snd)) (𝓝[S] p.fst)
      (𝓝[lpEpigraph (convexIndicator S)] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((WithLp.prod_continuous_toLp 2 H ℝ).tendsto (p.fst, p.snd)).comp
        ((tendsto_id'.mpr nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact mem_lpEpigraph_indicator_iff.mpr ⟨hy, hr⟩
  filter_upwards [ht.eventually (hu.2 ε hε)] with y hy
  rw [WithLp.prod_inner_apply] at hy
  change ⟪u.fst, y - p.fst⟫ + ⟪u.snd, p.snd - p.snd⟫ ≤
    ε * ‖WithLp.toLp 2 (y - p.fst, p.snd - p.snd)‖ at hy
  rwa [sub_self, inner_zero_right, add_zero, WithLp.norm_toLp_fst] at hy

private theorem lift_regularNormalConeAt (ha : a ≤ 0) (hv : v ∈ regularNormalConeAt S x) :
    WithLp.toLp 2 (v, a) ∈ regularNormalConeAt (lpEpigraph (convexIndicator S))
      (WithLp.toLp 2 (x, (0 : ℝ))) := by
  let q := WithLp.toLp 2 (x, (0 : ℝ))
  refine ⟨mem_lpEpigraph_indicator_iff.mpr ⟨hv.1, le_rfl⟩, fun ε hε => ?_⟩
  have ht : Tendsto WithLp.fst (𝓝[lpEpigraph (convexIndicator S)] q) (𝓝 x) :=
    ((WithLp.continuous_fst 2 H ℝ).tendsto q).mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp (hv.2 ε hε)),
    self_mem_nhdsWithin] with p h hmem
  obtain ⟨hp, hr⟩ :=
    (mem_lpEpigraph_indicator_iff (S := S) (x := p.fst) (r := p.snd)).mp hmem
  rw [WithLp.prod_inner_apply]
  change ⟪v, p.fst - x⟫ + ⟪a, p.snd - 0⟫ ≤ ε * ‖p - q‖
  rw [Real.inner_apply, sub_zero]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg ha hr)).trans
    ((h hp).trans (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le H (p - q)) hε.le))

private theorem mem_limitingNormalConeAt_indicator_iff (ha : a ≤ 0) :
    WithLp.toLp 2 (v, a) ∈ limitingNormalConeAt (lpEpigraph (convexIndicator S))
      (WithLp.toLp 2 (x, (0 : ℝ))) ↔ v ∈ limitingNormalConeAt S x := by
  constructor
  · rintro ⟨hx, p, u, hp, hu, h⟩
    exact ⟨(mem_lpEpigraph_indicator_iff.mp hx).1, fun n => (p n).fst, fun n => (u n).fst,
      ((WithLp.continuous_fst 2 H ℝ).tendsto _).comp hp,
      ((WithLp.continuous_fst 2 H ℝ).tendsto _).comp hu,
      fun n => fst_mem_regularNormalConeAt (h n)⟩
  · rintro ⟨hx, y, w, hy, hw, h⟩
    exact ⟨mem_lpEpigraph_indicator_iff.mpr ⟨hx, le_rfl⟩, fun n => WithLp.toLp 2 (y n, (0 : ℝ)),
      fun n => WithLp.toLp 2 (w n, a),
      ((WithLp.prod_continuous_toLp 2 H ℝ).tendsto _).comp (hy.prodMk_nhds tendsto_const_nhds),
      ((WithLp.prod_continuous_toLp 2 H ℝ).tendsto _).comp (hw.prodMk_nhds tendsto_const_nhds),
      fun n => lift_regularNormalConeAt ha (h n)⟩

/-- An arbitrary set's indicator recovers its regular normal cone, even off the set. -/
theorem regularSubdiff_convexIndicator (S : Set H) (x : H) :
    regularSubdiff (convexIndicator S) x = regularNormalConeAt S x := by
  ext v
  refine ⟨fun h => fst_mem_regularNormalConeAt h.2.2, fun hv => ?_⟩
  rw [mem_regularSubdiff_iff, convexIndicator_of_mem hv.1, EReal.toReal_zero]
  exact ⟨EReal.zero_ne_top, EReal.zero_ne_bot, lift_regularNormalConeAt (by norm_num) hv⟩

/-- An arbitrary set's indicator recovers its limiting normal cone. -/
theorem limitingSubdiff_convexIndicator (S : Set H) (x : H) :
    limitingSubdiff (convexIndicator S) x = limitingNormalConeAt S x := by
  ext v
  by_cases hx : x ∈ S
  · simp [mem_limitingSubdiff_iff, hx,
      mem_limitingNormalConeAt_indicator_iff (by norm_num : (-1 : ℝ) ≤ 0)]
  · simp [mem_limitingSubdiff_iff, mem_limitingNormalConeAt_iff, hx]

/-- The horizon subdifferential of an indicator is also the limiting normal cone. -/
theorem horizonSubdiff_convexIndicator (S : Set H) (x : H) :
    horizonSubdiff (convexIndicator S) x = limitingNormalConeAt S x := by
  ext v
  by_cases hx : x ∈ S
  · simp [mem_horizonSubdiff_iff, hx, mem_limitingNormalConeAt_indicator_iff (le_refl (0 : ℝ))]
  · simp [mem_horizonSubdiff_iff, mem_limitingNormalConeAt_iff, hx]

end Indicators

/-- Convexity transports from the ordinary product to the inner-product epigraph. -/
theorem convex_lpEpigraph (hc : Convex ℝ (realEpigraph f)) : Convex ℝ (lpEpigraph f) :=
  fun p hp q hq _ _ ha hb hab => hc (x := p.ofLp) hp (y := q.ofLp) hq ha hb hab

/-- For a proper function with convex epigraph, the regular condition is global support. -/
theorem regularSubdiff_eq_convexSubdiff (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (x : H) : regularSubdiff f x = convexSubdiff f x := by
  ext v
  rw [mem_regularSubdiff_iff, mem_regularNormalConeAt_iff_of_convex (convex_lpEpigraph hc),
    mem_convexSubdiff]
  refine and_congr_right fun ht => and_congr_right fun hb => ?_
  have hr := EReal.coe_toReal ht hb
  constructor
  · rintro ⟨_, h⟩ y
    by_cases hy : f y = ⊤
    · rw [hy]
      exact le_top
    have hy' := hf.coe_toReal (show y ∈ effectiveDomain f from hy)
    have hs := h (WithLp.toLp 2 (y, (f y).toReal)) (mem_lpEpigraph.mpr hy'.ge)
    rw [inner_epigraph, WithLp.toLp_fst, WithLp.toLp_snd] at hs
    rw [← hr, ← EReal.coe_add, ← hy', EReal.coe_le_coe_iff]
    dsimp only at hs
    linarith
  · intro h
    refine ⟨mem_lpEpigraph.mpr hr.ge, fun p hp => ?_⟩
    have hs := (h p.fst).trans (show f p.fst ≤ (p.snd : EReal) from hp)
    rw [← hr, ← EReal.coe_add, EReal.coe_le_coe_iff] at hs
    rw [inner_epigraph]
    linarith

/-- No closedness assumption is needed for the convex limiting formula. -/
theorem limitingSubdiff_eq_convexSubdiff (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (x : H) : limitingSubdiff f x = convexSubdiff f x := by
  rw [← regularSubdiff_eq_convexSubdiff hf hc]
  ext v
  rw [mem_limitingSubdiff_iff, mem_regularSubdiff_iff,
    limitingNormalConeAt_eq_regularNormalConeAt (convex_lpEpigraph hc)]

section Smooth

variable [CompleteSpace H] {g : H → ℝ}

private theorem add_gradient_mem_regularSubdiff (hv : v ∈ regularSubdiff f x)
    (hg : DifferentiableAt ℝ g x) :
    v + gradient g x ∈ regularSubdiff (fun y => f y + (g y : EReal)) x := by
  refine mem_regularSubdiff_iff_eventually.mpr ⟨?_, ?_, fun ε hε => ?_⟩
  · simp [EReal.add_eq_top_iff, hv.1]
  · simp [EReal.add_eq_bot_iff, hv.2.1]
  filter_upwards [eventually_lower_bound hv (half_pos hε),
    (hasGradientAt_iff_isLittleO.mp hg.hasGradientAt).def (half_pos hε)] with y h hy
  rw [Real.norm_eq_abs] at hy
  rw [add_assoc, ← EReal.coe_add, inner_add_left]
  have hle : g x + (⟪v, y - x⟫ + ⟪gradient g x, y - x⟫ - ε * ‖y - x‖) ≤
      (⟪v, y - x⟫ - ε / 2 * ‖y - x‖) + g y := by linarith [(abs_le.mp hy).1]
  refine (add_le_add_right (EReal.coe_le_coe hle) _).trans ?_
  rw [EReal.coe_add, ← add_assoc]
  exact add_le_add_left h _

private theorem add_gradient_mem_limitingSubdiff (hv : v ∈ limitingSubdiff f x)
    (hg : ContDiffAt ℝ 1 g x) :
    v + gradient g x ∈ limitingSubdiff (fun y => f y + (g y : EReal)) x := by
  obtain ⟨ht, hb, y, w, hy, hf, hw, h⟩ := mem_limitingSubdiff_iff_exists_tendsto.mp hv
  have hgrad : ContinuousAt (gradient g) x :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.continuousAt.comp
      (hg.continuousAt_fderiv one_ne_zero)
  have hadd := EReal.continuousAt_add (p := (f x, (g x : EReal))) (.inl ht) (.inl hb)
  have hval := hadd.tendsto.comp
    (hf.prodMk_nhds (EReal.tendsto_coe.mpr (hg.continuousAt.tendsto.comp hy)))
  refine mem_limitingSubdiff_of_tendsto ?_ ?_ hy hval (hw.add (hgrad.tendsto.comp hy)) ?_
  · simp [EReal.add_eq_top_iff, ht]
  · simp [EReal.add_eq_bot_iff, hb]
  filter_upwards [hy.eventually (hg.eventually (by simp))] with n hn
  exact regularSubdiff_subset_limitingSubdiff _ _
    (add_gradient_mem_regularSubdiff (h n) (hn.differentiableAt one_ne_zero))

private theorem add_neg_coe_cancel {E : Type*} (f : E → EReal) (g : E → ℝ) :
    (fun y => (f y + (g y : EReal)) + ((-g) y : EReal)) = f := by
  funext y
  rw [Pi.neg_apply, add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]

/-- A differentiable real-valued perturbation translates the regular subdifferential. -/
theorem regularSubdiff_add_differentiableAt (f : H → EReal) (hg : DifferentiableAt ℝ g x) :
    regularSubdiff (fun y => f y + (g y : EReal)) x =
      (fun v => v + gradient g x) '' regularSubdiff f x := by
  ext v
  constructor
  · intro hv
    have h := add_gradient_mem_regularSubdiff hv hg.neg
    rw [add_neg_coe_cancel, gradient, fderiv_neg, map_neg] at h
    exact ⟨v + -gradient g x, h, neg_add_cancel_right _ _⟩
  · rintro ⟨w, hw, rfl⟩
    exact add_gradient_mem_regularSubdiff hw hg

/-- A real-valued perturbation of class C¹ at the point translates the limiting
subdifferential. Continuity of the gradient is used along the approximating points. -/
theorem limitingSubdiff_add_contDiffAt (f : H → EReal) (hg : ContDiffAt ℝ 1 g x) :
    limitingSubdiff (fun y => f y + (g y : EReal)) x =
      (fun v => v + gradient g x) '' limitingSubdiff f x := by
  ext v
  constructor
  · intro hv
    have h := add_gradient_mem_limitingSubdiff hv (show ContDiffAt ℝ 1 (-g) x from hg.neg)
    rw [add_neg_coe_cancel, gradient, fderiv_neg, map_neg] at h
    exact ⟨v + -gradient g x, h, neg_add_cancel_right _ _⟩
  · rintro ⟨w, hw, rfl⟩
    exact add_gradient_mem_limitingSubdiff hw hg

end Smooth

end Optimlib
