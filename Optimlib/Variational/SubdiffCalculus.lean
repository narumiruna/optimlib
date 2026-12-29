/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Variational.NonconvexSubdiff
public import Optimlib.Variational.NormalIntersection

/-!
# A sum rule for limiting subgradients

Lift the two epigraphs to a common base with independent heights. Lower semicontinuity
forces both heights to converge along a sequence recovering the sum. The horizon condition
excludes opposite normals to the lifted epigraphs, so the intersection rule splits the slope.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology RealInnerProductSpace Pointwise

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H]
variable {f g : H → EReal} {x v : H}

namespace SubdiffCalculus

/-- Lower semicontinuity gives a lower estimate on each sequence of real heights. -/
private theorem eventually_lt_height (hf : IsProperFunction f) (hl : LowerSemicontinuous f)
    (hx : x ∈ effectiveDomain f) {y : ℕ → H} (hy : Tendsto y atTop (𝓝 x))
    (hm : ∀ n, y n ∈ effectiveDomain f) (a : ℝ) (ha : a < (f x).toReal) :
    ∀ᶠ n in atTop, a < (f (y n)).toReal := by
  have h : (a : EReal) < f x := (EReal.coe_lt_coe_iff.mpr ha).trans_eq (hf.coe_toReal hx)
  filter_upwards [hy.eventually (hl x _ h)] with n hn
  rw [← EReal.coe_lt_coe_iff, hf.coe_toReal (hm n)]
  exact hn

/-- If the sum of finite values converges to its value at the limit, a drop in one
height cannot compensate for an increase in the other. -/
private theorem tendsto_heights (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hlf : LowerSemicontinuous f) (hlg : LowerSemicontinuous g)
    (hfx : x ∈ effectiveDomain f) (hgx : x ∈ effectiveDomain g)
    {y : ℕ → H} (hy : Tendsto y atTop (𝓝 x))
    (hm : ∀ n, y n ∈ effectiveDomain f ∩ effectiveDomain g)
    (hs : Tendsto ((f + g) ∘ y) atTop (𝓝 ((f + g) x))) :
    Tendsto (fun n => (f (y n)).toReal) atTop (𝓝 (f x).toReal) ∧
      Tendsto (fun n => (g (y n)).toReal) atTop (𝓝 (g x).toReal) := by
  have hsum : Tendsto (fun n => (f (y n)).toReal + (g (y n)).toReal) atTop
      (𝓝 ((f x).toReal + (g x).toReal)) := by
    rw [← EReal.toReal_add hfx (hf.ne_bot _) hgx (hg.ne_bot _)]
    refine ((EReal.tendsto_toReal (EReal.add_ne_top hfx hgx)
      (EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot _, hg.ne_bot _⟩)).comp hs).congr' ?_
    exact .of_forall fun n => EReal.toReal_add (hm n).1 (hf.ne_bot _) (hm n).2 (hg.ne_bot _)
  have h₁ : Tendsto (fun n => (f (y n)).toReal) atTop (𝓝 (f x).toReal) := by
    refine tendsto_order.mpr ⟨eventually_lt_height hf hlf hfx hy (fun n => (hm n).1), ?_⟩
    intro b hb
    let c := (g x).toReal - (b - (f x).toReal) / 2
    have hc : c < (g x).toReal := by unfold c; linarith
    have hbc : (f x).toReal + (g x).toReal < b + c := by unfold c; linarith
    filter_upwards [eventually_lt_height hg hlg hgx hy (fun n => (hm n).2) c hc,
      hsum.eventually_lt_const hbc] with n hn hn'
    linarith
  exact ⟨h₁, by simpa using hsum.sub h₁⟩

private abbrev Space (E : Type*) := WithLp 2 (E × WithLp 2 (ℝ × ℝ))

private def triple (x : H) (a b : ℝ) : Space H := WithLp.toLp 2 (x, WithLp.toLp 2 (a, b))

private theorem tendsto_triple {y : ℕ → H} {a b : ℕ → ℝ} {r s : ℝ}
    (hy : Tendsto y atTop (𝓝 x)) (ha : Tendsto a atTop (𝓝 r)) (hb : Tendsto b atTop (𝓝 s)) :
    Tendsto (fun n => triple (y n) (a n) (b n)) atTop (𝓝 (triple x r s)) :=
  ((WithLp.prod_continuous_toLp 2 H _).tendsto _).comp (hy.prodMk_nhds
    (((WithLp.prod_continuous_toLp 2 ℝ ℝ).tendsto _).comp (ha.prodMk_nhds hb)))

variable [InnerProductSpace ℝ H]

private def first : Space H →ₗ[ℝ] WithLp 2 (H × ℝ) where
  toFun p := WithLp.toLp 2 (p.fst, p.snd.fst)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def second : Space H →ₗ[ℝ] WithLp 2 (H × ℝ) where
  toFun p := WithLp.toLp 2 (p.fst, p.snd.snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The regular lower bound for the sum tests both epigraph inequalities at once. -/
private theorem lift_regular (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hfx : x ∈ effectiveDomain f) (hgx : x ∈ effectiveDomain g)
    (hv : v ∈ regularSubdiff (f + g) x) :
    triple v (-1) (-1) ∈ regularNormalConeAt
      (first ⁻¹' lpEpigraph f ∩ second ⁻¹' lpEpigraph g)
      (triple x (f x).toReal (g x).toReal) := by
  let p := triple x (f x).toReal (g x).toReal
  refine ⟨⟨(hf.coe_toReal hfx).ge, (hg.coe_toReal hgx).ge⟩, fun ε hε => ?_⟩
  have ht : Tendsto WithLp.fst (𝓝[first ⁻¹' lpEpigraph f ∩ second ⁻¹' lpEpigraph g] p) (𝓝 x) :=
    ((WithLp.continuous_fst 2 H _).tendsto p).mono_left nhdsWithin_le_nhds
  have hb := (mem_regularSubdiff_iff_eventually.mp hv).2.2 ε hε
  filter_upwards [ht.eventually hb, self_mem_nhdsWithin] with q hq hmem
  have h₁ : f q.fst ≤ (q.snd.fst : EReal) := hmem.1
  have h₂ : g q.fst ≤ (q.snd.snd : EReal) := hmem.2
  have h := hq.trans (add_le_add h₁ h₂)
  rw [Pi.add_apply, ← hf.coe_toReal hfx, ← hg.coe_toReal hgx, ← EReal.coe_add,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪v, q.fst - x⟫ + (⟪(-1 : ℝ), q.snd.fst - (f x).toReal⟫ +
    ⟪(-1 : ℝ), q.snd.snd - (g x).toReal⟫) ≤ ε * ‖q - p‖
  rw [Real.inner_apply, Real.inner_apply]
  have hfst : ‖q.fst - x‖ ≤ ‖q - p‖ := WithLp.norm_fst_le H (q - p)
  exact le_trans (by linarith : _ ≤ ε * ‖q.fst - x‖) (mul_le_mul_of_nonneg_left hfst hε.le)

private theorem lift_limiting (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hlf : LowerSemicontinuous f) (hlg : LowerSemicontinuous g)
    (hfx : x ∈ effectiveDomain f) (hgx : x ∈ effectiveDomain g)
    (hv : v ∈ limitingSubdiff (f + g) x) :
    triple v (-1) (-1) ∈ limitingNormalConeAt
      (first ⁻¹' lpEpigraph f ∩ second ⁻¹' lpEpigraph g)
      (triple x (f x).toReal (g x).toReal) := by
  obtain ⟨_, _, y, w, hy, hs, hw, h⟩ := mem_limitingSubdiff_iff_exists_tendsto.mp hv
  have hm (n : ℕ) : y n ∈ effectiveDomain f ∩ effectiveDomain g :=
    (EReal.add_ne_top_iff_ne_top₂ (hf.ne_bot _) (hg.ne_bot _)).mp (h n).1
  obtain ⟨ha, hb⟩ := tendsto_heights hf hg hlf hlg hfx hgx hy hm hs
  exact ⟨⟨(hf.coe_toReal hfx).ge, (hg.coe_toReal hgx).ge⟩, _, _, tendsto_triple hy ha hb,
    tendsto_triple hw tendsto_const_nhds tendsto_const_nhds,
    fun n => lift_regular hf hg (hm n).1 (hm n).2 (h n)⟩

variable [FiniteDimensional ℝ H]

/-- A normal to a cylinder vanishes in the free directions. Lifting tangent sequences by
an isometric right inverse shows that the remaining coordinates form a normal to the base. -/
private theorem cylinder_normal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set H} {p u : E} (P : E →ₗ[ℝ] H) (R : H → E)
    (hR : Continuous R) (hPR : ∀ y, P (R y) = y)
    (hip : ∀ z y, ⟪z, R y⟫ = ⟪P z, y⟫) (hu : u ∈ limitingNormalConeAt (P ⁻¹' S) p) :
    u = R (P u) ∧ P u ∈ limitingNormalConeAt S (P p) := by
  constructor
  · have hker : P (u - R (P u)) = 0 := by rw [map_sub, hPR, sub_self]
    have ht : u - R (P u) ∈ clarkeTangentConeAt (P ⁻¹' S) p := by
      refine ⟨hu.1, fun y _ hy t _ => ⟨_, tendsto_const_nhds, .of_forall fun n => ?_⟩⟩
      rw [Set.mem_preimage, map_add, map_smul, hker, smul_zero, add_zero]
      exact hy n
    apply sub_eq_zero.mp
    apply real_inner_self_nonpos.mp
    rw [inner_sub_left, real_inner_comm _ (R _), hip, hker, inner_zero_left, sub_zero]
    exact (limitingNormalConeAt_subset_clarkeNormalConeAt _ _ hu).2 _ ht
  · obtain ⟨hp, y, w, hy, hw, h⟩ := hu
    have hP := P.continuous_of_finiteDimensional
    refine ⟨hp, P ∘ y, P ∘ w, (hP.tendsto _).comp hy, (hP.tendsto _).comp hw, fun n => ?_⟩
    have hyn : P (y n) ∈ S := (h n).1
    rw [Function.comp_apply, Function.comp_apply, regularNormalConeAt_eq_conePolar hyn,
      SetLike.mem_coe, mem_conePolar]
    intro d hd
    obtain ⟨t, ht, z, hz, hzS⟩ := (mem_posTangentConeAt_iff_exists_tendsto hyn).mp hd
    rw [← hip]
    apply inner_nonpos_of_mem_regularNormalConeAt (h n)
    refine mem_posTangentConeAt_of_tendsto ht ((hR.tendsto _).comp hz) ?_
    filter_upwards [hzS] with k hk
    rwa [Set.mem_preimage, map_add, map_smul, Function.comp_apply, hPR]

private theorem first_normal {p u : Space H}
    (hu : u ∈ limitingNormalConeAt (first ⁻¹' lpEpigraph f) p) :
    u.snd.snd = 0 ∧ WithLp.toLp 2 (u.fst, u.snd.fst) ∈
      limitingNormalConeAt (lpEpigraph f) (first p) := by
  obtain ⟨he, hn⟩ := cylinder_normal (first (H := H)) (fun y => triple y.fst y.snd 0)
    (by unfold triple; fun_prop) (fun _ => rfl) (by
      intro z y
      simp [triple, WithLp.prod_inner_apply]
      rfl) hu
  exact ⟨congrArg (fun q : Space H => q.snd.snd) he, hn⟩

private theorem second_normal {p u : Space H}
    (hu : u ∈ limitingNormalConeAt (second ⁻¹' lpEpigraph g) p) :
    u.snd.fst = 0 ∧ WithLp.toLp 2 (u.fst, u.snd.snd) ∈
      limitingNormalConeAt (lpEpigraph g) (second p) := by
  obtain ⟨he, hn⟩ := cylinder_normal (second (H := H)) (fun y => triple y.fst 0 y.snd)
    (by unfold triple; fun_prop) (fun _ => rfl) (by
      intro z y
      simp [triple, WithLp.prod_inner_apply]
      rfl) hu
  exact ⟨congrArg (fun q : Space H => q.snd.fst) he, hn⟩

/-- Opposite cylinder normals must be horizontal in both heights. -/
private theorem cylinder_qualification (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hfx : x ∈ effectiveDomain f) (hgx : x ∈ effectiveDomain g)
    (hcq : horizonSubdiff f x ∩ -horizonSubdiff g x = {0}) :
    let p := triple x (f x).toReal (g x).toReal
    limitingNormalConeAt (first ⁻¹' lpEpigraph f) p ∩
      -limitingNormalConeAt (second ⁻¹' lpEpigraph g) p = {0} := by
  intro p
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ?_)
  · rintro u ⟨hu, hu'⟩
    obtain ⟨hb, hn⟩ := first_normal hu
    obtain ⟨ha, hm⟩ := second_normal (Set.mem_neg.mp hu')
    simp only [WithLp.neg_snd, WithLp.neg_fst, neg_eq_zero] at ha hm
    rw [ha] at hn
    rw [hb, neg_zero] at hm
    have h : u.fst ∈ horizonSubdiff f x ∩ -horizonSubdiff g x :=
      ⟨⟨hfx, hf.ne_bot _, hn⟩, Set.mem_neg.mpr ⟨hgx, hg.ne_bot _, hm⟩⟩
    rw [hcq, Set.mem_singleton_iff] at h
    change triple u.fst u.snd.fst u.snd.snd = (0 : Space H)
    rw [h, ha, hb]
    rfl
  · rw [Set.mem_inter_iff, Set.mem_neg, neg_zero]
    exact ⟨regularNormalConeAt_subset_limitingNormalConeAt _ _
      (zero_mem_regularNormalConeAt_iff.mpr (hf.coe_toReal hfx).ge),
      regularNormalConeAt_subset_limitingNormalConeAt _ _
        (zero_mem_regularNormalConeAt_iff.mpr (hg.coe_toReal hgx).ge)⟩

end SubdiffCalculus

open SubdiffCalculus

variable [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The limiting subdifferential of a sum is contained in the sum of the limiting
subdifferentials when no nonzero horizon subgradients cancel. No convexity is required. -/
theorem limitingSubdiff_add_subset (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hlf : LowerSemicontinuous f) (hlg : LowerSemicontinuous g)
    (hfx : x ∈ effectiveDomain f) (hgx : x ∈ effectiveDomain g)
    (hcq : horizonSubdiff f x ∩ -horizonSubdiff g x = {0}) :
    limitingSubdiff (f + g) x ⊆ limitingSubdiff f x + limitingSubdiff g x := by
  intro v hv
  have hn := lift_limiting hf hg hlf hlg hfx hgx hv
  have hS := (isClosed_lpEpigraph hlf).preimage (first (H := H)).continuous_of_finiteDimensional
  have hT := (isClosed_lpEpigraph hlg).preimage (second (H := H)).continuous_of_finiteDimensional
  have hsum := limitingNormalConeAt_inter_subset (hS.isLocallyClosed.isLocallyClosedAt hn.1.1)
    (hT.isLocallyClosed.isLocallyClosedAt hn.1.2) (cylinder_qualification hf hg hfx hgx hcq) hn
  obtain ⟨u, hu, w, hw, he⟩ := Set.mem_add.mp hsum
  obtain ⟨hu₀, hnf⟩ := first_normal hu
  obtain ⟨hw₀, hng⟩ := second_normal hw
  have ha : u.snd.fst + w.snd.fst = -1 := congrArg (fun p : Space H => p.snd.fst) he
  have hb : u.snd.snd + w.snd.snd = -1 := congrArg (fun p : Space H => p.snd.snd) he
  rw [hw₀, add_zero] at ha
  rw [hu₀, zero_add] at hb
  rw [ha] at hnf
  rw [hb] at hng
  exact Set.mem_add.mpr ⟨u.fst, ⟨hfx, hf.ne_bot _, hnf⟩, w.fst, ⟨hgx, hg.ne_bot _, hng⟩,
    congrArg WithLp.fst he⟩

end Optimlib
