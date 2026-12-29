module

public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Optimlib.Convex.Epigraph
import Optimlib.Algorithm.Proximal

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter Set

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → EReal} {μ : ℝ} {x y u v : H}

def IsStronglyConvex (f : H → EReal) (μ : ℝ) : Prop :=
  Convex ℝ (realEpigraph (fun x => f x - ↑(μ / 2 * ‖x‖ ^ 2 : ℝ)))

omit [InnerProductSpace ℝ H] in
private theorem domain_sub_quadratic (f : H → EReal) (μ : ℝ) :
    effectiveDomain (fun x => f x - ↑(μ / 2 * ‖x‖ ^ 2 : ℝ)) = effectiveDomain f := by
  ext x
  simp only [mem_effectiveDomain]
  constructor
  · intro h e
    exact h (by rw [e, EReal.top_sub_coe])
  · intro h e
    apply h
    rw [← EReal.sub_add_cancel (a := f x) (b := μ / 2 * ‖x‖ ^ 2), e,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]

omit [InnerProductSpace ℝ H] in
private theorem proper_sub_quadratic (hf : IsProperFunction f) (μ : ℝ) :
    IsProperFunction (fun x => f x - ↑(μ / 2 * ‖x‖ ^ 2 : ℝ)) := by
  refine ⟨fun x e => hf.ne_bot x ?_, by rw [domain_sub_quadratic]; exact hf.nonempty⟩
  rw [← EReal.sub_add_cancel (a := f x) (b := μ / 2 * ‖x‖ ^ 2), e, EReal.bot_add]

theorem isStronglyConvex_iff_strongConvexOn (hf : IsProperFunction f) :
    IsStronglyConvex f μ ↔ StrongConvexOn (effectiveDomain f) μ (fun x => (f x).toReal) := by
  rw [IsStronglyConvex, convex_realEpigraph_iff_on_domain (proper_sub_quadratic hf μ),
    domain_sub_quadratic, strongConvexOn_iff_convex]
  have he : EqOn (fun x => (f x - ↑(μ / 2 * ‖x‖ ^ 2 : ℝ)).toReal)
      (fun x => (f x).toReal - μ / 2 * ‖x‖ ^ 2) (effectiveDomain f) := by
    intro x hx
    simp only [EReal.toReal_sub hx (hf.ne_bot x) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe]
  exact ⟨fun h => h.congr he, fun h => h.congr he.symm⟩

theorem isStronglyConvex_coe_iff {g : H → ℝ} :
    IsStronglyConvex (fun x => (g x : EReal)) μ ↔ StrongConvexOn univ μ g := by
  simp [isStronglyConvex_iff_strongConvexOn (isProperFunction_coe g)]

theorem IsStronglyConvex.convex_realEpigraph (hs : IsStronglyConvex f μ)
    (hf : IsProperFunction f) (hμ : 0 ≤ μ) : Convex ℝ (realEpigraph f) := by
  rw [convex_realEpigraph_iff_on_domain hf, ← strongConvexOn_zero]
  exact ((isStronglyConvex_iff_strongConvexOn hf).mp hs).mono hμ

theorem IsStronglyConvex.quadratic_support (hs : IsStronglyConvex f μ)
    (hf : IsProperFunction f) (hu : u ∈ convexSubdiff f x) (hy : y ∈ effectiveDomain f) :
    (f x).toReal + ⟪u, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ (f y).toReal := by
  have h := (isStronglyConvex_iff_strongConvexOn hf).mp hs
  have hlim : Tendsto (fun t : ℝ => (f x).toReal + ⟪u, y - x⟫ +
      (1 - t) * (μ / 2 * ‖y - x‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((f x).toReal + ⟪u, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2)) := by
    have hc : Continuous (fun t : ℝ => (f x).toReal + ⟪u, y - x⟫ +
        (1 - t) * (μ / 2 * ‖y - x‖ ^ 2)) := by fun_prop
    simpa only [sub_zero, one_mul] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply le_of_tendsto hlim
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hz := h.1 hy hu.1 ht.1.le (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)
  have hle := ((mem_convexSubdiff_iff_on_domain hf hu.1).mp hu _ hz).trans
    (h.2 hy hu.1 ht.1.le (sub_nonneg.mpr ht.2) (add_sub_cancel _ _))
  rw [show t • y + (1 - t) • x - x = t • (y - x) by rw [sub_smul, one_smul, smul_sub]; abel,
    real_inner_smul_right, smul_eq_mul, smul_eq_mul] at hle
  apply le_of_mul_le_mul_left _ ht.1
  linarith only [hle]

private theorem strong_mono_of_support
    (hs : ∀ x u, u ∈ convexSubdiff f x → ∀ y ∈ effectiveDomain f,
      (f x).toReal + ⟪u, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ (f y).toReal)
    (hu : u ∈ convexSubdiff f x) (hv : v ∈ convexSubdiff f y) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪u - v, x - y⟫ := by
  have h := hs x u hu y hv.1
  rw [norm_sub_rev, ← neg_sub x y, inner_neg_right] at h
  rw [inner_sub_left]
  linarith only [h, hs y v hv x hu.1]

private theorem quadratic_shift (x y u : H) (μ : ℝ) :
    ⟪u - μ • x, y - x⟫ - μ / 2 * ‖x‖ ^ 2 + μ / 2 * ‖y‖ ^ 2 =
      ⟪u, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 := by
  rw [inner_sub_left, real_inner_smul_left, inner_sub_right x, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, real_inner_comm x y]
  ring

variable [FiniteDimensional ℝ H]

theorem IsStronglyConvex.exists_mem_convexSubdiff (hs : IsStronglyConvex f μ)
    (hf : IsProperFunction f) (hl : LowerSemicontinuous f) (hμ : 0 < μ) (u : H) :
    ∃ x, u ∈ convexSubdiff f x := by
  let g := fun x => f x - ↑(μ / 2 * ‖x‖ ^ 2 : ℝ)
  have hg : IsProperFunction g := proper_sub_quadratic hf μ
  have hgl : LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph] at hl ⊢
    have he : realEpigraph g =
        (fun p : H × ℝ => (p.1, p.2 + μ / 2 * ‖p.1‖ ^ 2)) ⁻¹' realEpigraph f := by
      ext p
      simp only [mem_preimage, mem_realEpigraph, g, EReal.coe_add,
        EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
    rw [he]
    exact hl.preimage (by fun_prop)
  let p := prox g μ⁻¹ (μ⁻¹ • u)
  have hp : u - μ • p ∈ convexSubdiff g p := by
    simpa only [inv_inv, smul_sub, smul_inv_smul₀ hμ.ne', p] using
      prox_mem_convexSubdiff hg hs hgl (inv_pos.mpr hμ) (μ⁻¹ • u)
  have hd : effectiveDomain g = effectiveDomain f := domain_sub_quadratic f μ
  have hpd : p ∈ effectiveDomain f := hd ▸ (show p ∈ effectiveDomain g from hp.1)
  refine ⟨p, subgradient_of_support_on_domain hf hpd ?_⟩
  intro y hy
  have he (z : H) (hz : z ∈ effectiveDomain f) :
      (g z).toReal = (f z).toReal - μ / 2 * ‖z‖ ^ 2 := by
    unfold g
    rw [EReal.toReal_sub hz (hf.ne_bot z) (EReal.coe_ne_top _)
      (EReal.coe_ne_bot _), EReal.toReal_coe]
  have h := (mem_convexSubdiff_iff_on_domain hg hp.1).mp hp y (hd.symm ▸ hy)
  rw [he p hpd, he y hy] at h
  linarith only [h, quadratic_shift p y u μ, show 0 ≤ μ * ‖y - p‖ ^ 2 by positivity]

omit [FiniteDimensional ℝ H] in
private theorem midpoint_bound (d e w : H) {c : ℝ} (hc : 0 ≤ c) (hμ : 0 ≤ μ)
    (hw : w = (1 / 2 + μ / 2) • d - e) (hm : μ * ‖e‖ ^ 2 ≤ ⟪w, e⟫) :
    (c / 2 + μ / 4) * ‖d‖ ^ 2 ≤
      c * ‖e‖ ^ 2 + c * ‖d - e‖ ^ 2 + ⟪w, d - e⟫ := by
  have h : 0 ≤ (c / 2 + 1 / 2 + μ / 4) * ‖d - (2 : ℝ) • e‖ ^ 2 := by positivity
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  rw [hw, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hm
  rw [hw, norm_sub_sq_real, inner_sub_right, inner_sub_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm d e]
  linarith only [hm, h]

private theorem support_of_strong_mono (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (hμ : 0 ≤ μ)
    (hm : ∀ x y u v, u ∈ convexSubdiff f x → v ∈ convexSubdiff f y →
      μ * ‖x - y‖ ^ 2 ≤ ⟪u - v, x - y⟫) :
    ∀ x u, u ∈ convexSubdiff f x → ∀ y ∈ effectiveDomain f,
      (f x).toReal + ⟪u, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ (f y).toReal := by
  let S : Set ℝ := Iic (μ / 2) ∩ {c | ∀ x u, u ∈ convexSubdiff f x → ∀ y ∈ effectiveDomain f,
    (f x).toReal + ⟪u, y - x⟫ + c * ‖y - x‖ ^ 2 ≤ (f y).toReal}
  have h0 : 0 ∈ S := by
    refine ⟨show (0 : ℝ) ≤ μ / 2 by positivity, fun x u hu y hy => ?_⟩
    simpa only [zero_mul, add_zero] using (mem_convexSubdiff_iff_on_domain hf hu.1).mp hu y hy
  have hb : BddAbove S := ⟨μ / 2, fun _ h => h.1⟩
  have hcl : IsClosed S := by
    refine isClosed_Iic.inter ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  let c := sSup S
  have hcm : c ∈ S := hcl.csSup_mem ⟨0, h0⟩ hb
  have hcn : 0 ≤ c := le_csSup hb h0
  have hcu : c ≤ μ / 2 := hcm.1
  have hnext : c / 2 + μ / 4 ∈ S := by
    refine ⟨show c / 2 + μ / 4 ≤ μ / 2 by linarith, fun x u hu y hy => ?_⟩
    let z := x + (1 / 2 + μ / 2) • (y - x) + u
    let p := prox f 1 z
    have hp : z - p ∈ convexSubdiff f p := by
      simpa only [inv_one, one_smul, p] using prox_mem_convexSubdiff hf hc hl zero_lt_one z
    have h := midpoint_bound (y - x) (p - x) (z - p - u) hcn hμ
      (by unfold z; abel) (hm p x _ _ hp hu)
    rw [sub_sub_sub_cancel_right, inner_sub_left] at h
    have he : ⟪u, y - x⟫ = ⟪u, y - p⟫ + ⟪u, p - x⟫ := by rw [← inner_add_right, sub_add_sub_cancel]
    linarith only [he, h, hcm.2 x u hu p hp.1, hcm.2 p _ hp y hy]
  have he : μ / 2 = c := by
    have : c / 2 + μ / 4 ≤ c := le_csSup hb hnext
    linarith
  rw [he]
  exact hcm.2

theorem isStronglyConvex_iff_quadratic_support (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) (hμ : 0 ≤ μ) :
    IsStronglyConvex f μ ↔ ∀ x u, u ∈ convexSubdiff f x → ∀ y ∈ effectiveDomain f,
      (f x).toReal + ⟪u, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ (f y).toReal := by
  refine ⟨fun hs _ _ hu _ hy => hs.quadratic_support hf hu hy, fun hs => ?_⟩
  rw [isStronglyConvex_iff_strongConvexOn hf, strongConvexOn_iff_convex]
  have hd := convex_effectiveDomain hf hc
  refine ⟨hd, fun x hx y hy a b ha hb hab => ?_⟩
  let z := a • x + b • y
  let q := fun w => (f w).toReal - μ / 2 * ‖w‖ ^ 2
  change q z ≤ a * q x + b * q y
  by_contra! h
  have hlt : ↑(a * q x + b * q y + μ / 2 * ‖z‖ ^ 2 : ℝ) < f z := by
    apply lt_of_lt_of_eq _ (hf.coe_toReal (hd hx hy ha hb hab))
    exact EReal.coe_lt_coe_iff.mpr (lt_sub_iff_add_lt.mp h)
  obtain ⟨u, r, hr, hu⟩ := exists_affine_minorant_of_lt hf hc hl hlt
  let p := prox f 1 (z + u)
  let v := z + u - p
  have hp : v ∈ convexSubdiff f p := by
    simpa only [inv_one, one_smul, p, v] using prox_mem_convexSubdiff hf hc hl zero_lt_one (z + u)
  have hq (w : H) (hw : w ∈ effectiveDomain f) :
      q p + ⟪v - μ • p, w - p⟫ ≤ q w := by
    unfold q
    linarith only [hs p v hp w hw, quadratic_shift p w v μ]
  have hz : q p + ⟪v - μ • p, z - p⟫ ≤ a * q x + b * q y := by
    have he : z - p = a • (x - p) + b • (y - p) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left (hq x hx) ha, mul_le_mul_of_nonneg_left (hq y hy) hb,
      congrArg (fun t => t * q p) hab]
  have hu' := EReal.coe_le_coe_iff.mp ((hu p).trans (hf.coe_toReal hp.1).ge)
  have he : ⟪v, z - p⟫ = ‖z - p‖ ^ 2 + (⟪u, z⟫ - ⟪u, p⟫) := by
    rw [show v = z - p + u by unfold v; abel, inner_add_left, real_inner_self_eq_norm_sq,
      inner_sub_right]
  unfold q at hz hr
  linarith only [hz, hr, he, hu', quadratic_shift p z v μ, sq_nonneg ‖z - p‖,
    show 0 ≤ μ * ‖z - p‖ ^ 2 by positivity]

theorem isStronglyConvex_iff_convexSubdiff_strongMonotone (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) (hμ : 0 ≤ μ) :
    IsStronglyConvex f μ ↔ ∀ x y u v, u ∈ convexSubdiff f x → v ∈ convexSubdiff f y →
      μ * ‖x - y‖ ^ 2 ≤ ⟪u - v, x - y⟫ := by
  rw [isStronglyConvex_iff_quadratic_support hf hc hl hμ]
  exact ⟨fun hs _ _ _ _ => strong_mono_of_support hs, support_of_strong_mono hf hc hl hμ⟩

end Optimlib
