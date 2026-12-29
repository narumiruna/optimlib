/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Two variational consequences of convex structure

The mixed-system estimate fixes the target at zero. The subgradient identity uses
relative interior and is an equality, unlike a general limiting sum rule.
-/

set_option autoImplicit false

open Set Metric Filter Topology
open scoped Pointwise ENNReal

namespace Optimlib.Examples.VariationalBridges

section ErrorBound

variable {X κ τ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [Fintype κ] [Fintype τ]

open Mixed

/-- The product uses the max norm, hence the comparison with the sum costs a factor of two. -/
theorem subregular_mixed [FiniteDimensional ℝ X]
    (B : X →L[ℝ] EuclideanSpace ℝ κ) (A : X →L[ℝ] EuclideanSpace ℝ τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ d b, ∀ x ∈ polyhedron B d A b,
      MetricSubregularAt (fun z => {((B z - d)⁺, A z - b)}) x 0 K := by
  obtain ⟨H, hH, hh⟩ := exists_hoffman B A
  refine ⟨2 * H, by positivity, fun d b x hx => ?_⟩
  have hz (y : X) : (0 : EuclideanSpace ℝ κ × EuclideanSpace ℝ τ) ∈ ({((B y - d)⁺, A y - b)} : Set _) ↔
      y ∈ polyhedron B d A b := by
    rw [← violation_eq_zero_iff, violation, add_eq_zero_iff_of_nonneg_left (norm_nonneg _) (norm_nonneg _)]
    rw [mem_singleton_iff, eq_comm]
    simp [Prod.ext_iff]
  refine ⟨(hz x).mpr hx, by positivity, 1, one_pos, fun z _ => ?_⟩
  obtain ⟨p, hp, h⟩ := hh d b ⟨x, hx⟩ z
  refine (infEDist_le_edist_of_mem (show p ∈ {y | (0 : EuclideanSpace ℝ κ × EuclideanSpace ℝ τ) ∈
    ({((B y - d)⁺, A y - b)} : Set _) } from (hz p).mpr hp)).trans ?_
  rw [infEDist_singleton, edist_dist, edist_dist, ← ENNReal.ofReal_mul (by positivity),
    dist_eq_norm, dist_zero_left, Prod.norm_def]
  apply ENNReal.ofReal_le_ofReal
  refine h.trans ?_
  unfold violation
  rw [mul_comm 2, mul_assoc, two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_right _ _)) hH.le

theorem clipped :
    let F := fun x : ℝ => ({max x 0} : Set ℝ)
    {x | 0 ∈ F x} = Iic 0 ∧ MetricSubregularAt F 0 0 1 ∧ ¬ ∃ K, MetricRegularAt F 0 0 K := by
  intro F
  have he : {x | 0 ∈ F x} = Iic 0 := by ext x; simp [F]
  refine ⟨he, ⟨by simp [F], one_pos, 1, one_pos, fun x _ => ?_⟩, ?_⟩
  · rw [he, ENNReal.ofReal_one, one_mul]
    have hy : min x 0 ∈ Iic (0 : ℝ) := mem_Iic.mpr (min_le_right _ _)
    refine (infEDist_le_edist_of_mem hy).trans ?_
    simp only [F, infEDist_singleton, edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total x 0 with hx | hx
    · simp [min_eq_left hx, max_eq_right hx]
    · simp [min_eq_right hx, max_eq_left hx]
  · rintro ⟨K, _, _, r, hr, h⟩
    have hn : -r / 2 < 0 := by linarith
    have hs : {z | -r / 2 ∈ F z} = ∅ := by
      ext z
      exact iff_of_false (fun he => hn.not_ge ((mem_singleton_iff.mp he).symm ▸ le_max_right z 0))
        (notMem_empty _)
    have h' := h 0 (-r / 2) (by simpa using hr)
      (by rw [Real.dist_eq, sub_zero, abs_of_neg hn]; linarith)
    rw [hs, infEDist_empty] at h'
    rw [top_le_iff, show F 0 = {0} by simp [F], infEDist_singleton] at h'
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top _ _) h'

end ErrorBound

section Sum

variable {H : Type*} {f g : H → EReal}

private theorem split_height (hf : IsProperFunction f) (hg : IsProperFunction g)
    {x : H} {r : ℝ} : f x + g x ≤ (r : EReal) ↔
      ∃ a : ℝ, f x ≤ a ∧ g x ≤ ↑(r - a) := by
  constructor
  · intro h
    have hx : x ∈ effectiveDomain f := by
      intro hx
      rw [hx, EReal.top_add_of_ne_bot (hg.1 _)] at h
      exact (EReal.coe_ne_top r) (top_le_iff.mp h)
    refine ⟨(f x).toReal, (hf.coe_toReal hx).ge, ?_⟩
    rw [EReal.coe_sub, hf.coe_toReal hx, EReal.le_sub_iff_add_le (.inl (hf.1 _)) (.inl hx), add_comm]
    exact h
  · rintro ⟨a, ha, hb⟩
    exact (add_le_add ha hb).trans (by rw [← EReal.coe_add, add_sub_cancel])

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem convex_sum (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g)) :
    Convex ℝ (realEpigraph (f + g)) := by
  rintro ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab
  obtain ⟨u, hu, hu'⟩ := (split_height hf hg (x := x) (r := r)).mp hx
  obtain ⟨v, hv, hv'⟩ := (split_height hf hg (x := y) (r := s)).mp hy
  apply (split_height hf hg (x := a • x + b • y) (r := a * r + b * s)).mpr
  refine ⟨a * u + b * v, hcf (x := (x, u)) hu (y := (y, v)) hv ha hb hab, ?_⟩
  rw [show a * r + b * s - (a * u + b * v) = a * (r - u) + b * (s - v) by ring]
  exact hcg (x := (x, r - u)) hu' (y := (y, s - v)) hv' ha hb hab

/-- Closedness is unnecessary for the convex subgradient identification or this sum rule. -/
theorem limiting_sum [FiniteDimensional ℝ H] (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    {x : H} (hx : x ∈ effectiveDomain f) (hy : x ∈ effectiveDomain g)
    (hcq : ∃ z ∈ intrinsicInterior ℝ (effectiveDomain f),
      z ∈ intrinsicInterior ℝ (effectiveDomain g)) :
    limitingSubdiff (f + g) x = limitingSubdiff f x + limitingSubdiff g x := by
  have hp : IsProperFunction (f + g) := by
    refine ⟨fun y => EReal.add_ne_bot_iff.mpr ⟨hf.1 y, hg.1 y⟩, x, ?_⟩
    exact EReal.add_ne_top hx hy
  rw [limitingSubdiff_eq_convexSubdiff hp (convex_sum hf hg hcf hcg),
    limitingSubdiff_eq_convexSubdiff hf hcf, limitingSubdiff_eq_convexSubdiff hg hcg]
  exact convexSubdiff_add_of_ri hf hg hcf hcg hx hy hcq

end Sum

local notation "Plane" => WithLp 2 (ℝ × ℝ)

private noncomputable def horizontal : ℝ →L[ℝ] Plane :=
  ((WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.comp (LinearMap.inl ℝ ℝ ℝ)).toContinuousLinearMap

noncomputable def interval (a b : ℝ) := horizontal '' Icc a b

private theorem finite_ri {a b : ℝ} (h : a < 0) (k : 0 < b) :
    (0 : Plane) ∈ intrinsicInterior ℝ (effectiveDomain (convexIndicator (interval a b))) := by
  rw [effectiveDomain_convexIndicator, interval, intrinsicInterior_image_linear _ (convex_Icc _ _)]
  refine ⟨0, interior_subset_intrinsicInterior ?_, map_zero _⟩
  rw [interior_Icc]
  exact ⟨h, k⟩

private theorem convex_interval (a b : ℝ) :
    Convex ℝ (realEpigraph (convexIndicator (interval a b))) := by
  have he : realEpigraph (convexIndicator (interval a b)) = interval a b ×ˢ Ici (0 : ℝ) := by
    ext ⟨x, r⟩
    by_cases h : x ∈ interval a b <;> simp [mem_realEpigraph, h]
  rw [he]
  exact ((convex_Icc a b).linear_image horizontal.toLinearMap).prod (convex_Ici _)

theorem interval_discontinuous (a b : ℝ) (x : Plane)
    (hx : x ∈ effectiveDomain (convexIndicator (interval a b))) :
    ¬ ContinuousAt (convexIndicator (interval a b)) x := by
  intro h
  have hi : x ∈ interior (horizontal.range : Set Plane) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h.eventually_ne (mem_effectiveDomain.mp hx)] with y hy
    have hm : y ∈ effectiveDomain (convexIndicator (interval a b)) := hy
    rw [effectiveDomain_convexIndicator] at hm
    obtain ⟨z, _, rfl⟩ := hm
    exact ⟨z, rfl⟩
  have hu : WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) ∈ horizontal.range := by
    rw [horizontal.range.eq_top_of_nonempty_interior ⟨x, hi⟩]
    exact Submodule.mem_top
  obtain ⟨z, hz⟩ := hu
  exact zero_ne_one (congrArg WithLp.snd hz : (0 : ℝ) = 1)

/-- The segments overlap on the entire image of [-1,1], not only at the origin. -/
theorem segments :
    let S := interval (-2) 1
    let T := interval (-1) 2
    let a := convexIndicator S
    let b := convexIndicator T
    S ∩ T = interval (-1) 1 ∧ IsClosed S ∧ IsClosed T ∧
      limitingSubdiff (a + b) 0 = limitingSubdiff a 0 + limitingSubdiff b 0 := by
  intro S T a b
  have hinj : Function.Injective horizontal := by
    intro x y he
    exact congrArg WithLp.fst he
  have he : S ∩ T = interval (-1) 1 := by
    unfold S T interval
    rw [← image_inter hinj, Icc_inter_Icc]
    norm_num
  have hz : (0 : Plane) ∈ interval (-1) 1 := ⟨0, by norm_num, map_zero _⟩
  rw [← he] at hz
  refine ⟨he, (isCompact_Icc.image horizontal.continuous).isClosed,
    (isCompact_Icc.image horizontal.continuous).isClosed, ?_⟩
  exact limiting_sum (isProperFunction_convexIndicator_iff.mpr ⟨0, hz.1⟩)
    (isProperFunction_convexIndicator_iff.mpr ⟨0, hz.2⟩) (convex_interval _ _) (convex_interval _ _)
    (by rw [effectiveDomain_convexIndicator]; exact hz.1)
    (by rw [effectiveDomain_convexIndicator]; exact hz.2)
    ⟨0, finite_ri (by norm_num) (by norm_num), finite_ri (by norm_num) (by norm_num)⟩

end Optimlib.Examples.VariationalBridges

#print axioms Optimlib.Examples.VariationalBridges.interval
#print axioms Optimlib.Examples.VariationalBridges.subregular_mixed
#print axioms Optimlib.Examples.VariationalBridges.clipped
#print axioms Optimlib.Examples.VariationalBridges.limiting_sum
#print axioms Optimlib.Examples.VariationalBridges.interval_discontinuous
#print axioms Optimlib.Examples.VariationalBridges.segments
