/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Optimality.CriticalCone
import Optimlib.Analysis.TangentSet
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Second-order necessity under LICQ

Turn the inequalities with positive multipliers into equalities. LICQ gives MFCQ
for this modified system, so each critical direction is tangent to a feasible set
on which the Lagrangian equals the objective. Stationarity and two applications of
the mean value theorem then give the Hessian condition.
-/

public section

set_option autoImplicit false

open Filter
open scoped RealInnerProductSpace Topology

namespace Optimlib.NLP

variable {X ι κ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {f : X → ℝ} {x d : X}

private theorem exists_nonneg_deriv {φ ψ : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h : ∀ s ∈ Set.Icc 0 t, HasDerivAt φ (ψ s) s) (hle : φ 0 ≤ φ t) :
    ∃ s ∈ Set.Ioo 0 t, 0 ≤ ψ s := by
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope φ ψ ht
    (fun s hs => (h s hs).continuousAt.continuousWithinAt)
    (fun s hs => h s (Set.Ioo_subset_Icc_self hs))
  exact ⟨s, hs, (div_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr ht.le)).trans_eq he.symm⟩

/-- On a segment from a stationary point, a nonnegative increment forces nonnegative
curvature somewhere on the segment. -/
private theorem exists_nonneg_curvature {t : ℝ} (ht : 0 < t) (h₀ : fderiv ℝ f x = 0)
    (hf : ∀ s ∈ Set.Icc 0 t, ContDiffAt ℝ 2 f (x + s • d)) (hle : f x ≤ f (x + t • d)) :
    ∃ s ∈ Set.Ioo 0 t, 0 ≤ directionalSecond f (x + s • d) d := by
  let l := fun s : ℝ => x + s • d
  have hl (s : ℝ) : HasDerivAt l d s := by
    simpa [l] using (((hasDerivAt_id' s).smul_const d).const_add x)
  let p := fun s => fderiv ℝ f (l s) d
  have hp : ∀ s ∈ Set.Icc 0 t, HasDerivAt (f ∘ l) (p s) s := fun s hs =>
    ((hf s hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hl s)
  obtain ⟨u, hu, hpu⟩ := exists_nonneg_deriv ht hp (by simpa [l] using hle)
  have hq : ∀ s ∈ Set.Icc 0 u, HasDerivAt p (directionalSecond f (l s) d) s := by
    intro s hs
    have hd : DifferentiableAt ℝ (fderiv ℝ f) (l s) :=
      ((hf s (Set.Icc_subset_Icc_right hu.2.le hs)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    have hs' := (hd.hasFDerivAt.comp_hasDerivAt s (hl s)).clm_apply (hasDerivAt_const s d)
    rw [map_zero, add_zero] at hs'
    exact hs'
  obtain ⟨s, hs, he⟩ := exists_nonneg_deriv hu.1 hq (by simpa [p, l, h₀] using hpu)
  exact ⟨s, ⟨hs.1, hs.2.trans hu.2⟩, he⟩

/-- At a stationary local minimum on an arbitrary set the Hessian is nonnegative
on the positive tangent cone. -/
private theorem nonneg_directionalSecond_of_tangent {S : Set X} (hx : x ∈ S)
    (hmin : IsLocalMinOn f S x) (hf : ContDiffAt ℝ 2 f x) (h₀ : fderiv ℝ f x = 0)
    (hd : d ∈ posTangentConeAt S x) : 0 ≤ directionalSecond f x d := by
  obtain ⟨t, ht, v, hv, hS⟩ := (mem_posTangentConeAt_iff_exists_tendsto hx).mp hd
  obtain ⟨ht₀, htpos⟩ := tendsto_nhdsWithin_iff.mp ht
  have hlim : Tendsto (fun n => x + t n • v n) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (ht₀.smul hv)
  have hle : ∀ᶠ n in atTop, f x ≤ f (x + t n • v n) :=
    (tendsto_nhdsWithin_iff.mpr ⟨hlim, hS⟩).eventually hmin
  by_contra! hneg
  have hc := ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)).continuousAt
  have hcont : ContinuousAt (fun p : X × X => directionalSecond f p.1 p.2) (x, d) :=
    ((hc.comp continuousAt_fst).clm_apply continuousAt_snd).clm_apply continuousAt_snd
  have hn : ∀ᶠ p : X × X in 𝓝 (x, d), ContDiffAt ℝ 2 f p.1 ∧
      directionalSecond f p.1 p.2 < 0 :=
    (continuousAt_fst.eventually (hf.eventually (by simp))).and
      (hcont.eventually (gt_mem_nhds hneg))
  obtain ⟨U, hU, V, hV, huv⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n, htn, hfn, hxn, hvn⟩ := (htpos.and (hle.and
    ((hlim.eventually (Metric.ball_mem_nhds _ hr)).and (hv.eventually hV)))).exists
  have hseg (s : ℝ) (hs : s ∈ Set.Icc 0 (t n)) : (x + s • v n, v n) ∈ U ×ˢ V := by
    refine ⟨hball ?_, hvn⟩
    have hs' : s / t n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 (le_of_lt htn), (div_le_one htn).mpr hs.2⟩
    simpa [smul_smul, div_mul_cancel₀ _ (ne_of_gt htn)] using
      (convex_ball x r).add_smul_sub_mem (Metric.mem_ball_self hr) hxn hs'
  obtain ⟨s, hs, hs'⟩ := exists_nonneg_curvature htn h₀ (fun s hs => (huv (hseg s hs)).1) hfn
  exact (huv (hseg s (Set.Ioo_subset_Icc_self hs))).2.not_ge hs'

variable [FiniteDimensional ℝ X] [Fintype ι] [Fintype κ]
  {g : ι → X → ℝ} {h : κ → X → ℝ} {μ : ι → ℝ} {ν : κ → ℝ}

/-- Under LICQ every critical direction can be approached by feasible steps that
preserve complementarity with the given multipliers. -/
theorem LICQ.criticalCone_subset_posTangentConeAt (hq : LICQ g h x) (hk : KKT f g h x μ ν)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) x) (hh : ∀ j, ContDiffAt ℝ 1 (h j) x) :
    criticalCone f g h x ⊆ posTangentConeAt
      {y | y ∈ feasibleSet g h ∧ lagrangian f g h μ ν y = f y} x := by
  classical
  let G := fun i : {i // ¬ 0 < μ i} => g i
  let H := Sum.elim (fun i : {i // 0 < μ i} => g i) h
  have ha (i : ι) (hi : 0 < μ i) : i ∈ activeSet g x :=
    (mul_eq_zero.mp (hk.complementary i)).resolve_left hi.ne'
  have hx : x ∈ feasibleSet G H := by
    refine ⟨fun i => hk.feasible.1 i, ?_⟩
    rintro (i | j)
    · exact ha i i.2
    · exact hk.feasible.2 j
  have hm : MFCQ G H x := by
    constructor
    · intro b
      obtain ⟨w, hw, he⟩ := hq.exists_direction
        (fun i => if hi : 0 < μ i then b (.inl ⟨i, hi⟩) else 0) (fun j => b (.inr j))
      refine ⟨w, ?_⟩
      funext k
      rcases k with i | j
      · simpa [H, i.2] using hw i (ha i i.2)
      · exact he j
    · obtain ⟨w, hw, he⟩ := hq.exists_direction (fun i => if 0 < μ i then 0 else -1) 0
      refine ⟨w, ?_, ?_⟩
      · intro i hi
        exact (hw i hi).trans_lt (by simp [i.2])
      · rintro (i | j)
        · simpa [H, i.2] using hw i (ha i i.2)
        · exact he j
  have hsub : feasibleSet G H ⊆ {y | y ∈ feasibleSet g h ∧ lagrangian f g h μ ν y = f y} := by
    intro y hy
    have he (j : κ) : h j y = 0 := hy.2 (.inr j)
    have hc (i : ι) : μ i * g i y = 0 := by
      by_cases hi : 0 < μ i
      · exact mul_eq_zero_of_right _ (hy.2 (.inl ⟨i, hi⟩))
      · exact mul_eq_zero_of_left (le_antisymm (not_lt.mp hi) (hk.nonneg i)) _
    refine ⟨⟨?_, he⟩, by simp [lagrangian, hc, he]⟩
    intro i
    by_cases hi : 0 < μ i
    · exact (hy.2 (.inl ⟨i, hi⟩)).le
    · exact hy.1 ⟨i, hi⟩
  have hH : ∀ j, ContDiffAt ℝ 1 (H j) x := by
    rintro (i | j)
    · exact hg i
    · exact hh j
  apply Set.Subset.trans (b := posTangentConeAt (feasibleSet G H) x) _ (posTangentConeAt_mono hsub)
  rw [hm.posTangentConeAt_eq_linearizedCone hx (fun i => (hg i).differentiableAt one_ne_zero) hH]
  intro d hd
  refine ⟨fun i hi => hd.1.1 i hi, ?_⟩
  rintro (i | j)
  · exact hk.inner_gradient_eq_zero_of_pos hd i.2
  · exact hd.1.2 j

/-- The second-order necessary condition for the KKT multipliers at an LICQ local minimum. -/
theorem LICQ.lagrangianHessian_nonneg (hq : LICQ g h x) (hk : KKT f g h x μ ν)
    (hmin : IsLocalMinOn f (feasibleSet g h) x) (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (hd : d ∈ criticalCone f g h x) : 0 ≤ lagrangianHessian f g h x μ ν d := by
  have ht := hq.criticalCone_subset_posTangentConeAt hk (fun i => (hg i).of_le (by norm_num))
    (fun j => (hh j).of_le (by norm_num)) hd
  let S := {y | y ∈ feasibleSet g h ∧ lagrangian f g h μ ν y = f y}
  have hx : x ∈ S := ⟨hk.feasible, hk.lagrangian_eq⟩
  apply nonneg_directionalSecond_of_tangent hx _
    (contDiffAt_lagrangian hf hg hh μ ν) (hk.fderiv_lagrangian (hf.differentiableAt (by simp))
      (fun i => (hg i).differentiableAt (by simp)) (fun j => (hh j).differentiableAt (by simp))) ht
  refine (hmin.mono (s := S) (fun _ hy => hy.1)).congr ?_ hx
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact hy.2.symm

/-- LICQ gives KKT multipliers and nonnegative Lagrangian curvature on every critical direction. -/
theorem LICQ.exists_kkt_lagrangianHessian_nonneg (hq : LICQ g h x) (hx : x ∈ feasibleSet g h)
    (hmin : IsLocalMinOn f (feasibleSet g h) x) (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) :
    ∃ μ ν, KKT f g h x μ ν ∧ ∀ d ∈ criticalCone f g h x, 0 ≤ lagrangianHessian f g h x μ ν d := by
  obtain ⟨μ, ν, hk⟩ := hq.mfcq.exists_kkt hx hmin (hf.differentiableAt (by simp))
    (fun i => (hg i).differentiableAt (by simp)) (fun j => (hh j).of_le (by norm_num))
  exact ⟨μ, ν, hk, fun _ => hq.lagrangianHessian_nonneg hk hmin hf hg hh⟩

end Optimlib.NLP
