/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import Optimlib.Problem.Basic
public import Optimlib.Variational.EpiConvergence

/-!
# Convergence in minimization

Rockafellar and Wets, *Variational Analysis*, Theorem 7.33. In a proper metric space,
eventual level boundedness prevents minimizing sequences from escaping to infinity.
We use extended infima and require a finite value for membership in an argmin.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Optimlib

section Argmin

variable {X : Type*}

/-- Points attaining a finite infimum. An identically infinite objective has no solutions. -/
def argmin (g : X → EReal) : Set X := {x | g x ≠ ⊤ ∧ g x ≠ ⊥ ∧ g x = ⨅ y, g y}

/-- Membership requires finiteness and attainment. -/
theorem mem_argmin_iff {g : X → EReal} {x : X} :
    x ∈ argmin g ↔ g x ≠ ⊤ ∧ g x ≠ ⊥ ∧ g x = ⨅ y, g y := Iff.rfl

/-- For a proper objective it suffices to compare the value to the infimum. -/
theorem IsProperFunction.mem_argmin_iff {g : X → EReal} (hg : IsProperFunction g) {x : X} :
    x ∈ argmin g ↔ g x ≤ ⨅ y, g y := by
  obtain ⟨y, hy⟩ := hg.nonempty
  exact ⟨fun hx => hx.2.2.le, fun hx =>
    ⟨ne_top_of_le_ne_top hy (hx.trans (iInf_le g y)), hg.ne_bot x, hx.antisymm (iInf_le g x)⟩⟩

/-- Encoding feasibility by an indicator preserves the extended optimal value. -/
theorem iInf_add_convexIndicator (g : X → ℝ) (s : Set X) :
    (⨅ x, (g x : EReal) + convexIndicator s x) = optimalValue g s := by
  refine le_antisymm (le_optimalValue_iff.mpr fun x hx => ?_) (le_iInf fun x => ?_)
  · simpa [hx] using iInf_le (fun y => (g y : EReal) + convexIndicator s y) x
  · by_cases hx : x ∈ s
    · simpa [hx] using optimalValue_le g hx
    · simp [hx]

/-- The indicator formulation also preserves the feasible minimizers, even for an empty set. -/
theorem argmin_add_convexIndicator (g : X → ℝ) (s : Set X) :
    argmin (fun x => (g x : EReal) + convexIndicator s x) = minimizers g s := by
  ext x
  rw [mem_argmin_iff, iInf_add_convexIndicator, mem_minimizers_iff_optimalValue]
  by_cases hx : x ∈ s <;> simp [hx, eq_comm]

end Argmin

variable {E : Type*} [MetricSpace E] {F : ℕ → E → EReal} {f : E → EReal}

/-- At each real height a single bounded set must contain all sufficiently late sublevels.
Both the bound and the starting index may depend on the height. -/
def EventuallyLevelBounded (F : ℕ → E → EReal) : Prop :=
  ∀ a : ℝ, ∃ C : Set E, Bornology.IsBounded C ∧ ∀ᶠ n in atTop, {x | F n x ≤ (a : EReal)} ⊆ C

/-- Recovery alone bounds the upper limit of the optimal values. -/
theorem EpiConverges.limsup_iInf_le (h : EpiConverges F f) :
    limsup (fun n => ⨅ x, F n x) atTop ≤ ⨅ x, f x := by
  refine le_iInf fun x => ?_
  obtain ⟨u, _, hv⟩ := h.recovery x
  exact (limsup_le_limsup (.of_forall fun n => iInf_le (F n) (u n))).trans hv.limsup_eq.le

/-- Any subsequential limit of exact solutions solves the proper limiting problem.
This inclusion does not require a bound on the solutions. -/
theorem EpiConverges.outerLimit_argmin_subset (h : EpiConverges F f) (hf : IsProperFunction f) :
    outerLimit (fun n => argmin (F n)) ⊆ argmin f := by
  rintro x ⟨φ, hφ, u, hu, ht⟩
  apply hf.mem_argmin_iff.mpr
  calc
    f x ≤ liminf (fun n => F (φ n) (u n)) atTop := h.le_liminf_subseq hφ ht
    _ ≤ limsup (fun n => F (φ n) (u n)) atTop := liminf_le_limsup
    _ ≤ limsup (fun n => ⨅ y, F (φ n) y) atTop :=
      limsup_le_limsup (.of_forall fun n => (hu n).2.2.le)
    _ ≤ limsup (fun n => ⨅ y, F n y) atTop :=
      hφ.tendsto_atTop.limsup_comp_le_limsup (u := fun n => ⨅ y, F n y)
    _ ≤ ⨅ y, f y := h.limsup_iInf_le

variable [ProperSpace E]

/-- Under eventual level boundedness the extended optimal values converge, without
requiring attainment or even properness. -/
theorem EpiConverges.tendsto_iInf (h : EpiConverges F f) (hb : EventuallyLevelBounded F) :
    Tendsto (fun n => ⨅ x, F n x) atTop (𝓝 (⨅ x, f x)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ h.limsup_iInf_le
  refine EReal.le_of_forall_lt_iff_le.mp fun b hlow => ?_
  obtain ⟨C, hC, hsub⟩ := hb b
  -- Infinitely many low values yield a convergent subsequence at the same height.
  obtain ⟨φ, hφ, hm⟩ := extraction_of_frequently_atTop
    ((frequently_lt_of_liminf_lt (h := hlow)).and_eventually hsub)
  choose u hu using fun n => iInf_lt_iff.mp (hm n).1
  have hmem (n : ℕ) : u n ∈ closure C := subset_closure ((hm n).2 (hu n).le)
  obtain ⟨x, _, ψ, hψ, ht⟩ := hC.isCompact_closure.tendsto_subseq hmem
  exact (iInf_le f x).trans ((h.le_liminf_subseq (hφ.comp hψ) ht).trans
    (liminf_le_of_frequently_le (.of_forall fun n => (hu (ψ n)).le)))

private theorem compact_argmin_of_sublevel (hf : IsProperFunction f) (hc : LowerSemicontinuous f)
    {a : EReal} (ha : a ≠ ⊤) (hne : {x | f x ≤ a}.Nonempty)
    (hb : Bornology.IsBounded {x | f x ≤ a}) :
    (argmin f).Nonempty ∧ IsCompact (argmin f) ∧ argmin f ⊆ {x | f x ≤ a} := by
  have hK := Metric.isCompact_of_isClosed_isBounded (hc.isClosed_preimage a) hb
  obtain ⟨x, hx, hm⟩ := LowerSemicontinuousOn.exists_isMinOn hne hK (hc.lowerSemicontinuousOn _)
  have hxmin : f x ≤ ⨅ y, f y := by
    refine le_iInf fun y => ?_
    rcases le_total (f y) a with hy | hy
    · exact hm hy
    · exact le_trans hx hy
  have hsub : argmin f ⊆ {y | f y ≤ a} := fun y hy =>
    (hy.2.2.le.trans (iInf_le f x)).trans hx
  refine ⟨⟨x, ne_top_of_le_ne_top ha hx, hf.ne_bot x, hxmin.antisymm (iInf_le f x)⟩, ?_, hsub⟩
  apply hK.of_isClosed_subset _ hsub
  have he : argmin f = f ⁻¹' Iic (⨅ y, f y) := Set.ext fun _ => hf.mem_argmin_iff
  rw [he]
  exact hc.isClosed_preimage _

/-- Convergence in minimization (Rockafellar and Wets, Theorem 7.33). The limiting
minimum is finite and attained. The approximating solution sets are eventually nonempty,
compact and uniformly bounded. Only the outer inclusion is guaranteed. -/
theorem EpiConverges.minimization (h : EpiConverges F f) (hF : ∀ n, IsProperFunction (F n))
    (hFc : ∀ n, LowerSemicontinuous (F n)) (hf : IsProperFunction f)
    (hfc : LowerSemicontinuous f) (hb : EventuallyLevelBounded F) :
    Tendsto (fun n => ⨅ x, F n x) atTop (𝓝 (⨅ x, f x)) ∧
    (∃ a : ℝ, (⨅ x, f x) = (a : EReal)) ∧
    (argmin f).Nonempty ∧ IsCompact (argmin f) ∧
    (∀ᶠ n in atTop, (argmin (F n)).Nonempty ∧ IsCompact (argmin (F n))) ∧
    (∃ C : Set E, Bornology.IsBounded C ∧ ∀ᶠ n in atTop, argmin (F n) ⊆ C) ∧
    outerLimit (fun n => argmin (F n)) ⊆ argmin f := by
  obtain ⟨x, hx⟩ := hf.nonempty
  obtain ⟨b, hxb, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hx)
  obtain ⟨C, hC, hsub⟩ := hb b
  -- Recovery places the entire limiting sublevel in the closure of the same bounded set.
  have hlim : {y | f y ≤ f x} ⊆ closure C := by
    intro y hy
    obtain ⟨v, hv, hw⟩ := h.recovery y
    apply mem_closure_of_tendsto hv
    filter_upwards [hsub, hw.eventually_lt_const (lt_of_le_of_lt hy hxb)] with n hn hw'
    exact hn hw'.le
  obtain ⟨hne, hcompact, _⟩ := compact_argmin_of_sublevel hf hfc hx ⟨x, le_refl (f x)⟩
    (hC.closure.subset hlim)
  obtain ⟨u, _, hu⟩ := h.recovery x
  have htail : ∀ᶠ n in atTop, (argmin (F n)).Nonempty ∧ IsCompact (argmin (F n)) ∧
      argmin (F n) ⊆ C := by
    filter_upwards [hsub, hu.eventually_lt_const hxb] with n hn hun
    obtain ⟨hne', hc', hs'⟩ := compact_argmin_of_sublevel (hF n) (hFc n) (EReal.coe_ne_top b)
      ⟨u n, hun.le⟩ (hC.subset hn)
    exact ⟨hne', hc', hs'.trans hn⟩
  refine ⟨h.tendsto_iInf hb, ?_, hne, hcompact, htail.mono fun _ hn => ⟨hn.1, hn.2.1⟩,
    ⟨C, hC, htail.mono fun _ hn => hn.2.2⟩, h.outerLimit_argmin_subset hf⟩
  obtain ⟨z, hz⟩ := hne
  exact ⟨(f z).toReal, hz.2.2.symm.trans (hf.coe_toReal hz.1).symm⟩

/-- Approximate solutions with vanishing nonnegative tolerances are bounded. All cluster
points solve the limiting problem, so uniqueness gives convergence of the whole sequence.
The inequality is required only eventually; once it holds, its upper bound suffices. -/
theorem EpiConverges.approximateMinimizers (h : EpiConverges F f) (hF : ∀ n, IsProperFunction (F n))
    (hFc : ∀ n, LowerSemicontinuous (F n)) (hf : IsProperFunction f)
    (hfc : LowerSemicontinuous f) (hb : EventuallyLevelBounded F)
    {ε : ℕ → ℝ} {u : ℕ → E} (_hε : ∀ n, 0 ≤ ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, F n (u n) ≤ (⨅ x, F n x) + (ε n : EReal)) :
    Bornology.IsBounded (range u) ∧ (∀ x, MapClusterPt x atTop u → x ∈ argmin f) ∧
    ∀ x, argmin f = {x} → Tendsto u atTop (𝓝 x) := by
  obtain ⟨hv, ⟨a, ha⟩, _⟩ := h.minimization hF hFc hf hfc hb
  have hsum : Tendsto (fun n => (⨅ x, F n x) + (ε n : EReal)) atTop (𝓝 (⨅ x, f x)) := by
    have hc := EReal.continuousAt_add (p := (⨅ x, f x, ((0 : ℝ) : EReal)))
      (.inr (EReal.coe_ne_bot 0)) (.inr (EReal.coe_ne_top 0))
    simpa only [Function.comp_def, EReal.coe_zero, add_zero] using
      hc.tendsto.comp (hv.prodMk_nhds (EReal.tendsto_coe.mpr hε₀))
  have ht : Tendsto (fun n => F n (u n)) atTop (𝓝 (⨅ x, f x)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hv hsum (.of_forall fun n => iInf_le _ _) hu
  obtain ⟨C, hC, hsub⟩ := hb (a + 1)
  have hlt : (⨅ x, f x) < ((a + 1 : ℝ) : EReal) := ha.trans_lt (EReal.coe_lt_coe (lt_add_one _))
  have hmem : ∀ᶠ n in atTop, u n ∈ C := by
    filter_upwards [hsub, ht.eventually_lt_const hlt] with n hn hn'
    exact hn hn'.le
  have hcluster (x : E) (hx : MapClusterPt x atTop u) : x ∈ argmin f := by
    obtain ⟨φ, hφ, hφx⟩ := hx.tendsto_subseq
    exact hf.mem_argmin_iff.mpr ((h.le_liminf_subseq hφ hφx).trans
      (ht.comp hφ.tendsto_atTop).liminf_eq.le)
  refine ⟨?_, hcluster, fun x hx => ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hmem
    apply (((finite_Iio N).image u).isBounded.union hC).subset
    rintro _ ⟨n, rfl⟩
    rcases lt_or_ge n N with hn | hn
    · exact Or.inl ⟨n, hn, rfl⟩
    · exact Or.inr (hN n hn)
  · apply hC.isCompact_closure.tendsto_nhds_of_unique_mapClusterPt
      (hmem.mono fun _ hn => subset_closure hn)
    intro y _ hy
    simpa [hx] using hcluster y hy

end Optimlib
