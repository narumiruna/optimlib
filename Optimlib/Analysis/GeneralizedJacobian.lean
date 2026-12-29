/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Optimlib.Variational.GraphLimit

/-!
# Bouligand and Clarke generalized Jacobians

The Bouligand graph is the closure of the graph of genuine derivatives. Clarke
convexification is fiberwise. In finite dimensions, a local Lipschitz bound gives
compact, nonempty fibers and controls both families on the same neighborhood.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set Metric
open scoped NNReal Topology

namespace Optimlib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {x : E} {V : E →L[ℝ] F} {s : Set E} {K : ℝ≥0}

/-- Limits in operator norm of derivatives at differentiability points approaching `x`.
In particular, `fderiv` at a nondifferentiability point is not used. -/
def bJacobian (f : E → F) (x : E) : Set (E →L[ℝ] F) :=
  {V | (x, V) ∈ closure {p : E × (E →L[ℝ] F) | HasFDerivAt f p.2 p.1}}

/-- The Clarke generalized Jacobian is the convex hull of the Bouligand fiber. -/
def clarkeJacobian (f : E → F) (x : E) : Set (E →L[ℝ] F) :=
  convexHull ℝ (bJacobian f x)

/-- Exact approximation by a sequence of genuine derivatives, allowing constant sequences. -/
theorem mem_bJacobian_iff : V ∈ bJacobian f x ↔
    ∃ y : ℕ → E, (∀ n, DifferentiableAt ℝ f (y n)) ∧ Tendsto y atTop (𝓝 x) ∧
      Tendsto (fun n => fderiv ℝ f (y n)) atTop (𝓝 V) := by
  simp only [bJacobian, mem_ofPred_eq, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨p, hp, ht⟩
    refine ⟨fun n => (p n).1, fun n => (hp n).differentiableAt, ht.fst_nhds, ?_⟩
    exact ht.snd_nhds.congr fun n => (hp n).fderiv.symm
  · rintro ⟨y, hd, hy, hV⟩
    exact ⟨fun n => (y n, fderiv ℝ f (y n)), fun n => (hd n).hasFDerivAt, hy.prodMk_nhds hV⟩

/-- A derivative at the base point itself is admissible. -/
theorem mem_bJacobian_of_hasFDerivAt (hd : HasFDerivAt f V x) : V ∈ bJacobian f x :=
  subset_closure hd

/-- The `fderiv` version requires differentiability. -/
theorem fderiv_mem_bJacobian (hd : DifferentiableAt ℝ f x) : fderiv ℝ f x ∈ bJacobian f x :=
  mem_bJacobian_of_hasFDerivAt hd.hasFDerivAt

/-- Every Bouligand selection is a Clarke selection. -/
theorem bJacobian_subset_clarkeJacobian (f : E → F) (x : E) :
    bJacobian f x ⊆ clarkeJacobian f x := subset_convexHull ℝ _

/-- Clarke fibers are convex by construction. -/
theorem convex_clarkeJacobian (f : E → F) (x : E) : Convex ℝ (clarkeJacobian f x) :=
  convex_convexHull ℝ _

/-- Bouligand selections pass to joint limits, with no regularity assumption. -/
theorem mem_bJacobian_of_tendsto {u : ℕ → E} {W : ℕ → E →L[ℝ] F}
    (hu : Tendsto u atTop (𝓝 x)) (hW : Tendsto W atTop (𝓝 V))
    (hm : ∀ᶠ n in atTop, W n ∈ bJacobian f (u n)) : V ∈ bJacobian f x :=
  isClosed_closure.mem_of_tendsto (hu.prodMk_nhds hW) hm

/-- Outer semicontinuity of the Bouligand Jacobian at every point. -/
theorem outerSemicontinuousAt_bJacobian (f : E → F) (x : E) :
    OuterSemicontinuousAt (bJacobian f) x := by
  rintro u hu V ⟨φ, hφ, W, hm, hW⟩
  exact mem_bJacobian_of_tendsto (hu.comp hφ.tendsto_atTop) hW (.of_forall hm)

/-- The whole Bouligand graph is closed, even when some fibers are empty. -/
theorem isClosed_setValuedGraph_bJacobian (f : E → F) : IsClosed (setValuedGraph (bJacobian f)) :=
  forall_outerSemicontinuousAt_iff_isClosed_setValuedGraph.mp (outerSemicontinuousAt_bJacobian f)

/-- Each Bouligand fiber is closed. -/
theorem isClosed_bJacobian (f : E → F) (x : E) : IsClosed (bJacobian f x) :=
  isClosed_closure.preimage (continuous_const.prodMk continuous_id)

/-- Closed constraints satisfied by all nearby genuine derivatives persist under limits. -/
theorem bJacobian_subset_of_eventually {T : Set (E →L[ℝ] F)} (hT : IsClosed T)
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y → fderiv ℝ f y ∈ T) : bJacobian f x ⊆ T := by
  intro V hV
  obtain ⟨y, hd, hy, ht⟩ := mem_bJacobian_iff.mp hV
  exact hT.mem_of_tendsto ht ((hy.eventually h).mono fun n hn => hn (hd n))

/-- Closed convex constraints on nearby genuine derivatives persist under convexification. -/
theorem clarkeJacobian_subset_of_eventually {T : Set (E →L[ℝ] F)} (hT : IsClosed T)
    (hc : Convex ℝ T) (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y → fderiv ℝ f y ∈ T) :
    clarkeJacobian f x ⊆ T :=
  convexHull_min (bJacobian_subset_of_eventually hT h) hc

/-- A neighborhood Lipschitz bound controls every Bouligand operator norm. -/
theorem bJacobian_norm_le (hf : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x)
    (hV : V ∈ bJacobian f x) : ‖V‖ ≤ K := by
  rw [← mem_closedBall_zero_iff]
  refine bJacobian_subset_of_eventually isClosed_closedBall ?_ hV
  filter_upwards [eventually_eventually_nhds.mpr hs] with y hy hd
  exact mem_closedBall_zero_iff.mpr (hd.hasFDerivAt.le_of_lipschitzOn hy hf)

/-- Convexification preserves the same operator norm bound. -/
theorem clarkeJacobian_norm_le (hf : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x)
    (hV : V ∈ clarkeJacobian f x) : ‖V‖ ≤ K := by
  rw [← mem_closedBall_zero_iff]
  exact convexHull_min (fun _ h => mem_closedBall_zero_iff.mpr (bJacobian_norm_le hf hs h))
    (convex_closedBall _ _) hV

/-- One common bound works on all nearby Bouligand fibers. -/
theorem eventually_bJacobian_norm_le (hf : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∀ V ∈ bJacobian f y, ‖V‖ ≤ K := by
  filter_upwards [eventually_eventually_nhds.mpr hs] with y hy V hV using bJacobian_norm_le hf hy hV

/-- One common bound works on all nearby Clarke fibers. -/
theorem eventually_clarkeJacobian_norm_le (hf : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∀ V ∈ clarkeJacobian f y, ‖V‖ ≤ K := by
  filter_upwards [eventually_eventually_nhds.mpr hs] with y hy V hV using
    clarkeJacobian_norm_le hf hy hV

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

open MeasureTheory in
/-- Rademacher's theorem gives differentiability points arbitrarily near `x`.
The auxiliary Haar measure only needs the Borel structure. -/
theorem mem_closure_differentiableAt_of_lipschitzOnWith (hf : LipschitzOnWith K f s)
    (hs : s ∈ 𝓝 x) : x ∈ closure {y | DifferentiableAt ℝ f y} := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp hs
  have hB : MeasurableSet (ball x r) := isOpen_ball.measurableSet
  have hD := Measure.dense_of_ae ((ae_restrict_iff' hB).mp
    ((hf.mono hrS).ae_differentiableWithinAt (μ := Measure.addHaar) hB))
  refine mem_closure_iff_nhds.mpr fun t ht => ?_
  obtain ⟨y, ⟨hyt, hyb⟩, hy⟩ := mem_closure_iff_nhds.mp (hD x) _
    (inter_mem ht (ball_mem_nhds x hr))
  exact ⟨y, hyt, (hy hyb).differentiableAt (isOpen_ball.mem_nhds hyb)⟩

/-- A bounded sequence of nearby derivatives has a convergent subsequence. -/
theorem bJacobian_nonempty (hf : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x) :
    (bJacobian f x).Nonempty := by
  obtain ⟨y, hd, hy⟩ := mem_closure_iff_seq_limit.mp
    (mem_closure_differentiableAt_of_lipschitzOnWith hf hs)
  have hb : ∀ᶠ n in atTop, fderiv ℝ f (y n) ∈ closedBall 0 (K : ℝ) := by
    filter_upwards [hy.eventually (eventually_bJacobian_norm_le hf hs)] with n hn
    exact mem_closedBall_zero_iff.mpr (hn _ (fderiv_mem_bJacobian (hd n)))
  obtain ⟨V, _, φ, hφ, hV⟩ := (isCompact_closedBall _ _).tendsto_subseq' hb.frequently
  exact ⟨V, mem_bJacobian_iff.mpr ⟨y ∘ φ, fun n => hd (φ n), hy.comp hφ.tendsto_atTop, hV⟩⟩

/-- Local Lipschitz continuity guarantees a Clarke selection. -/
theorem clarkeJacobian_nonempty (hf : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x) :
    (clarkeJacobian f x).Nonempty :=
  (bJacobian_nonempty hf hs).mono (bJacobian_subset_clarkeJacobian f x)

/-- Local Lipschitz continuity makes the Bouligand fiber compact. -/
theorem isCompact_bJacobian (hf : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x) :
    IsCompact (bJacobian f x) :=
  (isCompact_closedBall 0 (K : ℝ)).of_isClosed_subset (isClosed_bJacobian f x)
    fun _ hV => mem_closedBall_zero_iff.mpr (bJacobian_norm_le hf hs hV)

/-- Carathéodory representation with a fixed index set. Unused indices have weight zero
and repeat a genuine Bouligand operator, not a default derivative. -/
theorem mem_clarkeJacobian_iff : V ∈ clarkeJacobian f x ↔
    ∃ (w : Fin (Module.finrank ℝ (E →L[ℝ] F) + 1) → ℝ)
      (z : Fin (Module.finrank ℝ (E →L[ℝ] F) + 1) → E →L[ℝ] F),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ bJacobian f x) ∧ ∑ i, w i • z i = V := by
  constructor
  · intro hV
    obtain ⟨z₀, hz₀⟩ := convexHull_nonempty_iff.mp (show (convexHull ℝ (bJacobian f x)).Nonempty
      from ⟨V, hV⟩)
    obtain ⟨ι, _, z, w, hz, hi, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hV
    let J := Fin (Module.finrank ℝ (E →L[ℝ] F) + 1)
    obtain ⟨e⟩ : Nonempty (ι ↪ J) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]
      exact hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1))
    let W : J → ℝ := Function.extend e w 0
    let Z : J → E →L[ℝ] F := Function.extend e z (fun _ => z₀)
    have hW (i : ι) : W (e i) = w i := e.injective.extend_apply _ _ _
    have hZ (i : ι) : Z (e i) = z i := e.injective.extend_apply _ _ _
    have h0 (j : J) (hj : j ∉ range e) : W j = 0 := Function.extend_apply' _ _ _ hj
    refine ⟨W, Z, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j ∈ range e
      · obtain ⟨i, rfl⟩ := hj
        exact (hW i).symm ▸ (hw i).le
      · exact le_of_eq (h0 j hj).symm
    · exact (Fintype.sum_of_injective e e.injective w W h0 fun i => (hW i).symm).symm.trans hw1
    · intro j
      by_cases hj : j ∈ range e
      · obtain ⟨i, rfl⟩ := hj
        rw [hZ]
        exact hz (mem_range_self i)
      · rw [show Z j = z₀ from Function.extend_apply' _ _ _ hj]
        exact hz₀
    · refine Eq.trans (Fintype.sum_of_injective e e.injective (fun i => w i • z i)
        (fun j => W j • Z j) ?_ ?_).symm hsum
      · intro j hj
        rw [h0 j hj, zero_smul]
      · intro i
        rw [hW, hZ]
  · rintro ⟨w, z, hw, hw1, hz, rfl⟩
    exact (convex_clarkeJacobian f x).sum_mem (fun i _ => hw i) hw1
      fun i _ => bJacobian_subset_clarkeJacobian f x (hz i)

/-- Local closed-graph criterion: Lipschitz continuity is required only near the limit input.
Weights and all operators in a fixed-size convex representation converge along one subsequence. -/
theorem mem_clarkeJacobian_of_tendsto (hf : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x)
    {u : ℕ → E} {W : ℕ → E →L[ℝ] F} (hu : Tendsto u atTop (𝓝 x))
    (hW : Tendsto W atTop (𝓝 V)) (hm : ∀ᶠ n in atTop, W n ∈ clarkeJacobian f (u n)) :
    V ∈ clarkeJacobian f x := by
  obtain ⟨φ, hφ, hsel⟩ := extraction_of_eventually_atTop
    (hm.and (hu.eventually (eventually_bJacobian_norm_le hf hs)))
  choose w z hw hw1 hz hsum using fun n => mem_clarkeJacobian_iff.mp (hsel n).1
  let J := Fin (Module.finrank ℝ (E →L[ℝ] F) + 1)
  have cw : IsCompact {w : J → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
    rw [ofPred_and, ofPred_forall, ← Convexity.StdSimplex.range_toFun_comp_weights]
    exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ J).continuous
  have cz : IsCompact {z : J → E →L[ℝ] F | ∀ i, z i ∈ closedBall 0 (K : ℝ)} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  obtain ⟨⟨w₀, z₀⟩, h0, ψ, hψ, ht⟩ := (cw.prod cz).tendsto_subseq (x := fun n => (w n, z n))
    fun n => ⟨⟨hw n, hw1 n⟩, fun i => mem_closedBall_zero_iff.mpr ((hsel n).2 _ (hz n i))⟩
  have hw' := tendsto_pi_nhds.mp ht.fst_nhds
  have hz' := tendsto_pi_nhds.mp ht.snd_nhds
  have ht' := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  refine mem_clarkeJacobian_iff.mpr ⟨w₀, z₀, h0.1.1, h0.1.2, ?_, ?_⟩
  · exact fun i => mem_bJacobian_of_tendsto (hu.comp ht') (hz' i) (.of_forall fun n => hz (ψ n) i)
  · have hlim : Tendsto (fun n => ∑ i, w (ψ n) i • z (ψ n) i) atTop (𝓝 (∑ i, w₀ i • z₀ i)) :=
      tendsto_finsetSum _ fun i _ => (hw' i).smul (hz' i)
    exact tendsto_nhds_unique_of_eventuallyEq hlim (hW.comp ht') (.of_forall fun n => hsum (ψ n))

/-- The Clarke family is outer semicontinuous at any point of local Lipschitz continuity. -/
theorem outerSemicontinuousAt_clarkeJacobian (hf : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x) :
    OuterSemicontinuousAt (clarkeJacobian f) x := by
  rintro u hu V ⟨φ, hφ, W, hm, hW⟩
  exact mem_clarkeJacobian_of_tendsto hf hs (hu.comp hφ.tendsto_atTop) hW (.of_forall hm)

/-- Local Lipschitz continuity at every input suffices for a globally closed Clarke graph. -/
theorem isClosed_setValuedGraph_clarkeJacobian (hf : LocallyLipschitz f) :
    IsClosed (setValuedGraph (clarkeJacobian f)) := by
  apply forall_outerSemicontinuousAt_iff_isClosed_setValuedGraph.mp
  intro x
  obtain ⟨K, s, hs, hK⟩ := hf x
  exact outerSemicontinuousAt_clarkeJacobian hK hs

/-- No closure operation is needed after convexification in finite dimensions. -/
theorem isCompact_clarkeJacobian (hf : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x) :
    IsCompact (clarkeJacobian f x) := by
  refine (isCompact_closedBall 0 (K : ℝ)).of_isClosed_subset (IsSeqClosed.isClosed ?_)
    fun _ hV => mem_closedBall_zero_iff.mpr (clarkeJacobian_norm_le hf hs hV)
  exact fun _ _ hm hW => mem_clarkeJacobian_of_tendsto hf hs tendsto_const_nhds hW (.of_forall hm)

/-- Nearby Bouligand fibers lie in every open neighborhood of the base fiber. -/
theorem upperHemicontinuousAt_bJacobian (hf : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x) :
    UpperHemicontinuousAt (bJacobian f) x := by
  refine UpperHemicontinuousAt.of_sequences (isCompact_closedBall 0 (K : ℝ)).isSeqCompact ?_
    fun _ hu _ hm _ hW => mem_bJacobian_of_tendsto hu hW (.of_forall hm)
  filter_upwards [eventually_bJacobian_norm_le hf hs] with y hy V hV using
    mem_closedBall_zero_iff.mpr (hy V hV)

/-- Nearby Clarke fibers lie in every open neighborhood of the base fiber. -/
theorem upperHemicontinuousAt_clarkeJacobian (hf : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x) :
    UpperHemicontinuousAt (clarkeJacobian f) x := by
  refine UpperHemicontinuousAt.of_sequences (isCompact_closedBall 0 (K : ℝ)).isSeqCompact ?_
    fun _ hu _ hm _ hW => mem_clarkeJacobian_of_tendsto hf hs hu hW (.of_forall hm)
  filter_upwards [eventually_clarkeJacobian_norm_le hf hs] with y hy V hV using
    mem_closedBall_zero_iff.mpr (hy V hV)

end Optimlib
