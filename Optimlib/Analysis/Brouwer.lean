/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Sperner
public import Optimlib.Variational.NaturalResidual

/-!
# Brouwer's fixed point theorem

Fully labeled cells of vanishing mesh give a fixed point on the probability simplex.
Translated, scaled orthonormal coordinates and metric projection then handle an arbitrary
nonempty compact convex set, without any assumption on its interior.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace Optimlib

/-- Probability vectors form a closed subset of the unit cube in Euclidean coordinates. -/
theorem isCompact_probabilitySimplex (ι : Type*) [Fintype ι] : IsCompact (probabilitySimplex ι) := by
  have hk : IsCompact (Set.Icc (0 : ι → ℝ) 1) := isCompact_Icc
  refine (hk.image (PiLp.continuous_toLp 2 (fun _ : ι => ℝ))).of_isClosed_subset
    (isClosed_probabilitySimplex ι) ?_
  intro x hx
  refine ⟨x.ofLp, ⟨hx.1, fun i => ?_⟩, rfl⟩
  exact (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2.le

private theorem probability_eq_of_le {ι : Type*} [Fintype ι] {x y : EuclideanSpace ℝ ι}
    (hx : x ∈ probabilitySimplex ι) (hy : y ∈ probabilitySimplex ι) (h : ∀ i, x i ≤ y i) :
    x = y := by
  ext i
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => h j)).mp (hx.2.trans hy.2.symm) i
    (Finset.mem_univ i)

section Simplex

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin (d + 1))
local notation "Δ" => probabilitySimplex (Fin (d + 1))

/-- Along one subsequence of meshes, all colors approach the same point. -/
private theorem exists_sperner_limit (color : V → Fin (d + 1))
    (hcolor : ∀ x ∈ Δ, 0 < x (color x)) :
    ∃ x ∈ Δ, ∀ i, ∃ u : ℕ → V, (∀ n, u n ∈ Δ) ∧ (∀ n, color (u n) = i) ∧
      Tendsto u atTop (𝓝 x) := by
  choose v hv hlab hnear using fun n : ℕ => exists_sperner_cluster (Nat.succ_pos n) color hcolor
  obtain ⟨x, hx, φ, hφ, ht⟩ := (isCompact_probabilitySimplex _).tendsto_subseq
    (x := fun n => v n 0) (fun n => hv n 0)
  have hmesh : Tendsto (fun n => 1 / ((φ n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  refine ⟨x, hx, fun i => ⟨fun n => v (φ n) i, fun n => hv _ _, fun n => hlab _ _, ?_⟩⟩
  have hcoord : Tendsto (fun n => (v (φ n) i).ofLp) atTop (𝓝 x.ofLp) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    apply (((PiLp.continuous_apply 2 _ k).tendsto _).comp ht).congr_dist
    simp only [Real.dist_eq, Function.comp_apply]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => hnear (φ n) 0 i k) hmesh
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp hcoord

/-- Brouwer on a simplex of dimension `d`, including the one-point case `d = 0`. -/
theorem exists_fixedPoint_probabilitySimplex {f : V → V} (hf : ContinuousOn f Δ)
    (hm : Set.MapsTo f Δ Δ) : ∃ x ∈ Δ, f x = x := by
  by_contra! hn
  have hex (x : V) (hx : x ∈ Δ) : ∃ i, f x i < x i := by
    by_contra! h
    exact hn x hx (probability_eq_of_le hx (hm hx) h).symm
  choose! color hcolor using hex
  obtain ⟨x, hx, hu⟩ := exists_sperner_limit color fun y hy =>
    ((hm hy).1 _).trans_lt (hcolor y hy)
  apply hn x hx
  apply probability_eq_of_le (hm hx) hx
  intro i
  obtain ⟨u, hmem, hlab, ht⟩ := hu i
  have hft := (hf x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hmem⟩)
  have he := PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) i
  refine le_of_tendsto_of_tendsto' ((he.tendsto _).comp hft) ((he.tendsto _).comp ht) fun n => ?_
  have h := hcolor _ (hmem n)
  rw [hlab] at h
  exact h.le

end Simplex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : Set H}

/-- Translate the coordinates into `[0, 2R]`, divide by more than `2dR` and add a
slack coordinate. The scale stays positive even when `d = 0`. -/
private theorem exists_simplex_coordinates {d : ℕ} (e : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hk : IsCompact C) :
    ∃ (a : H → EuclideanSpace ℝ (Fin (d + 1))) (b : EuclideanSpace ℝ (Fin (d + 1)) → H),
      Continuous a ∧ Continuous b ∧ Set.MapsTo a C (probabilitySimplex (Fin (d + 1))) ∧
      Function.LeftInverse b a := by
  obtain ⟨R, hR, hbound⟩ := hk.isBounded.exists_pos_norm_le
  let M : ℝ := d * (R + R) + 1
  have hM : 0 < M := by unfold M; positivity
  let c (x : H) (i : Fin d) := (e x i + R) / M
  let a (x : H) : EuclideanSpace ℝ (Fin (d + 1)) :=
    WithLp.toLp 2 (Fin.cons (1 - ∑ i, c x i) (c x))
  let b (y : EuclideanSpace ℝ (Fin (d + 1))) :=
    e.symm (WithLp.toLp 2 (fun i : Fin d => y i.succ * M - R))
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).comp
    refine continuous_pi fun i => ?_
    cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ, c] <;> fun_prop
  · unfold b
    fun_prop
  · intro x hx
    have hi (i) : -R ≤ e x i ∧ e x i ≤ R := by
      apply abs_le.mp
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (e x) i).trans ((e.norm_map x).le.trans (hbound x hx))
    have hsum : ∑ i, c x i ≤ 1 := by
      unfold c
      rw [← Finset.sum_div, div_le_one hM]
      calc
        _ ≤ ∑ _i : Fin d, (R + R) := Finset.sum_le_sum fun i _ => add_le_add (hi i).2 le_rfl
        _ ≤ M := by simp [M, mul_add]
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => exact sub_nonneg.mpr hsum
      | succ i => exact div_nonneg (neg_le_iff_add_nonneg.mp (hi i).1) hM.le
    · simp [a, Fin.sum_univ_succ]
  · intro x
    apply e.injective
    ext i
    simp [a, b, c, div_mul_cancel₀ _ hM.ne']

/-- **Brouwer's fixed point theorem** for a nonempty compact convex set in a
finite-dimensional real inner product space. Continuity is required only on the set. -/
theorem exists_fixedPoint_compact_convex [FiniteDimensional ℝ H] {f : H → H}
    (hne : C.Nonempty) (hk : IsCompact C) (hc : Convex ℝ C) (hf : ContinuousOn f C)
    (hm : Set.MapsTo f C C) : ∃ x ∈ C, f x = x := by
  obtain ⟨a, b, ha, hb, hmap, hba⟩ := exists_simplex_coordinates (stdOrthonormalBasis ℝ H).repr hk
  let r := metricProjection hne hk.isClosed hc ∘ b
  have hr : Continuous r := (lipschitzWith_metricProjection hne hk.isClosed hc).continuous.comp hb
  have hrC : Set.MapsTo r (probabilitySimplex _) C := fun _ _ => metricProjection_mem _ _ _ _
  obtain ⟨y, hy, hfix⟩ := exists_fixedPoint_probabilitySimplex
    (ha.comp_continuousOn (hf.comp hr.continuousOn hrC)) (hmap.comp (hm.comp hrC))
  refine ⟨r y, hrC hy, ?_⟩
  have hret (x) (hx : x ∈ C) : r (a x) = x := by
    unfold r
    rw [Function.comp_apply, hba x]
    exact metricProjection_of_mem _ _ _ hx
  exact (hret _ (hm (hrC hy))).symm.trans (congrArg r hfix)

end Optimlib
