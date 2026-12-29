/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.Peirce
public import Optimlib.Analysis.Jordan.Spectral
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib.IsJordanProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {prod : E → E → E} {e : E} (h : IsJordanProduct prod e) {x y : E}

theorem inner_idempotent_square (hx : prod x x = x) (u : E) :
    ⟪x, prod u u⟫ = 1 / 2 * ‖h.peirceHalf x u‖ ^ 2 + ‖h.peirceOne x u‖ ^ 2 := by
  have hz := h.peirceZero_mem hx u
  have hv := h.peirceHalf_mem hx u
  have hw := h.peirceOne_mem hx u
  conv_lhs => rw [← h.inner, ← h.peirce_decomposition x u]
  simp only [h.add_right, h.mem_peirce_zero.mp hz, h.mem_peirce.mp hv, h.mem_peirce_one.mp hw,
    zero_add, inner_add_left, inner_add_right, real_inner_smul_left,
    h.peirce_orthogonal (by norm_num) hv hz, h.peirce_orthogonal (by norm_num) hv hw,
    h.peirce_orthogonal (by norm_num) hw hz, h.peirce_orthogonal (by norm_num) hw hv,
    real_inner_self_eq_norm_sq, add_zero, mul_zero]

theorem leftMul_isPositive_of_idempotent (hx : prod x x = x) : (h.leftMul x).IsPositive := by
  refine (LinearMap.isPositive_iff _).mpr ⟨h.leftMul_isSymmetric x, fun u => ?_⟩
  rw [leftMul_apply, h.inner, h.inner_idempotent_square hx]
  positivity

theorem mem_peirce_zero_of_inner_square_eq_zero (hx : prod x x = x) {u : E}
    (hu : ⟪x, prod u u⟫ = 0) : u ∈ h.peirce x 0 := by
  rw [h.inner_idempotent_square hx,
    add_eq_zero_iff_of_nonneg_left (by positivity) (by positivity)] at hu
  have hh : (1 / 2 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, hh, false_or, sq_eq_zero_iff, norm_eq_zero] at hu
  have he := h.peirce_decomposition x u
  rw [hu.1, hu.2, add_zero, add_zero] at he
  exact he ▸ h.peirceZero_mem hx u

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {c : ι → E} {a : ι → ℝ}

noncomputable def squareCone : ProperCone ℝ E :=
  ProperCone.innerDual (Set.range fun u => h.leftMul u u)

theorem mem_squareCone_iff_inner_nonneg : x ∈ h.squareCone ↔ ∀ u, 0 ≤ ⟪x, prod u u⟫ := by
  rw [squareCone, ProperCone.mem_innerDual]
  constructor
  · intro hx u
    rw [real_inner_comm]
    exact hx ⟨u, rfl⟩
  · rintro hx _ ⟨u, rfl⟩
    rw [real_inner_comm]
    exact hx u

theorem mem_squareCone_iff_isPositive : x ∈ h.squareCone ↔ (h.leftMul x).IsPositive := by
  rw [h.mem_squareCone_iff_inner_nonneg, LinearMap.isPositive_iff,
    and_iff_right (h.leftMul_isSymmetric x)]
  simp only [leftMul_apply, h.inner]

theorem mem_squareCone_iff_nonneg (hc : h.SpectralIdempotents c) (hx : x = ∑ i, a i • c i) :
    x ∈ h.squareCone ↔ ∀ i, 0 ≤ a i := by
  constructor
  · intro hm i
    have hle := h.mem_squareCone_iff_inner_nonneg.mp hm (c i)
    rwa [← h.inner, h.comm x, hx, hc.prod_sum, real_inner_smul_left,
      mul_nonneg_iff_of_pos_right (real_inner_self_pos.mpr (hc.ne_zero i))] at hle
  · intro ha
    rw [h.mem_squareCone_iff_isPositive, hx, map_sum]
    simp_rw [map_smul]
    exact LinearMap.isPositive_sum _ fun i _ =>
      (h.leftMul_isPositive_of_idempotent (hc.idem i)).smul_of_nonneg (ha i)

theorem square_mem_squareCone (x : E) : prod x x ∈ h.squareCone := by
  obtain ⟨n, c, a, hc, rfl⟩ := h.exists_spectralIdempotents x
  exact (h.mem_squareCone_iff_nonneg hc (hc.prod_sum_sum a a)).mpr fun i => mul_self_nonneg _

theorem spectralMap_sqrt_sq (hx : x ∈ h.squareCone) :
    prod (h.spectralMap Real.sqrt x) (h.spectralMap Real.sqrt x) = x := by
  obtain ⟨n, c, a, hc, he⟩ := h.exists_spectralIdempotents x
  have ha := (h.mem_squareCone_iff_nonneg hc he).mp hx
  rw [h.spectralMap_eq_sum _ hc he, hc.prod_sum_sum, he]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.mul_self_sqrt (ha i)]

theorem mem_squareCone : x ∈ h.squareCone ↔ ∃ u, prod u u = x := by
  refine ⟨fun hx => ⟨_, h.spectralMap_sqrt_sq hx⟩, ?_⟩
  rintro ⟨u, rfl⟩
  exact h.square_mem_squareCone u

theorem coe_squareCone : (h.squareCone : Set E) = Set.range (fun x => prod x x) :=
  Set.ext fun _ => h.mem_squareCone

theorem range_square_eq_setOf_isPositive :
    Set.range (fun x => prod x x) = {y | (h.leftMul y).IsPositive} := by
  rw [← h.coe_squareCone]
  exact Set.ext fun _ => h.mem_squareCone_iff_isPositive

theorem setOf_isPositive_eq_setOf_inner_nonneg :
    {y | (h.leftMul y).IsPositive} = {y | ∀ u, 0 ≤ ⟪y, prod u u⟫} :=
  Set.ext fun _ => h.mem_squareCone_iff_isPositive.symm.trans h.mem_squareCone_iff_inner_nonneg

theorem innerDual_squareCone : ProperCone.innerDual (h.squareCone : Set E) = h.squareCone := by
  rw [h.coe_squareCone]
  rfl

theorem inner_nonneg_of_mem_squareCone (hx : x ∈ h.squareCone) (hy : y ∈ h.squareCone) :
    0 ≤ ⟪x, y⟫ := by
  obtain ⟨u, rfl⟩ := h.mem_squareCone.mp hy
  exact h.mem_squareCone_iff_inner_nonneg.mp hx u

theorem isClosed_squareCone : IsClosed (h.squareCone : Set E) := h.squareCone.isClosed

theorem convex_squareCone : Convex ℝ (h.squareCone : Set E) := h.squareCone.convex

theorem salient_squareCone : (h.squareCone : ConvexCone ℝ E).Salient := by
  intro x hx hne hneg
  have hh := h.inner_nonneg_of_mem_squareCone hx hneg
  rw [inner_neg_right, neg_nonneg, real_inner_self_nonpos] at hh
  exact hne hh

private theorem exists_sub_smul_mem (hx : x ∈ interior (h.squareCone : Set E)) (v : E) :
    ∃ t : ℝ, 0 < t ∧ x - t • v ∈ h.squareCone := by
  have hc : Continuous (fun t : ℝ => x - t • v) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), x - t • v ∈ h.squareCone :=
    eventually_nhdsWithin_of_eventually_nhds <|
      (hc.tendsto' 0 x (by simp)) (mem_interior_iff_mem_nhds.mp hx)
  exact (eventually_mem_nhdsWithin.and ht).exists

theorem inner_pos_of_mem_interior_squareCone (hx : x ∈ interior (h.squareCone : Set E))
    (hy : y ∈ h.squareCone) (hy0 : y ≠ 0) : 0 < ⟪x, y⟫ := by
  obtain ⟨t, ht, hm⟩ := h.exists_sub_smul_mem hx y
  have hh := h.inner_nonneg_of_mem_squareCone hm hy
  rw [inner_sub_left, real_inner_smul_left, sub_nonneg] at hh
  exact lt_of_lt_of_le (mul_pos ht (real_inner_self_pos.mpr hy0)) hh

theorem sub_smul_unit_mem_squareCone_iff (δ : ℝ) :
    x - δ • e ∈ h.squareCone ↔ ∀ u : E, δ * ‖u‖ ^ 2 ≤ ⟪x, prod u u⟫ := by
  rw [h.mem_squareCone_iff_inner_nonneg]
  exact forall_congr' fun u => by
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm _ e, h.inner_square_unit, sub_nonneg]

theorem mem_interior_squareCone_iff_bound :
    x ∈ interior (h.squareCone : Set E) ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ u : E, δ * ‖u‖ ^ 2 ≤ ⟪x, prod u u⟫ := by
  constructor
  · intro hx
    obtain ⟨δ, hδ, hm⟩ := h.exists_sub_smul_mem hx e
    exact ⟨δ, hδ, (h.sub_smul_unit_mem_squareCone_iff δ).mp hm⟩
  · rintro ⟨δ, hδ, hb⟩
    let L := h.leftMul.toContinuousBilinearMap
    have hc : Continuous (fun y => ‖L (x - y)‖) :=
      (L.continuous.comp (continuous_const.sub continuous_id)).norm
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [(hc.tendsto' x 0 (by simp)).eventually (eventually_lt_nhds hδ)] with y hy
    refine h.mem_squareCone_iff_inner_nonneg.mpr fun u => ?_
    have hle : ⟪x - y, prod u u⟫ ≤ δ * ‖u‖ ^ 2 := by
      rw [← h.inner, sq, ← mul_assoc]
      exact (real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_right
        ((L (x - y)).le_of_opNorm_le hy.le u) (norm_nonneg _)
    rw [inner_sub_left] at hle
    exact (sub_le_self_iff _).mp (hle.trans (hb u))

theorem unit_mem_interior_squareCone : e ∈ interior (h.squareCone : Set E) := by
  refine h.mem_interior_squareCone_iff_bound.mpr ⟨1, one_pos, fun u => ?_⟩
  rw [one_mul, real_inner_comm, h.inner_square_unit]

theorem mem_interior_squareCone_iff_pos (hc : h.SpectralIdempotents c) (hx : x = ∑ i, a i • c i) :
    x ∈ interior (h.squareCone : Set E) ↔ ∀ i, 0 < a i := by
  constructor
  · intro hm i
    have hpos := h.inner_pos_of_mem_interior_squareCone hm (h.square_mem_squareCone (c i))
      (by rw [hc.idem]; exact hc.ne_zero i)
    rwa [← h.inner, h.comm x, hx, hc.prod_sum, real_inner_smul_left,
      mul_pos_iff_of_pos_right (real_inner_self_pos.mpr (hc.ne_zero i))] at hpos
  · intro ha
    have hb : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ a i := by
      rcases isEmpty_or_nonempty ι with he | hn
      · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
      · obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
        exact ⟨a i, ha i, fun j => hi j (Finset.mem_univ j)⟩
    obtain ⟨δ, hδ, hd⟩ := hb
    have he : x - δ • e = ∑ i, (a i - δ) • c i := by
      simp only [sub_smul, Finset.sum_sub_distrib, hx, ← Finset.smul_sum, hc.sum_eq]
    have hm := (h.mem_squareCone_iff_nonneg hc he).mpr fun i => sub_nonneg.mpr (hd i)
    exact h.mem_interior_squareCone_iff_bound.mpr
      ⟨δ, hδ, (h.sub_smul_unit_mem_squareCone_iff δ).mp hm⟩

end Optimlib.IsJordanProduct
