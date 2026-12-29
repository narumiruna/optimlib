module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Radon
public import Optimlib.Variational.ConvexNormal

@[expose] public section

set_option autoImplicit false

open Filter Metric
open scoped RealInnerProductSpace Topology

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {S : Set H} {x : H}

theorem exists_strict_separator_of_notMem [CompleteSpace H] (hne : S.Nonempty)
    (hcl : IsClosed S) (hc : Convex ℝ S) (hx : x ∉ S) :
    ∃ v : H, ‖v‖ = 1 ∧ ∃ p ∈ S, (∀ y ∈ S, ⟪v, y⟫ ≤ ⟪v, p⟫) ∧ ⟪v, p⟫ < ⟪v, x⟫ := by
  obtain ⟨p, hp⟩ := (existsUnique_sub_mem_regularNormalConeAt hne hcl hc x).exists
  obtain ⟨hpS, hnormal⟩ := (mem_regularNormalConeAt_iff_of_convex hc).mp hp
  have hne' : x - p ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hpS hx).symm
  have hpos := inv_pos.mpr (norm_pos_iff.mpr hne')
  refine ⟨‖x - p‖⁻¹ • (x - p), ?_, p, hpS, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne')]
  · intro y hy
    rw [← sub_nonpos, ← inner_sub_right, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (hnormal y hy)
  · rw [← sub_pos, ← inner_sub_right, real_inner_smul_left]
    exact mul_pos hpos (real_inner_self_pos.mpr hne')

theorem exists_unit_regularNormalConeAt_of_mem_frontier [FiniteDimensional ℝ H]
    (hcl : IsClosed S) (hc : Convex ℝ S) (hx : x ∈ frontier S) :
    ∃ v ∈ regularNormalConeAt S x, ‖v‖ = 1 := by
  have hxS := hcl.frontier_subset hx
  rw [frontier_eq_closure_inter_closure] at hx
  obtain ⟨z, hz, hzlim⟩ := mem_closure_iff_seq_limit.mp hx.2
  choose v hv p _ hp hlt using fun n =>
    exists_strict_separator_of_notMem ⟨x, hxS⟩ hcl hc (hz n)
  obtain ⟨u, hu, φ, hφ, hlim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq
    (fun n => mem_sphere_zero_iff_norm.mpr (hv n))
  refine ⟨u, (mem_regularNormalConeAt_iff_of_convex hc).mpr ⟨hxS, ?_⟩,
    mem_sphere_zero_iff_norm.mp hu⟩
  intro y hy
  rw [inner_sub_right, sub_nonpos]
  exact le_of_tendsto_of_tendsto (hlim.inner tendsto_const_nhds)
    (hlim.inner (hzlim.comp hφ.tendsto_atTop))
    (Eventually.of_forall fun n => (hp (φ n) y hy).trans (hlt (φ n)).le)

end Optimlib
