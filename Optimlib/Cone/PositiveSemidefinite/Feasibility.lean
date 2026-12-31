module

public import Optimlib.Cone.PositiveSemidefinite.ConicProgram
public import Optimlib.Cone.PositiveSemidefinite.MinEigenvalue
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

@[expose] public section

set_option autoImplicit false

open Filter Set Topology
open scoped RealInnerProductSpace

noncomputable section

namespace Optimlib

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]

local notation "S" => SymmetricMatrix ι
local notation "E" => EuclideanSpace ℝ κ
local notation "K" => positiveSemidefiniteCone ι

section Primal

/-- Tang and Lim (2026), arXiv:2612.27844, equation (4). -/
def sdpPrimalMargin (A : S →L[ℝ] E) (b : E) : ℝ :=
  sSup ((fun x => min (A.adjoint x).minEigenvalue (-⟪b, x⟫)) '' {x : E | ‖x.ofLp‖ = 1})

private theorem isCompact_primalDomain (κ : Type*) [Fintype κ] :
    IsCompact {x : EuclideanSpace ℝ κ | ‖x.ofLp‖ = 1} := by
  let e := (EuclideanSpace.equiv κ ℝ).toHomeomorph
  rw [show {x : EuclideanSpace ℝ κ | ‖x.ofLp‖ = 1} = e ⁻¹' Metric.sphere 0 1 from
    Set.ext fun _ => mem_sphere_zero_iff_norm.symm]
  exact e.isCompact_preimage.mpr (isCompact_sphere _ _)

theorem isGreatest_sdpPrimalMargin [Nonempty κ] (A : S →L[ℝ] E) (b : E) :
    IsGreatest ((fun x => min (A.adjoint x).minEigenvalue (-⟪b, x⟫)) ''
      {x : E | ‖x.ofLp‖ = 1}) (sdpPrimalMargin A b) := by
  have hne : {x : E | ‖x.ofLp‖ = 1}.Nonempty := by
    obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : κ → ℝ))).mpr zero_le_one
    exact ⟨WithLp.toLp 2 x, mem_sphere_zero_iff_norm.mp hx⟩
  exact ((isCompact_primalDomain κ).image (by fun_prop)).isGreatest_sSup (hne.image _)

@[fun_prop] theorem continuous_sdpPrimalMargin (A : S →L[ℝ] E) :
    Continuous (sdpPrimalMargin A) := by
  unfold sdpPrimalMargin
  apply (isCompact_primalDomain κ).continuous_sSup
  fun_prop

variable [Nonempty κ]

theorem sdpPrimalMargin_nonneg_iff (A : S →L[ℝ] E) (b : E) :
    0 ≤ sdpPrimalMargin A b ↔ ∃ x ≠ 0, (A.adjoint x).toMatrix.PosSemidef ∧ ⟪b, x⟫ ≤ 0 := by
  have hmax := isGreatest_sdpPrimalMargin A b
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := hmax.1
    rw [← he, le_min_iff, SymmetricMatrix.minEigenvalue_nonneg_iff, neg_nonneg] at h
    exact ⟨x, by rintro rfl; simp at hx, h⟩
  · rintro ⟨x, hx, hp, hb⟩
    have hn := (WithLp.ofLp_eq_zero 2).not.mpr hx
    refine le_trans ?_ (hmax.2 (mem_image_of_mem _ (show ‖x.ofLp‖⁻¹ • x ∈
      {y : E | ‖y.ofLp‖ = 1} from norm_smul_inv_norm (𝕜 := ℝ) hn)))
    rw [le_min_iff, SymmetricMatrix.minEigenvalue_nonneg_iff, map_smul,
      SymmetricMatrix.toMatrix_smul, neg_nonneg, real_inner_smul_right]
    exact ⟨hp.smul (by positivity), mul_nonpos_of_nonneg_of_nonpos (by positivity) hb⟩

theorem sdpPrimalMargin_pos_iff (A : S →L[ℝ] E) (b : E) :
    0 < sdpPrimalMargin A b ↔ ∃ x, (A.adjoint x).toMatrix.PosDef ∧ ⟪b, x⟫ < 0 := by
  have hmax := isGreatest_sdpPrimalMargin A b
  constructor
  · intro h
    obtain ⟨x, _, he⟩ := hmax.1
    rw [← he, lt_min_iff, SymmetricMatrix.minEigenvalue_pos_iff, neg_pos] at h
    exact ⟨x, h⟩
  · rintro ⟨x, hp, hb⟩
    have hx : x ≠ 0 := by rintro rfl; simp at hb
    have hn := (WithLp.ofLp_eq_zero 2).not.mpr hx
    refine lt_of_lt_of_le ?_ (hmax.2 (mem_image_of_mem _ (show ‖x.ofLp‖⁻¹ • x ∈
      {y : E | ‖y.ofLp‖ = 1} from norm_smul_inv_norm (𝕜 := ℝ) hn)))
    rw [lt_min_iff, SymmetricMatrix.minEigenvalue_pos_iff, map_smul,
      SymmetricMatrix.toMatrix_smul, neg_pos, real_inner_smul_right]
    exact ⟨hp.smul (by positivity), mul_neg_of_pos_of_neg (by positivity) hb⟩

variable {A : SymmetricMatrix ι →L[ℝ] EuclideanSpace ℝ κ} {b : EuclideanSpace ℝ κ}

theorem sdpPrimalMargin_nonpos_of_mem_closure (hb : b ∈ closure (A '' (K : Set S))) :
    sdpPrimalMargin A b ≤ 0 := by
  apply le_of_not_gt
  rw [sdpPrimalMargin_pos_iff]
  rintro ⟨x, hp, hx⟩
  apply hx.not_ge
  apply (ProperCone.relative_hyperplane_separation (C := K) (f := A)).mp hb x
  rw [innerDual_positiveSemidefiniteCone]
  exact hp.posSemidef

theorem conicFeasible_eq_empty_of_sdpPrimalMargin_pos (h : 0 < sdpPrimalMargin A b) :
    conicFeasible K A b = ∅ := by
  apply eq_empty_of_forall_notMem
  intro X hX
  exact h.not_ge (sdpPrimalMargin_nonpos_of_mem_closure (subset_closure ⟨X, hX.2, hX.1⟩))

theorem sdpPrimalMargin_neg_iff :
    sdpPrimalMargin A b < 0 ↔ b ∈ interior (A '' (K : Set S)) := by
  constructor
  · intro h
    have hi : b ∈ interior (closure (A '' (K : Set S))) := by
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [(continuous_sdpPrimalMargin A).continuousAt.eventually (gt_mem_nhds h)]
        with z hz
      apply (ProperCone.relative_hyperplane_separation (C := K) (f := A)).mpr
      intro x hx
      rw [innerDual_positiveSemidefiniteCone] at hx
      by_cases hzero : x = 0
      · simp [hzero]
      exact le_of_not_gt fun hn => (show sdpPrimalMargin A z < 0 from hz).not_ge
        ((sdpPrimalMargin_nonneg_iff A z).mpr ⟨x, hzero, hx, hn.le⟩)
    have hc : Convex ℝ (A '' (K : Set S)) := (K).convex.linear_image A.toLinearMap
    have hne : (interior (A '' (K : Set S))).Nonempty := by
      rw [hc.interior_nonempty_iff_affineSpan_eq_top]
      apply top_unique
      rw [← hc.closure.interior_nonempty_iff_affineSpan_eq_top.mp ⟨b, hi⟩]
      exact affineSpan_le.mpr (closure_minimal (subset_affineSpan _ _)
        (affineSpan ℝ _).isClosed_of_finiteDimensional)
    rwa [hc.interior_closure_eq_interior_of_nonempty_interior hne] at hi
  · intro hi
    rw [← not_le, sdpPrimalMargin_nonneg_iff]
    rintro ⟨x, hx, hp, hb⟩
    have ht : Tendsto (fun t : ℝ => b - t • x) (𝓝[>] 0) (𝓝 b) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop : Continuous (fun t : ℝ => b - t • x)).tendsto'
        0 b (by simp))
    obtain ⟨t, ht, X, hX, he⟩ := (eventually_mem_nhdsWithin.and
      (ht.eventually (mem_interior_iff_mem_nhds.mp hi))).exists
    have hh := (mem_positiveSemidefiniteCone_iff_inner_nonneg ι _).mp hp X hX
    rw [ContinuousLinearMap.adjoint_inner_left, he, inner_sub_right, real_inner_smul_right,
      sub_nonneg, real_inner_comm b x] at hh
    exact (mul_pos (show 0 < t from ht) (real_inner_self_pos.mpr hx)).not_ge (hh.trans hb)

theorem conicFeasible_nonempty_of_sdpPrimalMargin_neg (h : sdpPrimalMargin A b < 0) :
    (conicFeasible K A b).Nonempty := by
  obtain ⟨X, hX, he⟩ := interior_subset (sdpPrimalMargin_neg_iff.mp h)
  exact ⟨X, he, hX⟩

end Primal

section Dual

/-- Tang and Lim (2026), arXiv:2612.27844, equation (135). -/
def sdpDualMargin (A : S →L[ℝ] E) (c : S) : ℝ :=
  sSup ((fun p : ℝ × E => (p.1 • c + A.adjoint p.2).minEigenvalue) ''
    {p | 0 ≤ p.1 ∧ ‖(p.1, p.2.ofLp)‖ = 1})

private theorem isCompact_dualDomain (κ : Type*) [Fintype κ] :
    IsCompact {p : ℝ × EuclideanSpace ℝ κ | 0 ≤ p.1 ∧ ‖(p.1, p.2.ofLp)‖ = 1} := by
  let e := (Homeomorph.refl ℝ).prodCongr (EuclideanSpace.equiv κ ℝ).toHomeomorph
  have hs : IsCompact {p : ℝ × EuclideanSpace ℝ κ | ‖(p.1, p.2.ofLp)‖ = 1} := by
    rw [show {p : ℝ × EuclideanSpace ℝ κ | ‖(p.1, p.2.ofLp)‖ = 1} = e ⁻¹' Metric.sphere 0 1
      from Set.ext fun _ => mem_sphere_zero_iff_norm.symm]
    exact e.isCompact_preimage.mpr (isCompact_sphere _ _)
  exact hs.inter_left (isClosed_le continuous_const continuous_fst)

theorem isGreatest_sdpDualMargin (A : S →L[ℝ] E) (c : S) :
    IsGreatest ((fun p : ℝ × E => (p.1 • c + A.adjoint p.2).minEigenvalue) ''
      {p | 0 ≤ p.1 ∧ ‖(p.1, p.2.ofLp)‖ = 1}) (sdpDualMargin A c) := by
  have hne : {p : ℝ × E | 0 ≤ p.1 ∧ ‖(p.1, p.2.ofLp)‖ = 1}.Nonempty :=
    ⟨(1, 0), zero_le_one, by simp [Prod.norm_def]⟩
  exact ((isCompact_dualDomain κ).image (by fun_prop)).isGreatest_sSup (hne.image _)

@[fun_prop] theorem continuous_sdpDualMargin (A : S →L[ℝ] E) :
    Continuous (sdpDualMargin A) := by
  unfold sdpDualMargin
  apply (isCompact_dualDomain κ).continuous_sSup
  fun_prop

private theorem exists_scaled_le_sdpDualMargin (A : S →L[ℝ] E) (c : S) {t : ℝ} {x : E}
    (ht : 0 ≤ t) (hne : (t, x.ofLp) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (r • (t • c + A.adjoint x)).minEigenvalue ≤ sdpDualMargin A c := by
  let r := ‖(t, x.ofLp)‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hne)
  refine ⟨r, hr, ?_⟩
  rw [smul_add, smul_smul, ← map_smul]
  exact (isGreatest_sdpDualMargin A c).2 (mem_image_of_mem _ (x := (r * t, r • x))
    ⟨mul_nonneg hr.le ht, norm_smul_inv_norm (𝕜 := ℝ) hne⟩)

omit [DecidableEq ι] [Nonempty ι] in
private theorem rescale_dual_slack (A : S →L[ℝ] E) (c : S) {t : ℝ} (ht : 0 < t) (x : E) :
    c - A.adjoint (-(t⁻¹ • x)) = t⁻¹ • (t • c + A.adjoint x) := by
  rw [smul_add, inv_smul_smul₀ ht.ne', map_neg, map_smul, sub_neg_eq_add]

theorem sdpDualMargin_nonneg_iff (A : S →L[ℝ] E) (c : S) :
    0 ≤ sdpDualMargin A c ↔ (conicDualFeasible K A c).Nonempty ∨
      ∃ x ≠ 0, (A.adjoint x).toMatrix.PosSemidef := by
  constructor
  · intro h
    obtain ⟨⟨t, x⟩, ⟨ht, hn⟩, he⟩ := (isGreatest_sdpDualMargin A c).1
    have hp := (SymmetricMatrix.minEigenvalue_nonneg_iff _).mp (h.trans_eq he.symm)
    change (t • c + A.adjoint x).toMatrix.PosSemidef at hp
    rcases (show 0 ≤ t from ht).eq_or_lt with hzero | ht'
    · subst t
      exact Or.inr ⟨x, by rintro rfl; simp at hn, by simpa using hp⟩
    · left
      refine ⟨-(t⁻¹ • x), mem_sdpDualFeasible_iff.mpr ?_⟩
      rw [rescale_dual_slack A c ht', SymmetricMatrix.toMatrix_smul]
      exact hp.smul (by positivity)
  · rintro (⟨y, hy⟩ | ⟨x, hx, hp⟩)
    · obtain ⟨r, hr, h⟩ := exists_scaled_le_sdpDualMargin A c (x := -y) zero_le_one (by simp)
      apply le_trans _ h
      rw [SymmetricMatrix.minEigenvalue_nonneg_iff, one_smul, map_neg, ← sub_eq_add_neg,
        SymmetricMatrix.toMatrix_smul]
      exact (mem_sdpDualFeasible_iff.mp hy).smul hr.le
    · obtain ⟨r, hr, h⟩ := exists_scaled_le_sdpDualMargin A c (x := x) le_rfl (by simp [hx])
      apply le_trans _ h
      rw [SymmetricMatrix.minEigenvalue_nonneg_iff, zero_smul, zero_add,
        SymmetricMatrix.toMatrix_smul]
      exact hp.smul hr.le

theorem sdpDualMargin_pos_iff (A : S →L[ℝ] E) (c : S) :
    0 < sdpDualMargin A c ↔ ∃ y, (c - A.adjoint y).toMatrix.PosDef := by
  constructor
  · intro h
    obtain ⟨⟨t, x⟩, ⟨ht, _⟩, he⟩ := (isGreatest_sdpDualMargin A c).1
    have hp : 0 < (t • c + A.adjoint x).minEigenvalue := h.trans_eq he.symm
    have hc : Continuous (fun s : ℝ => (s • c + A.adjoint x).minEigenvalue) := by fun_prop
    obtain ⟨s, hs, hpos⟩ := (eventually_mem_nhdsWithin.and
      ((hc.continuousWithinAt (s := Ioi t)).tendsto.eventually (lt_mem_nhds hp))).exists
    have hs' : 0 < s := lt_of_le_of_lt ht hs
    refine ⟨-(s⁻¹ • x), ?_⟩
    rw [rescale_dual_slack A c hs', SymmetricMatrix.toMatrix_smul]
    exact ((SymmetricMatrix.minEigenvalue_pos_iff _).mp hpos).smul (by positivity)
  · rintro ⟨y, hy⟩
    obtain ⟨r, hr, h⟩ := exists_scaled_le_sdpDualMargin A c (x := -y) zero_le_one (by simp)
    apply lt_of_lt_of_le _ h
    rw [SymmetricMatrix.minEigenvalue_pos_iff, one_smul, map_neg, ← sub_eq_add_neg,
      SymmetricMatrix.toMatrix_smul]
    exact hy.smul hr

variable {A : SymmetricMatrix ι →L[ℝ] EuclideanSpace ℝ κ} {c : SymmetricMatrix ι}

theorem conicDualFeasible_eq_empty_of_sdpDualMargin_neg (h : sdpDualMargin A c < 0) :
    conicDualFeasible K A c = ∅ :=
  not_nonempty_iff_eq_empty.mp fun hn => h.not_ge ((sdpDualMargin_nonneg_iff A c).mpr (.inl hn))

theorem conicDualFeasible_nonempty_of_sdpDualMargin_pos (h : 0 < sdpDualMargin A c) :
    (conicDualFeasible K A c).Nonempty := by
  obtain ⟨y, hy⟩ := (sdpDualMargin_pos_iff A c).mp h
  exact ⟨y, mem_sdpDualFeasible_iff.mpr hy.posSemidef⟩

end Dual

/-- Tang and Lim (2026), arXiv:2612.27844, equation (5). -/
private theorem margin_error {f estimate ε : ℝ} (h : |estimate - f| ≤ ε / 2) :
    (ε / 2 < estimate → 0 < f) ∧ (estimate < -(ε / 2) → f < 0) ∧
      (|estimate| ≤ ε / 2 → |f| ≤ ε) := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  refine ⟨fun _ => by linarith, fun _ => by linarith, fun hs => ?_⟩
  obtain ⟨h₁, h₂⟩ := abs_le.mp hs
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {A : SymmetricMatrix ι →L[ℝ] EuclideanSpace ℝ κ} {estimate ε : ℝ}

theorem sdpPrimalMargin_test [Nonempty κ] {b : E}
    (h : |estimate - sdpPrimalMargin A b| ≤ ε / 2) :
    (ε / 2 < estimate → conicFeasible K A b = ∅) ∧
    (estimate < -(ε / 2) → (conicFeasible K A b).Nonempty) ∧
    (|estimate| ≤ ε / 2 → |sdpPrimalMargin A b| ≤ ε) := by
  obtain ⟨hp, hn, hz⟩ := margin_error h
  exact ⟨fun hs => conicFeasible_eq_empty_of_sdpPrimalMargin_pos (hp hs),
    fun hs => conicFeasible_nonempty_of_sdpPrimalMargin_neg (hn hs), hz⟩

theorem sdpDualMargin_test {c : S} (h : |estimate - sdpDualMargin A c| ≤ ε / 2) :
    (ε / 2 < estimate → (conicDualFeasible K A c).Nonempty) ∧
    (estimate < -(ε / 2) → conicDualFeasible K A c = ∅) ∧
    (|estimate| ≤ ε / 2 → |sdpDualMargin A c| ≤ ε) := by
  obtain ⟨hp, hn, hz⟩ := margin_error h
  exact ⟨fun hs => conicDualFeasible_nonempty_of_sdpDualMargin_pos (hp hs),
    fun hs => conicDualFeasible_eq_empty_of_sdpDualMargin_neg (hn hs), hz⟩

end Optimlib
