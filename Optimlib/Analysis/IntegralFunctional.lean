module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

@[expose] public section

set_option autoImplicit false

namespace Optimlib

open Module
open scoped RealInnerProductSpace

open MeasureTheory in
private theorem exists_short_zspan {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (e : OrthonormalBasis (Fin d) ℝ V) (b : Basis (Fin d) ℝ V)
    (hd : 0 < d) {r : ℝ} (hr : 0 < r) (hdet : |e.toBasis.det b| < r ^ d) :
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ < Real.sqrt d * r := by
  let f := e.toBasis.equivFun
  have hdet' : (Matrix.of (b.map f)).det = e.toBasis.det b := by
    rw [← Matrix.det_transpose, Basis.det_apply]
    rfl
  have hvol : volume (ZSpan.fundamentalDomain (b.map f)) * 2 ^ finrank ℝ (Fin d → ℝ) <
      volume (Metric.ball (0 : Fin d → ℝ) r) := by
    rw [ZSpan.volume_fundamentalDomain, hdet', Real.volume_pi_ball _ hr,
      finrank_fintype_fun_eq_card, Fintype.card_fin, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_lt_ofReal_iff (by positivity), mul_comm 2 r, mul_pow]
    exact mul_lt_mul_of_pos_right hdet (by positivity)
  have : Countable (Submodule.span ℤ (Set.range (b.map f))).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range (b.map f))))
  obtain ⟨z, hz, hball⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' (b.map f) volume)
    (fun z hz => by simpa only [mem_ball_zero_iff, norm_neg] using hz) (convex_ball 0 r) hvol
  obtain ⟨x, hx, hfx⟩ := (ZSpan.map b f).symm.le z.property
  change f x = z at hfx
  refine ⟨x, hx, ?_, ?_⟩
  · rintro rfl
    exact hz (Subtype.ext (hfx.symm.trans (map_zero _)))
  have := Fin.pos_iff_nonempty.mp hd
  have hx' := e.norm_le_card_mul_iSup_norm_inner x
  rw [Fintype.card_fin] at hx'
  refine hx'.trans_lt (mul_lt_mul_of_pos_left ?_ (Real.sqrt_pos_of_pos (by exact_mod_cast hd)))
  refine lt_of_le_of_lt (ciSup_le fun i => ?_) (mem_ball_zero_iff.mp hball)
  rw [← hfx, ← e.repr_apply_apply, ← e.coe_toBasis_repr_apply]
  exact norm_le_pi_norm (f x) i

open scoped Matrix in
private theorem exists_short_integral_span {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (e : OrthonormalBasis (Fin d) ℝ V) (b : Basis (Fin d) ℝ V)
    (hd : 0 < d) (hmin : ∀ v ∈ Submodule.span ℤ (Set.range b), v ≠ 0 → 1 ≤ ‖v‖) :
    ∃ y : V, y ≠ 0 ∧ ‖y‖ ≤ 2 * (d : ℝ) ∧
      ∀ v ∈ Submodule.span ℤ (Set.range b), ∃ i : ℤ, ⟪y, v⟫ = i := by
  let s := Real.sqrt d
  have hs : 0 < s := Real.sqrt_pos_of_pos (by exact_mod_cast hd)
  have hdet : (s ^ d)⁻¹ ≤ |e.toBasis.det b| := by
    rw [← inv_pow]
    by_contra! h
    obtain ⟨x, hx, hx₀, hxs⟩ := exists_short_zspan e b hd (inv_pos.mpr hs) h
    exact (hmin x hx hx₀).not_gt (hxs.trans_eq (mul_inv_cancel₀ hs.ne'))
  let B : LinearMap.BilinForm ℝ V := innerₗ V
  have hB : B.Nondegenerate := by
    constructor <;> intro x hx <;> exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hx x)
  let c := B.dualBasis hB b
  have hc : c.toMatrix e.toBasis = (e.toBasis.toMatrix b)ᵀ := by
    ext i j
    rw [Matrix.transpose_apply, Basis.toMatrix_apply, Basis.toMatrix_apply,
      e.coe_toBasis_repr_apply, e.repr_apply_apply]
    exact LinearMap.BilinForm.dualBasis_repr_apply hB b _ _
  have hprod : |e.toBasis.det b| * |e.toBasis.det c| = 1 := by
    have heq : c.det e.toBasis = e.toBasis.det b := by
      rw [Basis.det_apply, hc, Matrix.det_transpose, Basis.det_apply]
    rw [← heq, ← abs_mul, Basis.det_mul_det, Basis.det_self, abs_one]
  have hc' := inv_anti₀ (inv_pos.mpr (pow_pos hs _)) hdet
  rw [inv_eq_of_mul_eq_one_right hprod, inv_inv] at hc'
  obtain ⟨y, hy, hy₀, hys⟩ := exists_short_zspan e c hd (mul_pos zero_lt_two hs)
    (hc'.trans_lt (pow_lt_pow_left₀ (lt_two_mul_self hs) hs.le hd.ne'))
  refine ⟨y, hy₀, hys.le.trans_eq ?_, fun v hv => ?_⟩
  · rw [mul_left_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  · have hdual : y ∈ B.dualSubmodule (Submodule.span ℤ (Set.range b)) := by
      rw [B.dualSubmodule_span_of_basis hB b]
      exact hy
    obtain ⟨i, hi⟩ := Submodule.mem_one.mp (hdual v hv)
    exact ⟨i, hi.symm⟩

/-- Dadush, Lattices, Lecture 6, Proposition 6. -/
theorem exists_short_integral {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (L : Submodule ℤ V) (hd : 0 < finrank ℝ V)
    (hmin : ∀ v ∈ L, v ≠ 0 → 1 ≤ ‖v‖) :
    ∃ y : V, y ≠ 0 ∧ ‖y‖ ≤ 2 * (finrank ℝ V : ℝ) ∧ ∀ v ∈ L, ∃ i : ℤ, ⟪y, v⟫ = i := by
  by_cases hspan : Submodule.span ℝ (L : Set V) = ⊤
  · have : DiscreteTopology L := by
      rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
      refine ⟨1, zero_lt_one, fun v hv => ?_⟩
      rw [dist_zero_right] at hv
      by_contra hv'
      exact (hmin v v.property (Submodule.coe_eq_zero.not.mpr hv')).not_gt hv
    have : IsZLattice ℝ L := ⟨hspan⟩
    let a := finBasisOfFinrankEq ℤ L (ZLattice.rank ℝ L)
    rw [← a.ofZLatticeBasis_span ℝ] at hmin ⊢
    exact exists_short_integral_span (stdOrthonormalBasis ℝ V) _ hd hmin
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.orthogonal_eq_bot_iff.not.mpr hspan)
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx₀
  refine ⟨_, norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero), hu.le.trans ?_, fun v hv => ⟨0, ?_⟩⟩
  · exact (show (1 : ℝ) ≤ finrank ℝ V by exact_mod_cast hd).trans
      (lt_two_mul_self (Nat.cast_pos.mpr hd)).le
  · rw [real_inner_smul_left, (Submodule.mem_orthogonal' _ _).mp hx v (Submodule.subset_span hv),
      mul_zero, Int.cast_zero]

end Optimlib
