module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Optimlib.Analysis.IntegralFunctional
import Optimlib.Analysis.IntegralShift
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib

open Module
open scoped RealInnerProductSpace

/-- R. Kannan, Algorithmic Geometry of Numbers, transference bound (*). -/
theorem exists_integral_approximation {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (L : Submodule ℤ V) (hmin : ∀ v ∈ L, v ≠ 0 → 1 ≤ ‖v‖)
    (x : V) : ∃ z : V, ‖x - z‖ ≤ (finrank ℝ V : ℝ) ^ 2 ∧
      ∀ v ∈ L, ∃ i : ℤ, ⟪z, v⟫ = i := by
  induction hd : finrank ℝ V generalizing V with
  | zero =>
    have := finrank_zero_iff.mp hd
    exact ⟨x, by simp, fun v _ => ⟨0, by rw [Subsingleton.elim v 0, inner_zero_right, Int.cast_zero]⟩⟩
  | succ d ih =>
    obtain ⟨y, hy, hy', hpair⟩ := exists_short_integral L (by omega) hmin
    let K := (Submodule.span ℝ {y})ᗮ
    have hK : finrank ℝ K = d := by
      have hh := (Submodule.span ℝ {y}).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton hy, hd, add_comm] at hh
      exact Nat.succ.inj hh
    let L' := L.comap (K.subtype.restrictScalars ℤ)
    have hm (v : K) (hv : v ∈ L') (hne : v ≠ 0) : 1 ≤ ‖v‖ :=
      hmin v hv (fun he => hne (Subtype.ext he))
    obtain ⟨z, hz, hz'⟩ := ih L' hm (K.orthogonalProjectionOnto x) hK
    let e := z - K.orthogonalProjectionOnto x
    have he : ‖(e : V)‖ ≤ (d : ℝ) ^ 2 := by
      rw [Submodule.norm_coe, show e = z - _ from rfl, norm_sub_rev]
      exact hz
    have hh (v : V) (hv : v ∈ L) (h : ⟪y, v⟫ = 0) : ∃ i : ℤ, ⟪x + (e : V), v⟫ = i := by
      let w : K := ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h⟩
      obtain ⟨i, hi⟩ := hz' w hv
      refine ⟨i, ?_⟩
      change ⟪x + (e : V), w.val⟫ = _
      rw [inner_add_left, ← Submodule.coe_inner, show e = z - _ from rfl, inner_sub_left, hi,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, add_sub_cancel]
    obtain ⟨t, ht, h⟩ := exists_integral_shift L y (x + (e : V)) hpair hh
    refine ⟨_, ?_, h⟩
    rw [add_assoc, ← sub_sub, sub_self, zero_sub, norm_neg]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs]
    rw [hd, Nat.cast_add_one] at hy'
    rw [Nat.cast_add_one]
    linarith only [he, mul_le_mul ht hy' (norm_nonneg _) (by norm_num), Nat.cast_nonneg (α := ℝ) d]

end Optimlib
