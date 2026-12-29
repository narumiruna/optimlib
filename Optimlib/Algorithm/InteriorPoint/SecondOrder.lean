/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Optimlib.Cone.SecondOrder.ConicProgram
public import Optimlib.Cone.SecondOrder.Tangent

/-!
# Logarithmic barriers for second-order cone programs

On the positive sheet of the Lorentz determinant the barrier is `-log (t² - ‖u‖²)`.
At a strictly feasible point the centrality equation sets the dual slack to
`-μ` times the barrier gradient. Each block then contributes `2μ` to the duality gap.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

noncomputable section

variable {μ : ℝ}
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {b y : Y}

section Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => WithLp 2 (ℝ × E)
local notation "K" => (secondOrderCone E : Set V)
variable {x : WithLp 2 (ℝ × E)}

/-- The Lorentz determinant in scalar-first coordinates. -/
def socDet (x : V) : ℝ := x.fst ^ 2 - ‖x.snd‖ ^ 2

/-- The positive sheet. A positive determinant alone also admits the opposite cone. -/
def socLogBarrierDomain (E : Type*) [NormedAddCommGroup E] : Set (WithLp 2 (ℝ × E)) :=
  {x | 0 < x.fst ∧ 0 < socDet x}

theorem socLogBarrierDomain_eq_interior : socLogBarrierDomain E = interior K := by
  ext x
  rw [mem_interior_secondOrderCone]
  change 0 < x.fst ∧ 0 < x.fst ^ 2 - ‖x.snd‖ ^ 2 ↔ _
  rw [sub_pos]
  constructor
  · rintro ⟨ht, hd⟩
    exact (sq_lt_sq₀ (norm_nonneg _) ht.le).mp hd
  · intro hx
    have ht := (norm_nonneg _).trans_lt hx
    exact ⟨ht, (sq_lt_sq₀ (norm_nonneg _) ht.le).mpr hx⟩

theorem socDet_pos (hx : x ∈ interior K) : 0 < socDet x := by
  rw [← socLogBarrierDomain_eq_interior] at hx
  exact hx.2

/-- The real-valued formula for the log barrier, used on `socLogBarrierDomain E`. -/
def socLogBarrier (x : V) : ℝ := -Real.log (socDet x)

/-- The vector representing the directional derivative on the open cone. -/
def socLogBarrierGradient (x : V) : V := (-(2 / socDet x)) • socReflect x

theorem hasDerivAt_socDet (x d : V) :
    HasDerivAt (fun t : ℝ => socDet (x + t • d)) (2 * ⟪socReflect x, d⟫) 0 := by
  have ht := (((hasDerivAt_id' (0 : ℝ)).smul_const d.fst).const_add x.fst).fun_pow 2
  have hu := (((hasDerivAt_id' (0 : ℝ)).smul_const d.snd).const_add x.snd).norm_sq
  rw [socReflect_inner, mul_sub, ← mul_assoc]
  simpa [socDet] using ht.fun_sub hu

/-- Differentiate along any direction, including at points on the scalar axis. -/
theorem hasDerivAt_socLogBarrier (hx : x ∈ interior K) (d : V) :
    HasDerivAt (fun t : ℝ => socLogBarrier (x + t • d)) ⟪socLogBarrierGradient x, d⟫ 0 := by
  have h := (hasDerivAt_socDet x d).log (by simpa using (socDet_pos hx).ne')
  apply h.neg.congr_deriv
  simp only [zero_smul, add_zero, socLogBarrierGradient, real_inner_smul_left]
  ring

/-- The central slack lies strictly inside the dual cone. -/
theorem neg_smul_socLogBarrierGradient_mem_interior (hx : x ∈ interior K) (hμ : 0 < μ) :
    (-μ) • socLogBarrierGradient x ∈ interior K := by
  have hr := mul_pos hμ (div_pos zero_lt_two (socDet_pos hx))
  rw [socLogBarrierGradient, smul_smul, neg_mul_neg, mem_interior_secondOrderCone,
    WithLp.smul_snd, WithLp.smul_fst, norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_eq_mul]
  apply mul_lt_mul_of_pos_left _ hr
  simpa [socReflect] using (mem_interior_secondOrderCone _).mp hx

theorem inner_socLogBarrierGradient_self (hx : x ∈ interior K) :
    ⟪socLogBarrierGradient x, x⟫ = -2 := by
  rw [socLogBarrierGradient, real_inner_smul_left, socReflect_inner, real_inner_self_eq_norm_sq,
    ← sq, neg_mul]
  exact congrArg Neg.neg (div_mul_cancel₀ 2 (socDet_pos hx).ne')

variable [CompleteSpace E] {A : WithLp 2 (ℝ × E) →L[ℝ] Y} {c : WithLp 2 (ℝ × E)}

/-- A strictly feasible central point gives a dual feasible multiplier and gap `2μ`. -/
theorem socp_dualFeasible_gap_of_central (hμ : 0 < μ) (hAx : A x = b) (hx : x ∈ interior K)
    (hc : c - A.adjoint y = (-μ) • socLogBarrierGradient x) :
    y ∈ conicDualFeasible (secondOrderCone E) A c ∧ ⟪c, x⟫ - ⟪b, y⟫ = 2 * μ := by
  have hfeas : x ∈ conicFeasible (secondOrderCone E) A b := ⟨hAx, interior_subset hx⟩
  rw [mem_conicDualFeasible_soc, conic_gap_eq hfeas, hc, real_inner_smul_left,
    inner_socLogBarrierGradient_self hx, neg_mul_neg, mul_comm μ]
  exact ⟨interior_subset (neg_smul_socLogBarrierGradient_mem_interior hx hμ), rfl⟩

end Single

section Blocks

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
local notation "V" => PiLp 2 (fun i => WithLp 2 (ℝ × E i))
local notation "K" => productCone (fun i => secondOrderCone (E i))
variable {x : PiLp 2 (fun i => WithLp 2 (ℝ × E i))}

/-- Strict feasibility in a finite product is strict feasibility in each block. -/
theorem mem_interior_socBlocks :
    x ∈ interior (K : Set V) ↔ ∀ i, x i ∈ interior (secondOrderCone (E i) : Set _) := by
  let e := PiLp.homeomorph 2 (fun i => WithLp 2 (ℝ × E i))
  have h : (K : Set V) =
      e ⁻¹' Set.univ.pi (fun i => (secondOrderCone (E i) : Set _)) := by
    ext z
    rw [SetLike.mem_coe, mem_productCone, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [h, ← e.preimage_interior, interior_pi_set Set.finite_univ, Set.mem_preimage,
    Set.mem_univ_pi]
  rfl

/-- The directional derivative of the sum of the block barriers. -/
theorem hasDerivAt_socBlocksLogBarrier (hx : x ∈ interior (K : Set V)) (d : V) :
    HasDerivAt (fun t : ℝ => ∑ i, socLogBarrier ((x + t • d) i))
      (∑ i, ⟪socLogBarrierGradient (x i), d i⟫) 0 := by
  apply HasDerivAt.fun_sum
  exact fun i _ => hasDerivAt_socLogBarrier (mem_interior_socBlocks.mp hx i) (d i)

variable [∀ i, CompleteSpace (E i)] {A : PiLp 2 (fun i => WithLp 2 (ℝ × E i)) →L[ℝ] Y}
  {c : PiLp 2 (fun i => WithLp 2 (ℝ × E i))}

/-- The equality map may couple the blocks. A common positive parameter gives
a gap of `2μ` per block, independently of the vector dimensions. -/
theorem socpBlocks_dualFeasible_gap_of_central (hμ : 0 < μ) (hAx : A x = b)
    (hx : x ∈ interior (K : Set V))
    (hc : ∀ i, (c - A.adjoint y) i = (-μ) • socLogBarrierGradient (x i)) :
    y ∈ conicDualFeasible K A c ∧ ⟪c, x⟫ - ⟪b, y⟫ = Fintype.card ι * (2 * μ) := by
  have hfeas : x ∈ conicFeasible K A b := ⟨hAx, interior_subset hx⟩
  have h := mem_interior_socBlocks.mp hx
  constructor
  · apply mem_conicDualFeasible_socBlocks.mpr
    intro i
    rw [hc]
    exact interior_subset (neg_smul_socLogBarrierGradient_mem_interior (h i) hμ)
  · rw [conic_gap_eq hfeas, PiLp.inner_apply]
    simp_rw [hc, real_inner_smul_left, fun i => inner_socLogBarrierGradient_self (h i),
      neg_mul_neg, mul_comm μ]
    simp

end Blocks

end

end Optimlib
