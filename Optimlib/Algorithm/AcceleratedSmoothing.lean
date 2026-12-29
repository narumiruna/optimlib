module

public import Optimlib.Algorithm.AcceleratedGradient
public import Optimlib.Convex.NesterovSmoothing

@[expose] public section

set_option autoImplicit false

open Set

namespace Optimlib

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {ψ : K → EReal} {d : K → ℝ} {σ B τ R ε : ℝ} {p : H} {x : ℕ → H} {N : ℕ}

theorem conjugateObjective_zero_map_gap (hψ : IsProperFunction ψ)
    (h₀ : 0 ∈ effectiveDomain (fenchelConjugate ψ)) (x : H) :
    fenchelConjugate ψ ((0 : H →L[ℝ] K) x) -
      optimalValue (conjugateObjective ψ (0 : H →L[ℝ] K)) univ = 0 := by
  have hm : x ∈ minimizers (conjugateObjective ψ (0 : H →L[ℝ] K)) univ :=
    ⟨mem_univ _, fun _ _ => le_rfl⟩
  rw [(mem_minimizers_iff_optimalValue.mp hm).2, conjugateObjective,
    show (0 : H →L[ℝ] K) x = 0 from rfl, EReal.coe_toReal h₀ (hψ.fenchelConjugate_ne_bot _),
    EReal.sub_self h₀ (hψ.fenchelConjugate_ne_bot _)]

namespace IsSmoothingData

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]

theorem acceleratedSmoothing_gap_le (h : IsSmoothingData ψ d σ B) (A : H →L[ℝ] K)
    (hτ : 0 < τ) (hL : 0 < ‖A‖ ^ 2 / (τ * σ))
    (hp : p ∈ minimizers (conjugateObjective (regularizedPenalty ψ d τ) A) univ)
    (hR : ‖x 0 - p‖ ≤ R)
    (hstep : ∀ i, let y := acceleratedExtrapolate x i
      x (i + 1) = y - (1 / (‖A‖ ^ 2 / (τ * σ))) •
        gradient (conjugateObjective (regularizedPenalty ψ d τ) A) y)
    (hN : 0 < N) :
    (conjugateObjective ψ A (x N) : EReal) - optimalValue (conjugateObjective ψ A) univ ≤
      ↑(2 * (‖A‖ ^ 2 / (τ * σ)) * R ^ 2 / ((N : ℝ) + 1) ^ 2 + τ * B : ℝ) := by
  let F := conjugateObjective (regularizedPenalty ψ d τ) A
  let L := ‖A‖ ^ 2 / (τ * σ)
  have hmin : (F p : EReal) ≤ optimalValue (conjugateObjective ψ A) univ :=
    le_optimalValue_iff.mpr fun y hy => EReal.coe_le_coe ((hp.2 hy).trans (h.sandwich A hτ y).1)
  have hs := h.isStronglyConvex_regularizedPenalty hτ
  have hpr := h.proper_regularizedPenalty τ
  have hl := h.lowerSemicontinuous_regularizedPenalty τ
  have hμ := mul_pos hτ h.pos
  have hc := convexOn_conjugateObjective hpr (h.domain_regularizedConjugate hτ) A
  have hd : Differentiable ℝ F := fun y =>
    (hs.hasGradientAt_conjugateObjective hpr hl hμ A y).differentiableAt
  have hlip := hs.lipschitzWith_gradient_conjugateObjective hpr hl hμ A
  have hLt : (L.toNNReal : ℝ) * (1 / L) ≤ 1 := by
    rw [Real.coe_toNNReal _ hL.le, one_div, mul_inv_cancel₀ hL.ne']
  have hgap := acceleratedGradient_gap_le hc hd hlip (one_div_pos.mpr hL) hLt hp hstep hN
  refine (EReal.sub_le_sub (EReal.coe_le_coe (h.sandwich A hτ (x N)).2) hmin).trans ?_
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff, add_sub_right_comm]
  apply add_le_add_left
  refine hgap.trans ?_
  calc
    _ = 2 * L * ‖x 0 - p‖ ^ 2 / ((N : ℝ) + 1) ^ 2 := by
      change 2 * ‖x 0 - p‖ ^ 2 / (1 / L * _) = _
      rw [one_div, inv_mul_eq_div, div_div_eq_mul_div]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR 2)
        (mul_nonneg (by norm_num) hL.le)) (sq_nonneg _)

theorem acceleratedSmoothing_gap_le_epsilon (h : IsSmoothingData ψ d σ B) (A : H →L[ℝ] K)
    (hB : 0 < B) (hε : 0 < ε) :
    let τ := ε / (2 * B)
    let L := ‖A‖ ^ 2 / (τ * σ)
    0 < L → p ∈ minimizers (conjugateObjective (regularizedPenalty ψ d τ) A) univ →
    ‖x 0 - p‖ ≤ R →
    (∀ i, let y := acceleratedExtrapolate x i
      x (i + 1) = y - (1 / L) • gradient (conjugateObjective (regularizedPenalty ψ d τ) A) y) →
    0 < N → √(4 * L * R ^ 2 / ε) ≤ (N : ℝ) + 1 →
    (conjugateObjective ψ A (x N) : EReal) - optimalValue (conjugateObjective ψ A) univ ≤ ↑ε := by
  intro τ L hL hp hR hstep hN hcount
  have hτ : 0 < τ := by unfold τ; positivity
  refine (h.acceleratedSmoothing_gap_le A hτ hL hp hR hstep hN).trans (EReal.coe_le_coe ?_)
  have hb : τ * B = ε / 2 := by unfold τ; field_simp
  rw [hb, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  linarith only [(div_le_iff₀ hε).mp (Real.sqrt_le_iff.mp hcount).2]

theorem acceleratedSmoothing_gap_le_epsilon_of_zero_bound (h : IsSmoothingData ψ d σ 0)
    (A : H →L[ℝ] K) (hτ : 0 < τ) (hL : 0 < ‖A‖ ^ 2 / (τ * σ))
    (hp : p ∈ minimizers (conjugateObjective (regularizedPenalty ψ d τ) A) univ)
    (hR : ‖x 0 - p‖ ≤ R)
    (hstep : ∀ i, let y := acceleratedExtrapolate x i
      x (i + 1) = y - (1 / (‖A‖ ^ 2 / (τ * σ))) •
        gradient (conjugateObjective (regularizedPenalty ψ d τ) A) y)
    (hN : 0 < N) (hε : 0 < ε)
    (hcount : √(2 * (‖A‖ ^ 2 / (τ * σ)) * R ^ 2 / ε) ≤ (N : ℝ) + 1) :
    (conjugateObjective ψ A (x N) : EReal) - optimalValue (conjugateObjective ψ A) univ ≤ ↑ε := by
  refine (h.acceleratedSmoothing_gap_le A hτ hL hp hR hstep hN).trans (EReal.coe_le_coe ?_)
  rw [mul_zero, add_zero, div_le_iff₀ (by positivity), mul_comm ε]
  exact (div_le_iff₀ hε).mp (Real.sqrt_le_iff.mp hcount).2

theorem acceleratedSmoothing_uniform_rate (h : IsSmoothingData ψ d σ B) (A : H →L[ℝ] K)
    (hA : A ≠ 0) (hB : 0 < B) (x₀ : H)
    (hR : ∀ τ : ℝ, 0 < τ → ∃ p ∈ minimizers (conjugateObjective (regularizedPenalty ψ d τ) A)
      univ, ‖x₀ - p‖ ≤ R) (hε : 0 < ε) :
    let τ := ε / (2 * B)
    let L := ‖A‖ ^ 2 / (τ * σ)
    let N := ⌈√(8 * ‖A‖ ^ 2 * B * R ^ 2 / σ) / ε⌉₊ + 1
    let x := acceleratedProximalGradient (conjugateObjective (regularizedPenalty ψ d τ) A)
      (fun _ => 0) (1 / L) x₀
    (conjugateObjective ψ A (x N) : EReal) - optimalValue (conjugateObjective ψ A) univ ≤ ↑ε := by
  intro τ L N x
  have hτ : 0 < τ := by unfold τ; positivity
  have hσ := h.pos
  have hL : 0 < L := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hA)) (mul_pos hτ hσ)
  obtain ⟨p, hp, hdist⟩ := hR τ hτ
  refine h.acceleratedSmoothing_gap_le_epsilon (x := x) A hB hε hL hp hdist
    (acceleratedProximalGradient_succ_of_zero _ (one_div_pos.mpr hL) _) (Nat.succ_pos _) ?_
  have he : 4 * L * R ^ 2 / ε = (8 * ‖A‖ ^ 2 * B * R ^ 2 / σ) / ε ^ 2 := by
    unfold L τ
    field_simp
    ring
  change √(4 * L * R ^ 2 / ε) ≤ (N : ℝ) + 1
  rw [he, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hε.le]
  refine (Nat.le_ceil _).trans ?_
  unfold N
  rw [Nat.cast_add, Nat.cast_one]
  linarith

end IsSmoothingData

end Optimlib
