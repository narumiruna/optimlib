/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Variational.NaturalResidual

/-!
# Projected steps for a strongly monotone Lipschitz field

The contraction acts on the constraint set, not on the ambient space. As a result,
both the geometric bound and the residual estimate require a feasible input.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {C : Set H} {F : H → H} {μ t : ℝ} {L : ℝ≥0}

noncomputable def viFactor (μ L t : ℝ) : ℝ := Real.sqrt (1 - 2 * t * μ + t ^ 2 * L ^ 2)

theorem viFactor_lt_one {L : ℝ} (hμ : 0 < μ) (hL : μ ≤ L)
    (ht : 0 < t) (hstep : t < 2 * μ / L ^ 2) : viFactor μ L t < 1 := by
  rw [viFactor, Real.sqrt_lt' one_pos]
  have := (lt_div_iff₀ (sq_pos_of_pos (hμ.trans_le hL))).mp hstep
  nlinarith only [mul_lt_mul_of_pos_left this ht]

theorem viFactor_sq {L : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) (t : ℝ) :
    viFactor μ L t ^ 2 = 1 - 2 * t * μ + t ^ 2 * L ^ 2 := by
  apply Real.sq_sqrt
  nlinarith only [sq_nonneg (1 - t * μ),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ.le hL 2) (sq_nonneg t)]

variable (hne : C.Nonempty) (hcl : IsClosed C) (hc : Convex ℝ C)

theorem viStep_sub_le (hm : IsStronglyMonotoneOn C F μ) (hl : LipschitzOnWith L F C)
    (hμ : 0 < μ) (hL : μ ≤ L) (ht : 0 < t) {x y : H} (hx : x ∈ C) (hy : y ∈ C) :
    ‖viStep hne hcl hc F t x - viStep hne hcl hc F t y‖ ≤ viFactor μ L t * ‖x - y‖ := by
  refine ((lipschitzWith_metricProjection hne hcl hc).norm_sub_le _ _).trans ?_
  rw [NNReal.coe_one, one_mul, sub_sub_sub_comm, ← smul_sub]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (show 0 ≤ viFactor μ L t from Real.sqrt_nonneg _)
    (norm_nonneg _))).mp
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_of_nonneg ht.le,
    mul_pow, mul_pow, viFactor_sq hμ hL]
  have hf := hl.dist_le_mul _ hx _ hy
  rw [dist_eq_norm, dist_eq_norm] at hf
  have h := pow_le_pow_left₀ (norm_nonneg _) hf 2
  rw [mul_pow] at h
  linarith only [mul_le_mul_of_nonneg_left (hm x hx y hy) ht.le,
    mul_le_mul_of_nonneg_left h (sq_nonneg t)]

/-- Existence and convergence, including the case of a zero contraction factor. -/
theorem exists_viStep_tendsto (hm : IsStronglyMonotoneOn C F μ) (hl : LipschitzOnWith L F C)
    (hμ : 0 < μ) (hL : μ ≤ L) (ht : 0 < t) (hstep : t < 2 * μ / (L : ℝ) ^ 2) :
    ∃ p, IsVISolution C F p ∧ (∀ y, IsVISolution C F y → y = p) ∧ ∀ x ∈ C,
      (∀ k : ℕ, ‖(viStep hne hcl hc F t)^[k] x - p‖ ≤ viFactor μ L t ^ k * ‖x - p‖) ∧
      Tendsto (fun k => (viStep hne hcl hc F t)^[k] x) atTop (𝓝 p) := by
  let T : C → C := fun x => ⟨viStep hne hcl hc F t x, metricProjection_mem hne hcl hc _⟩
  let r : ℝ≥0 := ⟨viFactor μ L t, Real.sqrt_nonneg _⟩
  have hT : ContractingWith r T := by
    refine ⟨viFactor_lt_one hμ hL ht hstep, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact viStep_sub_le hne hcl hc hm hl hμ hL ht x.property y.property
  let : Nonempty C := hne.to_subtype
  let : IsClosed C := hcl
  obtain ⟨p, hp, hu, hiter⟩ := exists_unique_fixedPoint_of_contracting hT
  have he (y : C) : IsVISolution C F y ↔ Function.IsFixedPt T y :=
    (isVISolution_iff_projection_eq hne hcl hc ht F y).trans
      (show (T y : H) = (y : H) ↔ T y = y from Subtype.ext_iff.symm)
  refine ⟨p, (he _).mpr hp, fun y hy => congrArg Subtype.val (hu ⟨y, hy.1⟩ ((he _).mp hy)), ?_⟩
  intro x hx
  let u : C := ⟨x, hx⟩
  have hi (k : ℕ) : (T^[k] u : H) = (viStep hne hcl hc F t)^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  obtain ⟨h, ht'⟩ := hiter u
  refine ⟨fun k => ?_, ?_⟩
  · rw [← hi, ← dist_eq_norm, ← dist_eq_norm]
    exact h k
  · simp_rw [← hi]
    exact (continuous_subtypeVal.tendsto p).comp ht'

include hne hcl hc in
/-- Enlarge a Lipschitz bound if necessary. In particular `C` may be a singleton. -/
theorem existsUnique_viSolution_of_stronglyMonotone (hm : IsStronglyMonotoneOn C F μ)
    (hl : LipschitzOnWith L F C) (hμ : 0 < μ) : ∃! p, IsVISolution C F p := by
  let M : ℝ≥0 := max L ⟨μ, hμ.le⟩
  have hM : μ ≤ M := le_max_right (L : ℝ) μ
  have h : 0 < 2 * μ / (M : ℝ) ^ 2 := div_pos (by positivity) (sq_pos_of_pos (hμ.trans_le hM))
  obtain ⟨t, ht, hstep⟩ := exists_between h
  obtain ⟨p, hp, hu, _⟩ := exists_viStep_tendsto hne hcl hc hm
    (hl.weaken (show L ≤ M from le_max_left _ _)) hμ hM ht hstep
  exact ⟨p, hp, hu⟩

theorem naturalResidual_bounds (hm : IsStronglyMonotoneOn C F μ) (hl : LipschitzOnWith L F C)
    (hμ : 0 < μ) (hL : μ ≤ L) (ht : 0 < t) {x p : H} (hx : x ∈ C) (hp : IsVISolution C F p) :
    (1 - viFactor μ L t) * ‖x - p‖ ≤ ‖naturalResidual hne hcl hc F t x‖ ∧
      ‖naturalResidual hne hcl hc F t x‖ ≤ (1 + viFactor μ L t) * ‖x - p‖ := by
  have ht' : viStep hne hcl hc F t p = p := (isVISolution_iff_projection_eq hne hcl hc ht F p).mp hp
  have hk := viStep_sub_le hne hcl hc hm hl hμ hL ht hx hp.1
  rw [ht'] at hk
  let y := viStep hne hcl hc F t x
  have h₁ := dist_triangle x y p
  have h₂ := dist_triangle x p y
  rw [dist_comm p y] at h₂
  simp only [dist_eq_norm] at h₁ h₂
  change (1 - viFactor μ L t) * ‖x - p‖ ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ (1 + viFactor μ L t) * ‖x - p‖
  constructor <;> linarith only [hk, h₁, h₂]

end Optimlib
