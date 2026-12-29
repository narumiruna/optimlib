module

public import Optimlib.Algorithm.ADMM

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib.ADMMProblem

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem pair_bound {ρ : ℝ} (hρ : 0 < ρ) (v r z w : Y)
    (hx : ⟪v - ρ • (z - w), r - z⟫ ≤ 0) (hz : ⟪v, z⟫ ≤ 0) :
    ‖v‖ ^ 2 + ρ ^ 2 * ‖z‖ ^ 2 ≤ ‖v - ρ • r‖ ^ 2 + ρ ^ 2 * ‖w‖ ^ 2 := by
  let d := z - w
  change ⟪v - ρ • d, r - z⟫ ≤ 0 at hx
  rw [inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
    real_inner_comm z d, real_inner_comm r d] at hx
  have h := sq_nonneg ‖r - d‖
  rw [norm_sub_sq_real] at h
  rw [show w = z - d by unfold d; abel, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hρ.le (add_nonpos hx hz),
    mul_nonneg (sq_nonneg ρ) h]

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Y]
  {P : ADMMProblem X Z Y} {a b c d p : ADMMState X Z Y} {u : ℕ → ADMMState X Z Y}

theorem Step.potential_le_of_step (hab : P.Step a b) (hcd : P.Step c d) :
    P.potential b d ≤ P.potential a c := by
  have hy : c.y - a.y = d.y - b.y - P.ρ • (P.residual d - P.residual b) := by
    rw [hcd.update, hab.update, smul_sub]; abel
  rw [potential, potential, hy]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply pair_bound P.ρ_pos
  · have h₁ := hab.x_optimality.2 d.x hcd.x_optimality.1
    have h₂ := hcd.x_optimality.2 b.x hab.x_optimality.1
    rw [← neg_sub (P.A d.x), inner_neg_right] at h₂
    rw [show P.residual d - P.residual b - (P.B d.z - P.B b.z) = P.A d.x - P.A b.x by
          unfold residual; abel,
        show P.B d.z - P.B b.z - (P.B c.z - P.B a.z) =
          P.B d.z - P.B c.z - (P.B b.z - P.B a.z) by abel,
        smul_sub, sub_sub_sub_comm, inner_sub_left]
    linarith only [h₁, h₂]
  · have h₁ := hab.z_optimality.2 d.z hcd.z_optimality.1
    have h₂ := hcd.z_optimality.2 b.z hab.z_optimality.1
    rw [← neg_sub (P.B d.z), inner_neg_right] at h₂
    rw [inner_sub_left]
    linarith only [h₁, h₂]

noncomputable def jointResidualSq (P : ADMMProblem X Z Y) (a b : ADMMState X Z Y) : ℝ :=
  ‖P.residual b‖ ^ 2 + ‖P.B b.z - P.B a.z‖ ^ 2

theorem Step.potential_eq_jointResidualSq (h : P.Step a b) :
    P.potential a b = P.jointResidualSq a b := by
  rw [potential, jointResidualSq, h.update, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg P.ρ_pos.le, mul_pow, ← mul_add, mul_div_cancel_left₀ _
      (pow_ne_zero 2 P.ρ_pos.ne')]

theorem IsOrbit.antitone_jointResidualSq (hu : P.IsOrbit u) :
    Antitone fun n => P.jointResidualSq (u n) (u (n + 1)) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [← (hu (n + 1)).potential_eq_jointResidualSq, ← (hu n).potential_eq_jointResidualSq]
  exact (hu n).potential_le_of_step (hu (n + 1))

private theorem IsOrbit.jointResidualSq_decrease (hu : P.IsOrbit u) (hp : P.IsSaddle p) (i : ℕ) :
    P.jointResidualSq (u (i + 1)) (u (i + 2)) ≤
      P.potential p (u (i + 1)) - P.potential p (u (i + 2)) := by
  have hg := (hu (i + 1)).gap_nonneg hp
  have hρ := P.ρ_pos
  exact le_trans (le_add_of_nonneg_right (by positivity)) ((hu (i + 1)).decrease (hu i) hp)

theorem IsOrbit.jointResidualSq_le (hu : P.IsOrbit u) (hp : P.IsSaddle p) {k : ℕ} (hk : 0 < k) :
    P.jointResidualSq (u k) (u (k + 1)) ≤ P.potential p (u 1) / k ∧
    P.potential p (u 1) / k ≤ P.potential p (u 0) / k := by
  refine ⟨?_, div_le_div_of_nonneg_right ((hu 0).potential_le hp) (by positivity)⟩
  simpa only [sub_zero] using le_div_of_telescope_of_antitone
    (v := fun i => P.potential p (u (i + 1))) hk (P.potential_nonneg p _)
    hu.antitone_jointResidualSq (fun i _ => hu.jointResidualSq_decrease hp i)

theorem IsOrbit.summable_jointResidualSq (hu : P.IsOrbit u) (hp : P.IsSaddle p) :
    Summable fun n => P.jointResidualSq (u n) (u (n + 1)) := by
  rw [← summable_nat_add_iff 1]
  refine summable_of_sum_range_le (fun _ => by unfold jointResidualSq; positivity)
    (c := P.potential p (u 1)) fun k => ?_
  exact (sum_range_le_of_telescope (v := fun i => P.potential p (u (i + 1)))
    fun i _ => hu.jointResidualSq_decrease hp i).trans (sub_le_self _ (P.potential_nonneg p _))

private theorem tendsto_mul_of_antitone_summable {e : ℕ → ℝ} (he : ∀ i, 0 ≤ e i)
    (ha : Antitone e) (hs : Summable e) : Tendsto (fun k => k * e k) atTop (𝓝 0) := by
  have ht := hs.tendsto_sum_tsum_nat
  have hlim := (ht.sub (ht.comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0)))).const_mul 2
  rw [sub_self, mul_zero] at hlim
  refine squeeze_zero (fun k => mul_nonneg (Nat.cast_nonneg _) (he k)) (fun k => ?_) hlim
  simp only [Function.comp_apply, ← Finset.sum_Ico_eq_sub _ (Nat.div_le_self k 2)]
  have h : (k : ℝ) ≤ 2 * ↑(k - k / 2) := by exact_mod_cast (show k ≤ 2 * (k - k / 2) by omega)
  apply (mul_le_mul_of_nonneg_right h (he k)).trans
  rw [mul_assoc, ← Nat.card_Ico, ← nsmul_eq_mul, ← Finset.sum_const]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
    ha (Finset.mem_Ico.mp hi).2.le) (by norm_num)

theorem IsOrbit.tendsto_mul_jointResidualSq (hu : P.IsOrbit u) (hp : P.IsSaddle p) :
    Tendsto (fun k => k * P.jointResidualSq (u k) (u (k + 1))) atTop (𝓝 0) :=
  tendsto_mul_of_antitone_summable (fun _ => by unfold jointResidualSq; positivity)
    hu.antitone_jointResidualSq (hu.summable_jointResidualSq hp)

end Optimlib.ADMMProblem
