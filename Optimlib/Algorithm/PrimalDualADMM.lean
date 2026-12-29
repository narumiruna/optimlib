module

public import Optimlib.Algorithm.PrimalDualSplitting
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

structure LinearizedADMM (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  f : H → EReal
  g : K → EReal
  A : H →L[ℝ] K
  τ : ℝ
  σ : ℝ
  τ_pos : 0 < τ
  σ_pos : 0 < σ
  bound : τ * σ * ‖A‖ ^ 2 ≤ 1
  proper_f : IsProperFunction f
  proper_g : IsProperFunction g
  closed_f : LowerSemicontinuous f
  closed_g : LowerSemicontinuous g
  convex_f : Convex ℝ (realEpigraph f)
  convex_g : Convex ℝ (realEpigraph g)

namespace LinearizedADMM

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [FiniteDimensional ℝ H] [FiniteDimensional ℝ K] (P : LinearizedADMM H K)

noncomputable def proxMetric : H →L[ℝ] H :=
  P.τ⁻¹ • ContinuousLinearMap.id ℝ H - P.σ • P.A.adjoint.comp P.A

theorem proxMetric_inner (d : H) :
    ⟪P.proxMetric d, d⟫ = P.τ⁻¹ * ‖d‖ ^ 2 - P.σ * ‖P.A d‖ ^ 2 := by
  change ⟪P.τ⁻¹ • d - P.σ • P.A.adjoint (P.A d), d⟫ = _
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    P.A.adjoint_inner_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem proxMetric_isPositive : P.proxMetric.IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · intro x y
    change ⟪P.τ⁻¹ • x - P.σ • P.A.adjoint (P.A x), y⟫ =
      ⟪x, P.τ⁻¹ • y - P.σ • P.A.adjoint (P.A y)⟫
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, P.A.adjoint_inner_left, P.A.adjoint_inner_right]
  intro d
  rw [P.proxMetric_inner, sub_nonneg, le_inv_mul_iff₀ P.τ_pos, ← mul_assoc]
  calc
    _ ≤ P.τ * P.σ * (‖P.A‖ * ‖d‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (P.A.le_opNorm d) _)
        (mul_pos P.τ_pos P.σ_pos).le
    _ ≤ ‖d‖ ^ 2 := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_of_le_one_left (sq_nonneg _) P.bound

noncomputable def zObjective (x : H) (u z : K) : EReal :=
  P.g z + ↑(⟪u, P.A x - z⟫ + P.σ / 2 * ‖P.A x - z‖ ^ 2 : ℝ)

noncomputable def xObjective (x : H) (u z : K) (p : H) : EReal :=
  P.f p + ↑(⟪u, P.A p - z⟫ + P.σ / 2 * ‖P.A p - z‖ ^ 2 +
    ⟪P.proxMetric (p - x), p - x⟫ / 2 : ℝ)

structure Step (x : H) (u z : K) (p : H) (v : K) : Prop where
  z_min : IsMinOn (P.zObjective x u) Set.univ z
  x_min : IsMinOn (P.xObjective x u z) Set.univ p
  update : v = u + P.σ • (P.A p - z)

def IsOrbit (x : ℕ → H) (z u : ℕ → K) : Prop :=
  ∀ n, P.Step (x n) (u n) (z (n + 1)) (x (n + 1)) (u (n + 1))

noncomputable def dual (x : H) (u : K) : K :=
  prox (fenchelConjugate P.g) P.σ (u + P.σ • P.A x)

omit [FiniteDimensional ℝ H] in
theorem dual_eq (x : H) (u : K) :
    P.dual x u = u + P.σ • (P.A x - prox P.g P.σ⁻¹ (P.σ⁻¹ • u + P.A x)) := by
  have h := congrArg (P.σ • ·) (prox_add_smul_prox_fenchelConjugate P.proper_g
    P.convex_g P.closed_g (inv_pos.mpr P.σ_pos) (P.σ⁻¹ • u + P.A x))
  simp only [inv_inv, smul_add, smul_inv_smul₀ P.σ_pos.ne'] at h
  rw [dual, smul_sub, ← add_sub_assoc, eq_sub_iff_add_eq']
  exact h

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ K] in
private theorem zObjective_eq (x : H) (u z : K) :
    P.zObjective x u z = proxObjective P.g P.σ⁻¹ (P.σ⁻¹ • u + P.A x) z +
      ↑(-P.σ⁻¹ * ‖u‖ ^ 2 / 2 : ℝ) := by
  rw [zObjective, proxObjective, add_assoc, ← EReal.coe_add, inv_inv, halfSquaredDist,
    norm_sub_rev z, add_sub_assoc, norm_add_sq_real, real_inner_smul_left,
    norm_smul, Real.norm_of_nonneg (inv_pos.mpr P.σ_pos).le, mul_pow]
  congr 2
  have hs := P.σ_pos
  field_simp
  ring

private theorem xObjective_eq (x : H) (u z : K) (p : H) :
    P.xObjective x u z p = proxObjective P.f P.τ
      (x - P.τ • P.A.adjoint (u + P.σ • (P.A x - z))) p +
      ↑(⟪u, P.A x - z⟫ + P.σ / 2 * ‖P.A x - z‖ ^ 2 -
        P.τ / 2 * ‖P.A.adjoint (u + P.σ • (P.A x - z))‖ ^ 2 : ℝ) := by
  rw [xObjective, P.proxMetric_inner, proxObjective, add_assoc (P.f p), ← EReal.coe_add,
    halfSquaredDist, sub_sub_eq_add_sub, add_sub_right_comm, norm_add_sq_real (p - x),
    norm_smul, Real.norm_of_nonneg P.τ_pos.le, mul_pow, real_inner_smul_right,
    P.A.adjoint_inner_right, real_inner_comm _ (P.A (p - x)), inner_add_left,
    real_inner_smul_left, show P.A p - z = P.A x - z + P.A (p - x) by rw [map_sub]; abel,
    norm_add_sq_real, inner_add_right]
  congr 2
  have ht := P.τ_pos
  field_simp
  ring

omit [FiniteDimensional ℝ H] in
theorem z_min_iff (x : H) (u z : K) :
    IsMinOn (P.zObjective x u) Set.univ z ↔ z = prox P.g P.σ⁻¹ (P.σ⁻¹ • u + P.A x) := by
  rw [eq_comm, prox_eq_iff_isMinOn P.proper_g P.convex_g P.closed_g (inv_pos.mpr P.σ_pos)]
  simp only [isMinOn_univ_iff, P.zObjective_eq,
    (EReal.addLECancellable_coe _).add_le_add_iff_right]

theorem x_min_iff (x : H) (u z : K) (p : H) :
    IsMinOn (P.xObjective x u z) Set.univ p ↔
      p = prox P.f P.τ (x - P.τ • P.A.adjoint (u + P.σ • (P.A x - z))) := by
  rw [eq_comm, prox_eq_iff_isMinOn P.proper_f P.convex_f P.closed_f P.τ_pos]
  simp only [isMinOn_univ_iff, P.xObjective_eq,
    (EReal.addLECancellable_coe _).add_le_add_iff_right]

theorem step_iff (x : H) (u z : K) (p : H) (v : K) :
    P.Step x u z p v ↔
      z = prox P.g P.σ⁻¹ (P.σ⁻¹ • u + P.A x) ∧
      p = prox P.f P.τ (x - P.τ • P.A.adjoint (P.dual x u)) ∧
      v = P.dual x u + P.σ • P.A (p - x) := by
  have hu : u + P.σ • (P.A p - z) = u + P.σ • (P.A x - z) + P.σ • P.A (p - x) := by
    rw [map_sub, smul_sub, smul_sub, smul_sub]
    abel
  rw [P.dual_eq]
  constructor
  · rintro ⟨hz, hp, hv⟩
    rw [P.z_min_iff] at hz
    exact ⟨hz, by rw [← hz]; exact (P.x_min_iff ..).mp hp, by rw [← hz, hv, hu]⟩
  rintro ⟨hz, hp, hv⟩
  rw [← hz] at hp hv
  exact ⟨(P.z_min_iff ..).mpr hz, (P.x_min_iff ..).mpr hp, hv.trans hu.symm⟩

variable {P} {x p : H} {u z v : K}

theorem Step.dual_eq (hs : P.Step x u z p v) : P.dual x u = u + P.σ • (P.A x - z) := by
  rw [P.dual_eq, (P.z_min_iff ..).mp hs.z_min]

theorem Step.isPrimalDualStep (hs : P.Step x u z p v) :
    IsPrimalDualStep P.f P.g (fun _ => 0) P.A P.τ P.σ x (P.dual x u) p (P.dual p v) := by
  obtain ⟨_, hp, hv⟩ := (P.step_iff ..).mp hs
  refine isPrimalDualStep_zero_iff.mpr ⟨hp, ?_⟩
  have h : v + P.σ • P.A p = P.dual x u + P.σ • P.A ((2 : ℝ) • p - x) := by
    rw [hv, two_smul, map_sub, map_sub, map_add, smul_sub, smul_sub, smul_add]
    abel
  exact congrArg (prox (fenchelConjugate P.g) P.σ) h

variable {X : ℕ → H} {Z U : ℕ → K}

theorem IsOrbit.isPrimalDualOrbit (ho : P.IsOrbit X Z U) :
    IsPrimalDualOrbit P.f P.g (fun _ => 0) P.A P.τ P.σ X (fun n => P.dual (X n) (U n)) :=
  fun n => (ho n).isPrimalDualStep

variable (P) in
theorem isPrimalDualOrbit_iff (X : ℕ → H) (Y : ℕ → K) (u₀ z₀ : K) :
    IsPrimalDualOrbit P.f P.g (fun _ => 0) P.A P.τ P.σ X Y ∧ Y 0 = P.dual (X 0) u₀ ↔
    ∃ Z U, Z 0 = z₀ ∧ U 0 = u₀ ∧ P.IsOrbit X Z U ∧ ∀ n, Y n = P.dual (X n) (U n) := by
  constructor
  · rintro ⟨ho, h₀⟩
    let U (k : ℕ) : K := Nat.casesOn k u₀ (fun n => Y n + P.σ • P.A (X (n + 1) - X n))
    let Z (k : ℕ) : K := Nat.casesOn k z₀ (fun n => prox P.g P.σ⁻¹ (P.σ⁻¹ • U n + P.A (X n)))
    have hy (n : ℕ) : Y n = P.dual (X n) (U n) := by
      cases n with
      | zero => exact h₀
      | succ n =>
        rw [(ho n).2, dual, show U (n + 1) = Y n + P.σ • P.A (X (n + 1) - X n) from rfl]
        congr 1
        rw [two_smul, map_sub, map_add, map_sub, smul_sub, smul_add, smul_sub]
        abel
    refine ⟨Z, U, rfl, rfl, fun n => ?_, hy⟩
    rw [P.step_iff, ← hy]
    exact ⟨rfl, (isPrimalDualStep_zero_iff.mp (ho n)).1, rfl⟩
  rintro ⟨Z, U, _, rfl, ho, hy⟩
  rw [funext hy]
  exact ⟨ho.isPrimalDualOrbit, rfl⟩

end LinearizedADMM
end Optimlib
