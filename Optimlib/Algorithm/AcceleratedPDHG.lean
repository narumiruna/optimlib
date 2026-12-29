module

public import Optimlib.Algorithm.Proximal
public import Optimlib.Convex.StrongSubdiff
public import Optimlib.Duality.SaddleGap

import Optimlib.Variational.Monotone

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

noncomputable def acceleratedPDHGTheta (μ τ : ℝ) : ℝ :=
  1 / √(1 + 2 * μ * τ)

private theorem theta_pos {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) :
    0 < acceleratedPDHGTheta μ τ := by
  unfold acceleratedPDHGTheta
  positivity

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

noncomputable def acceleratedPDHGEnergy (A : H →L[ℝ] K) (τ σ : ℝ) (x : H) (y : K)
    (z p : H) (q : K) : ℝ :=
  σ * τ⁻¹ * (‖x - p‖ ^ 2 + ‖z - x‖ ^ 2) + ‖y - q‖ ^ 2 + 2 * σ * ⟪A (z - x), y - q⟫

private theorem block_nonneg {A : H →L[ℝ] K} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hA : τ * σ * ‖A‖ ^ 2 < 1) (d : H) (v : K) :
    0 ≤ σ * τ⁻¹ * ‖d‖ ^ 2 + ‖v‖ ^ 2 + 2 * σ * ⟪A d, v⟫ := by
  have hs : σ ^ 2 * ‖A‖ ^ 2 ≤ σ * τ⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hτ]
    linarith only [mul_le_mul_of_nonneg_left hA.le hσ.le]
  have hd : ‖σ • A d‖ ^ 2 ≤ σ * τ⁻¹ * ‖d‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hσ.le, mul_pow]
    calc
      _ ≤ σ ^ 2 * (‖A‖ * ‖d‖) ^ 2 := by gcongr; exact A.le_opNorm d
      _ ≤ _ := by rw [mul_pow, ← mul_assoc]; gcongr
  have h := sq_nonneg ‖σ • A d + v‖
  rw [norm_add_sq_real, real_inner_smul_left] at h
  linarith only [h, hd]

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]

structure IsAcceleratedPDHGOrbit (f : H → EReal) (g : K → EReal) (A : H →L[ℝ] K) (μ : ℝ)
    (τ σ : ℕ → ℝ) (x : ℕ → H) (y : ℕ → K) (z : ℕ → H) : Prop where
  extrapolate_zero : z 0 = x 0
  dual (k : ℕ) : y (k + 1) = prox (fenchelConjugate g) (σ k) (y k + σ k • A (z k))
  primal (k : ℕ) : x (k + 1) = prox f (τ k) (x k - τ k • A.adjoint (y (k + 1)))
  primalStep (k : ℕ) : τ (k + 1) = acceleratedPDHGTheta μ (τ k) * τ k
  dualStep (k : ℕ) : σ (k + 1) = σ k / acceleratedPDHGTheta μ (τ k)
  extrapolate (k : ℕ) : z (k + 1) = x (k + 1) + acceleratedPDHGTheta μ (τ k) • (x (k + 1) - x k)

theorem exists_acceleratedPDHGOrbit (f : H → EReal) (g : K → EReal) (A : H →L[ℝ] K)
    (μ τ₀ σ₀ : ℝ) (x₀ : H) (y₀ : K) :
    ∃ τ σ x y z, IsAcceleratedPDHGOrbit f g A μ τ σ x y z ∧
      τ 0 = τ₀ ∧ σ 0 = σ₀ ∧ x 0 = x₀ ∧ y 0 = y₀ := by
  let s : ℕ → ℝ × ℝ × H × K × H := Nat.rec (motive := fun _ => ℝ × ℝ × H × K × H)
    (τ₀, σ₀, x₀, y₀, x₀) fun _ (τ, σ, x, y, z) =>
      let y' := prox (fenchelConjugate g) σ (y + σ • A z)
      let x' := prox f τ (x - τ • A.adjoint y')
      let θ := acceleratedPDHGTheta μ τ
      (θ * τ, σ / θ, x', y', x' + θ • (x' - x))
  exact ⟨fun k => (s k).1, fun k => (s k).2.1, fun k => (s k).2.2.1,
    fun k => (s k).2.2.2.1, fun k => (s k).2.2.2.2,
    ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    rfl, rfl, rfl, rfl⟩

namespace IsAcceleratedPDHGOrbit

variable {f : H → EReal} {g : K → EReal} {A : H →L[ℝ] K} {μ : ℝ} {τ σ : ℕ → ℝ}
  {x z : ℕ → H} {y : ℕ → K} {p : H} {q : K}
  (ho : IsAcceleratedPDHGOrbit f g A μ τ σ x y z)
  (hμ : 0 < μ) (hτ : 0 < τ 0) (hσ : 0 < σ 0)

include ho hμ hτ

theorem primalStep_pos (k : ℕ) : 0 < τ k := by
  induction k with
  | zero => exact hτ
  | succ k ih =>
    rw [ho.primalStep]
    exact mul_pos (theta_pos hμ ih) ih

theorem primalStep_antitone : Antitone τ := by
  apply antitone_nat_of_succ_le
  intro k
  have ht := ho.primalStep_pos hμ hτ k
  rw [ho.primalStep]
  unfold acceleratedPDHGTheta
  exact mul_le_of_le_one_left ht.le ((div_le_one (by positivity)).mpr
    (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))))

theorem le_step_ratio (k : ℕ) :
    1 + (k : ℝ) * (√(1 + 2 * μ * τ 0) - 1) ≤ τ 0 * (τ k)⁻¹ := by
  have he (i : ℕ) : √(1 + 2 * μ * τ i) - 1 =
      τ i * (2 * μ / (√(1 + 2 * μ * τ i) + 1)) := by
    have ht := ho.primalStep_pos hμ hτ i
    rw [← mul_div_assoc, eq_div_iff (by positivity)]
    nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + 2 * μ * τ i by positivity)]
  induction k with
  | zero => simp [hτ.ne']
  | succ k ih =>
    have ht := ho.primalStep_pos hμ hτ k
    have hle := ho.primalStep_antitone hμ hτ (Nat.zero_le k)
    have hd : √(1 + 2 * μ * τ 0) - 1 ≤
        τ 0 * (2 * μ / (√(1 + 2 * μ * τ k) + 1)) := by
      rw [he 0]
      gcongr
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    refine (add_le_add ih hd).trans_eq ?_
    rw [ho.primalStep, acceleratedPDHGTheta, one_div, mul_inv_rev, inv_inv,
      ← mul_assoc, eq_comm, ← sub_eq_iff_eq_add', ← mul_sub_one, he k]
    field_simp

include hσ in
theorem dualStep_pos (k : ℕ) : 0 < σ k := by
  induction k with
  | zero => exact hσ
  | succ k ih =>
    rw [ho.dualStep]
    exact div_pos ih (theta_pos hμ (ho.primalStep_pos hμ hτ k))

theorem product_eq (k : ℕ) : τ k * σ k = τ 0 * σ 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hθ := theta_pos hμ (ho.primalStep_pos hμ hτ k)
    rw [ho.primalStep, ho.dualStep, ← ih]
    field_simp

private theorem energy_succ (k : ℕ) :
    acceleratedPDHGEnergy A (τ (k + 1)) (σ (k + 1)) (x (k + 1)) (y (k + 1)) (z (k + 1)) p q =
      (σ k * (τ k)⁻¹ + 2 * σ k * μ) * ‖x (k + 1) - p‖ ^ 2 +
        σ k * (τ k)⁻¹ * ‖x (k + 1) - x k‖ ^ 2 + ‖y (k + 1) - q‖ ^ 2 +
        2 * σ k * ⟪A (x (k + 1) - x k), y (k + 1) - q⟫ := by
  have ht := ho.primalStep_pos hμ hτ k
  have hθ := theta_pos hμ ht
  have h₁ : σ (k + 1) * (τ (k + 1))⁻¹ = σ k * (τ k)⁻¹ + 2 * σ k * μ := by
    rw [ho.dualStep, ho.primalStep, acceleratedPDHGTheta, one_div, div_inv_eq_mul,
      mul_inv_rev, inv_inv]
    calc
      _ = σ k * (τ k)⁻¹ * √(1 + 2 * μ * τ k) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]; field_simp
  have h₂ : σ (k + 1) * (τ (k + 1))⁻¹ * acceleratedPDHGTheta μ (τ k) ^ 2 = σ k * (τ k)⁻¹ := by
    rw [ho.dualStep, ho.primalStep]
    field_simp
  have h₃ : σ (k + 1) * acceleratedPDHGTheta μ (τ k) = σ k := by
    rw [ho.dualStep, div_mul_cancel₀ _ hθ.ne']
  rw [acceleratedPDHGEnergy, ho.extrapolate, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hθ.le, mul_pow, map_smul, real_inner_smul_left, mul_add,
    ← mul_assoc _ (acceleratedPDHGTheta _ _ ^ 2), h₂, h₁,
    mul_assoc 2 (σ (k + 1)), ← mul_assoc _ (acceleratedPDHGTheta _ _), h₃, ← mul_assoc 2 (σ k)]

variable (hf : IsProperFunction f) (hfl : LowerSemicontinuous f) (hfμ : IsStronglyConvex f μ)
  (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
  (hs : IsFenchelSaddle f g (fun _ => 0) A p q)

include hσ hf hfl hfμ hg hgc hgl hs

private theorem basic_step (k : ℕ) :
    (σ k * (τ k)⁻¹ + 2 * σ k * μ) * ‖x (k + 1) - p‖ ^ 2 +
      σ k * (τ k)⁻¹ * ‖x (k + 1) - x k‖ ^ 2 + ‖y (k + 1) - q‖ ^ 2 +
      ‖y (k + 1) - y k‖ ^ 2 + 2 * σ k * ⟪A (x (k + 1) - z k), y (k + 1) - q⟫ ≤
      σ k * (τ k)⁻¹ * ‖x k - p‖ ^ 2 + ‖y k - q‖ ^ 2 := by
  have ht := ho.primalStep_pos hμ hτ k
  have hu := ho.dualStep_pos hμ hτ hσ k
  have hfc := hfμ.convex_realEpigraph hf hμ.le
  obtain ⟨hp, hq⟩ := (isFenchelSaddle_iff hf hfc hg (convexOn_const 0 convex_univ)
    (differentiable_const 0)).mp hs
  rw [show gradient (fun _ : H => (0 : ℝ)) p = 0 from gradient_const p 0, zero_add] at hp
  have hx := (prox_eq_iff hf hfc hfl ht _ _).mp (ho.primal k).symm
  have hy := (prox_eq_iff (hg.fenchelConjugate hgc hgl) (convex_realEpigraph_fenchelConjugate g)
    (lowerSemicontinuous_fenchelConjugate g) hu _ _).mp (ho.dual k).symm
  rw [sub_right_comm, smul_sub, inv_smul_smul₀ ht.ne'] at hx
  rw [add_sub_right_comm, smul_add, inv_smul_smul₀ hu.ne'] at hy
  have h₁ := (isStronglyConvex_iff_convexSubdiff_strongMonotone hf hfc hfl hμ.le).mp hfμ
    _ _ _ _ hx hp
  have h₂ := isMonotoneGraph_convexSubdiff _ hy hq
  rw [sub_neg_eq_add, sub_add, ← map_sub, inner_sub_left, real_inner_smul_left,
    A.adjoint_inner_left, real_inner_comm (A (x (k + 1) - p))] at h₁
  rw [add_sub_assoc, ← map_sub, inner_add_left, real_inner_smul_left] at h₂
  have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hu.le
  rw [add_zero, mul_add, mul_add (σ k) (_ * _), ← mul_assoc (σ k) (σ k)⁻¹,
    mul_inv_cancel₀ hu.ne', one_mul] at h
  have hx' := norm_add_sq_real (x k - x (k + 1)) (x (k + 1) - p)
  have hy' := norm_add_sq_real (y k - y (k + 1)) (y (k + 1) - q)
  rw [sub_add_sub_cancel, norm_sub_rev (x k) (x (k + 1))] at hx'
  rw [sub_add_sub_cancel, norm_sub_rev (y k) (y (k + 1))] at hy'
  rw [← sub_sub_sub_cancel_right (x (k + 1)) (z k) p, map_sub, inner_sub_left]
  linarith only [h, congrArg (σ k * (τ k)⁻¹ * ·) hx', hy']

variable (hA : τ 0 * σ 0 * ‖A‖ ^ 2 < 1)

include hA

theorem energy_le (k : ℕ) :
    acceleratedPDHGEnergy A (τ (k + 1)) (σ (k + 1)) (x (k + 1)) (y (k + 1)) (z (k + 1)) p q ≤
      acceleratedPDHGEnergy A (τ k) (σ k) (x k) (y k) (z k) p q := by
  have hb := block_nonneg (A := A) (ho.primalStep_pos hμ hτ k) (ho.dualStep_pos hμ hτ hσ k)
    (by rw [ho.product_eq hμ hτ]; exact hA) (z k - x k) (y k - y (k + 1))
  have h := ho.basic_step hμ hτ hσ hf hfl hfμ hg hgc hgl hs k
  rw [← sub_sub_sub_cancel_right (x (k + 1)) (z k) (x k), map_sub, inner_sub_left] at h
  rw [norm_sub_rev (y k) (y (k + 1)),
    show ⟪A (z k - x k), y k - y (k + 1)⟫ =
      ⟪A (z k - x k), y k - q⟫ - ⟪A (z k - x k), y (k + 1) - q⟫ by
      rw [← inner_sub_right, sub_sub_sub_cancel_right]] at hb
  rw [ho.energy_succ hμ hτ, acceleratedPDHGEnergy]
  linarith only [h, hb]

theorem norm_sub_sq_le (k : ℕ) :
    ‖x k - p‖ ^ 2 ≤
      (‖x 0 - p‖ ^ 2 + τ 0 / σ 0 * ‖y 0 - q‖ ^ 2) /
        (1 + (k : ℝ) * (√(1 + 2 * μ * τ 0) - 1)) ^ 2 := by
  have ht := ho.primalStep_pos hμ hτ k
  have hu := ho.dualStep_pos hμ hτ hσ k
  have hb := block_nonneg (A := A) ht hu (by rw [ho.product_eq hμ hτ]; exact hA)
    (z k - x k) (y k - q)
  have hanti : Antitone (fun i => acceleratedPDHGEnergy A (τ i) (σ i) (x i) (y i) (z i) p q) :=
    antitone_nat_of_succ_le (ho.energy_le hμ hτ hσ hf hfl hfμ hg hgc hgl hs hA)
  have he := hanti (Nat.zero_le k)
  simp only [acceleratedPDHGEnergy, ho.extrapolate_zero, sub_self, norm_zero, zero_pow two_ne_zero,
    add_zero, map_zero, inner_zero_left, mul_zero] at he
  have hbound : σ k * (τ k)⁻¹ * ‖x k - p‖ ^ 2 ≤
      σ 0 * (τ 0)⁻¹ * ‖x 0 - p‖ ^ 2 + ‖y 0 - q‖ ^ 2 := by
    linarith only [he, hb]
  have hw : σ 0 * (τ 0)⁻¹ * (τ 0 * (τ k)⁻¹) ^ 2 = σ k * (τ k)⁻¹ := by
    calc
      _ = τ 0 * σ 0 * ((τ k)⁻¹) ^ 2 := by field_simp
      _ = _ := by rw [← ho.product_eq hμ hτ k]; field_simp
  have hnum : σ 0 * (τ 0)⁻¹ * (‖x 0 - p‖ ^ 2 + τ 0 / σ 0 * ‖y 0 - q‖ ^ 2) =
      σ 0 * (τ 0)⁻¹ * ‖x 0 - p‖ ^ 2 + ‖y 0 - q‖ ^ 2 := by field_simp
  have hpos : 0 < 1 + (k : ℝ) * (√(1 + 2 * μ * τ 0) - 1) := by
    have h : 0 < √(1 + 2 * μ * τ 0) - 1 := by
      rw [sub_pos, Real.lt_sqrt zero_le_one, one_pow]
      exact lt_add_of_pos_right _ (by positivity)
    positivity
  have hw₀ : 0 < σ 0 * (τ 0)⁻¹ := by positivity
  rw [le_div_iff₀' (pow_pos hpos 2), ← mul_le_mul_iff_right₀ hw₀, ← mul_assoc, hnum]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hpos.le (ho.le_step_ratio hμ hτ k) 2) hw₀.le) (sq_nonneg _)).trans ?_
  rwa [hw]

end IsAcceleratedPDHGOrbit

end Optimlib
