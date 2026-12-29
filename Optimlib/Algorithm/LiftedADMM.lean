module

public import Optimlib.Algorithm.PrimalDualADMM
public import Optimlib.Algorithm.ADMMSplitting
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Optimlib.Analysis.OperatorSquareRoot

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.LinearizedADMM

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [FiniteDimensional ℝ H] [FiniteDimensional ℝ K] (P : LinearizedADMM H K)

def IsLiftFactor (D : H →L[ℝ] H) : Prop :=
  D.adjoint.comp D = (P.τ * P.σ)⁻¹ • ContinuousLinearMap.id ℝ H - P.A.adjoint.comp P.A

theorem isLiftFactor_iff (D : H →L[ℝ] H) :
    P.IsLiftFactor D ↔ D.adjoint.comp D = P.σ⁻¹ • P.proxMetric := by
  rw [IsLiftFactor, proxMetric, smul_sub, inv_smul_smul₀ P.σ_pos.ne', smul_smul, mul_inv_rev]

theorem exists_liftFactor : ∃ D : H →L[ℝ] H, D.IsPositive ∧ P.IsLiftFactor D := by
  obtain ⟨D, hD, hsq⟩ := exists_positive_sqrt
    (P.proxMetric_isPositive.smul_of_nonneg (inv_pos.mpr P.σ_pos).le)
  refine ⟨D, hD, (P.isLiftFactor_iff D).mpr ?_⟩
  rw [show D.adjoint = D from hD.isSelfAdjoint.star_eq]
  exact hsq

variable {P} {D : H →L[ℝ] H}

theorem IsLiftFactor.inner_eq (hD : P.IsLiftFactor D) (a : H) :
    ⟪P.proxMetric a, a⟫ = P.σ * ‖D a‖ ^ 2 := by
  have he : P.proxMetric = P.σ • D.adjoint.comp D := by
    rw [(P.isLiftFactor_iff D).mp hD, smul_inv_smul₀ P.σ_pos.ne']
  rw [he]
  change ⟪P.σ • D.adjoint (D a), a⟫ = _
  rw [real_inner_smul_left, D.adjoint_inner_left, real_inner_self_eq_norm_sq]

variable (P)

noncomputable def lift (D : H →L[ℝ] H) :
    ADMMProblem (WithLp 2 (K × H)) H (WithLp 2 (K × H)) where
  f r := P.g r.fst
  g := P.f
  A := -LinearMap.id
  B := (WithLp.prodContinuousLinearEquiv 2 ℝ K H).symm.toLinearEquiv.toLinearMap.comp
    (P.A.toLinearMap.prod D.toLinearMap)
  b := 0
  ρ := P.σ
  ρ_pos := P.σ_pos
  proper_f := by
    obtain ⟨z, hz⟩ := P.proper_g.nonempty
    exact ⟨fun r => P.proper_g.ne_bot r.fst, WithLp.toLp 2 (z, 0), hz⟩
  proper_g := P.proper_f
  closed_f := P.closed_g.comp (WithLp.prod_continuous_ofLp 2 K H).fst
  closed_g := P.closed_f
  convex_f := P.convex_g.is_linear_preimage
    (f := fun p : WithLp 2 (K × H) × ℝ => (p.1.fst, p.2)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  convex_g := P.convex_f

def liftState (x : H) (z : K) (w : H) (u : K) (v : H) :
    ADMMState (WithLp 2 (K × H)) H (WithLp 2 (K × H)) :=
  ⟨WithLp.toLp 2 (z, w), x, WithLp.toLp 2 (u, v)⟩

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ K] in
private theorem penalty_eq (u : K) (v : H) (r : WithLp 2 (K × H)) :
    ⟪WithLp.toLp 2 (u, v), r⟫ + P.σ / 2 * ‖r‖ ^ 2 =
    ⟪u, r.fst⟫ + P.σ / 2 * ‖r.fst‖ ^ 2 + P.σ / 2 * ‖r.snd + P.σ⁻¹ • v‖ ^ 2 +
      -P.σ⁻¹ * ‖v‖ ^ 2 / 2 := by
  rw [WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2]
  change ⟪u, r.fst⟫ + ⟪v, r.snd⟫ + P.σ / 2 * (‖r.fst‖ ^ 2 + ‖r.snd‖ ^ 2) = _
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm v, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr P.σ_pos).le, mul_pow]
  have hs := P.σ_pos
  field_simp
  ring

private theorem first_min_iff (D : H →L[ℝ] H) (x : H) (u : K) (v : H) (z : K) (w : H) :
    IsMinOn (admmBlockObjective (P.lift D).f (P.lift D).A ((P.lift D).B x - (P.lift D).b)
      (WithLp.toLp 2 (u, v)) P.σ) Set.univ (WithLp.toLp 2 (z, w)) ↔
    IsMinOn (P.zObjective x u) Set.univ z ∧ w = D x + P.σ⁻¹ • v := by
  have he (r : WithLp 2 (K × H)) :
      admmBlockObjective (P.lift D).f (P.lift D).A ((P.lift D).B x - (P.lift D).b)
        (WithLp.toLp 2 (u, v)) P.σ r =
      P.zObjective x u r.fst + ↑(P.σ / 2 * ‖D x + P.σ⁻¹ • v - r.snd‖ ^ 2 : ℝ) +
        ↑(-P.σ⁻¹ * ‖v‖ ^ 2 / 2 : ℝ) := by
    rw [admmBlockObjective, P.penalty_eq]
    change P.g r.fst + ↑(⟪u, -r.fst + (P.A x - 0)⟫ + P.σ / 2 * ‖-r.fst + (P.A x - 0)‖ ^ 2 +
      P.σ / 2 * ‖-r.snd + (D x - 0) + P.σ⁻¹ • v‖ ^ 2 + -P.σ⁻¹ * ‖v‖ ^ 2 / 2 : ℝ) = _
    rw [sub_zero, sub_zero, neg_add_eq_sub, neg_add_eq_sub, sub_add_eq_add_sub,
      EReal.coe_add, EReal.coe_add, zObjective, ← add_assoc, ← add_assoc]
  simp only [isMinOn_univ_iff, he, WithLp.toLp_fst, WithLp.toLp_snd,
    (EReal.addLECancellable_coe _).add_le_add_iff_right]
  constructor
  · intro h
    have hz (a : K) : P.zObjective x u z ≤ P.zObjective x u a :=
      (EReal.addLECancellable_coe _).add_le_add_iff_right.mp (h (WithLp.toLp 2 (a, w)))
    have hg : z ∈ effectiveDomain P.g := by
      rw [(P.z_min_iff ..).mp (isMinOn_univ_iff.mpr hz)]
      exact (prox_mem_convexSubdiff P.proper_g P.convex_g P.closed_g
        (inv_pos.mpr P.σ_pos) _).1
    refine ⟨hz, ?_⟩
    specialize h (WithLp.toLp 2 (z, D x + P.σ⁻¹ • v))
    rw [WithLp.toLp_fst, WithLp.toLp_snd, zObjective, ← P.proper_g.coe_toReal hg,
      ← EReal.coe_add, (EReal.addLECancellable_coe _).add_le_add_iff_left,
      EReal.coe_le_coe_iff, mul_le_mul_iff_right₀ (half_pos P.σ_pos), sub_self, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0)] at h
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm h (sq_nonneg _))))).symm
  rintro ⟨hz, rfl⟩ r
  refine add_le_add (hz r.fst) (EReal.coe_le_coe ?_)
  exact mul_le_mul_of_nonneg_left (by simp) (half_pos P.σ_pos).le

private theorem second_min_iff (hD : P.IsLiftFactor D) (x : H) (u : K) (v : H) (z : K) (p : H) :
    IsMinOn (admmBlockObjective (P.lift D).g (P.lift D).B
      ((P.lift D).A (WithLp.toLp 2 (z, D x + P.σ⁻¹ • v)) - (P.lift D).b)
      (WithLp.toLp 2 (u, v)) P.σ) Set.univ p ↔ IsMinOn (P.xObjective x u z) Set.univ p := by
  have he (a : H) :
      admmBlockObjective (P.lift D).g (P.lift D).B
        ((P.lift D).A (WithLp.toLp 2 (z, D x + P.σ⁻¹ • v)) - (P.lift D).b)
        (WithLp.toLp 2 (u, v)) P.σ a = P.xObjective x u z a + ↑(-P.σ⁻¹ * ‖v‖ ^ 2 / 2 : ℝ) := by
    rw [admmBlockObjective, P.penalty_eq]
    change P.f a + ↑(⟪u, P.A a + (-z - 0)⟫ + P.σ / 2 * ‖P.A a + (-z - 0)‖ ^ 2 +
      P.σ / 2 * ‖D a + (-(D x + P.σ⁻¹ • v) - 0) + P.σ⁻¹ • v‖ ^ 2 + -P.σ⁻¹ * ‖v‖ ^ 2 / 2 : ℝ) = _
    rw [sub_zero, sub_zero, ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_sub, sub_add_cancel,
      xObjective, hD.inner_eq, map_sub, div_mul_eq_mul_div _ _ (‖D a - D x‖ ^ 2),
      EReal.coe_add, ← add_assoc]
  simp only [isMinOn_univ_iff, he, (EReal.addLECancellable_coe _).add_le_add_iff_right]

private theorem multiplier_iff (D : H →L[ℝ] H) (x : H) (u : K) (v : H)
    (z : K) (p : H) (u' : K) (v' : H) :
    WithLp.toLp 2 (u', v') = WithLp.toLp 2 (u, v) +
      P.σ • (P.lift D).residual (liftState p z (D x + P.σ⁻¹ • v) u' v') ↔
    u' = u + P.σ • (P.A p - z) ∧ v' = P.σ • D (p - x) := by
  change WithLp.toLp 2 (u', v') = WithLp.toLp 2
    (u + P.σ • (-z + P.A p - 0), v + P.σ • (-(D x + P.σ⁻¹ • v) + D p - 0)) ↔ _
  rw [(WithLp.toLp_injective 2).eq_iff, Prod.mk.injEq, sub_zero, sub_zero, neg_add_eq_sub,
    neg_add_eq_sub, ← sub_sub, smul_sub _ (D p - D x), smul_inv_smul₀ P.σ_pos.ne',
    add_sub_cancel, map_sub]

theorem lift_step_iff (hD : P.IsLiftFactor D) (x : H) (z : K) (w : H) (u : K) (v : H)
    (p : H) (z' : K) (w' : H) (u' : K) (v' : H) :
    (P.lift D).Step (liftState x z w u v) (liftState p z' w' u' v') ↔
    P.Step x u z' p u' ∧ w' = D x + P.σ⁻¹ • v ∧ v' = P.σ • D (p - x) := by
  constructor
  · rintro ⟨hz, hp, hu⟩
    obtain ⟨hz', rfl⟩ := (P.first_min_iff D x u v z' w').mp hz
    obtain ⟨hu, hv⟩ := (P.multiplier_iff D x u v z' p u' v').mp hu
    exact ⟨⟨hz', (P.second_min_iff hD x u v z' p).mp hp, hu⟩, rfl, hv⟩
  rintro ⟨⟨hz, hp, hu⟩, rfl, hv⟩
  exact ⟨(P.first_min_iff D x u v z' _).mpr ⟨hz, rfl⟩,
    (P.second_min_iff hD x u v z' p).mpr hp, (P.multiplier_iff D x u v z' p u' v').mpr ⟨hu, hv⟩⟩

theorem lift_solvable (hD : P.IsLiftFactor D) : (P.lift D).Solvable := by
  intro s
  let y := P.dual s.z s.y.fst
  let p := prox P.f P.τ (s.z - P.τ • P.A.adjoint y)
  let z := prox P.g P.σ⁻¹ (P.σ⁻¹ • s.y.fst + P.A s.z)
  let u := y + P.σ • P.A (p - s.z)
  refine ⟨liftState p z (D s.z + P.σ⁻¹ • s.y.snd) u (P.σ • D (p - s.z)), ?_⟩
  apply (P.lift_step_iff hD s.z s.x.fst s.x.snd s.y.fst s.y.snd p z _ u _).mpr
  exact ⟨(P.step_iff ..).mpr ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

theorem lift_orbit_iff (hD : P.IsLiftFactor D) (X : ℕ → H) (Z : ℕ → K)
    (W : ℕ → H) (U : ℕ → K) (V : ℕ → H) :
    (P.lift D).IsOrbit (fun n => liftState (X n) (Z n) (W n) (U n) (V n)) ↔
    P.IsOrbit X Z U ∧ ∀ n, W (n + 1) = D (X n) + P.σ⁻¹ • V n ∧
      V (n + 1) = P.σ • D (X (n + 1) - X n) := by
  simp only [ADMMProblem.IsOrbit, P.lift_step_iff hD, IsOrbit, forall_and]

variable {P} {X : ℕ → H} {Z U : ℕ → K}

theorem IsOrbit.exists_lift (ho : P.IsOrbit X Z U) (hD : P.IsLiftFactor D) (w₀ v₀ : H) :
    ∃ W V : ℕ → H, W 0 = w₀ ∧ V 0 = v₀ ∧
      (P.lift D).IsOrbit (fun n => liftState (X n) (Z n) (W n) (U n) (V n)) := by
  let V (k : ℕ) : H := Nat.casesOn k v₀ (fun n => P.σ • D (X (n + 1) - X n))
  let W (k : ℕ) : H := Nat.casesOn k w₀ (fun n => D (X n) + P.σ⁻¹ • V n)
  exact ⟨W, V, rfl, rfl, (P.lift_orbit_iff hD ..).mpr ⟨ho, fun _ => ⟨rfl, rfl⟩⟩⟩

variable (P)

theorem isPrimalDualOrbit_iff_lift (hD : P.IsLiftFactor D) (X : ℕ → H) (Y : ℕ → K)
    (u₀ z₀ : K) (w₀ v₀ : H) :
    IsPrimalDualOrbit P.f P.g (fun _ => 0) P.A P.τ P.σ X Y ∧ Y 0 = P.dual (X 0) u₀ ↔
    ∃ (Z : ℕ → K) (W : ℕ → H) (U : ℕ → K) (V : ℕ → H),
      Z 0 = z₀ ∧ W 0 = w₀ ∧ U 0 = u₀ ∧ V 0 = v₀ ∧
      (P.lift D).IsOrbit (fun n => liftState (X n) (Z n) (W n) (U n) (V n)) ∧
      ∀ n, Y n = P.dual (X n) (U n) := by
  rw [P.isPrimalDualOrbit_iff X Y u₀ z₀]
  constructor
  · rintro ⟨Z, U, hz, hu, ho, hy⟩
    obtain ⟨W, V, hw, hv, hl⟩ := ho.exists_lift hD w₀ v₀
    exact ⟨Z, W, U, V, hz, hw, hu, hv, hl, hy⟩
  rintro ⟨Z, W, U, V, hz, _, hu, _, hl, hy⟩
  exact ⟨Z, U, hz, hu, ((P.lift_orbit_iff hD ..).mp hl).1, hy⟩

noncomputable def drPoint (D : H →L[ℝ] H) (x : H) (y : K) : WithLp 2 (K × H) :=
  WithLp.toLp 2 (y - P.σ • P.A x, -(P.σ • D x))

theorem lift_dualPoint (hD : P.IsLiftFactor D) {x w v p w' v' : H} {z u z' u' : K}
    (hs : (P.lift D).Step (liftState x z w u v) (liftState p z' w' u' v')) :
    (P.lift D).dualPoint (liftState p z' w' u' v') = P.drPoint D x (P.dual x u) := by
  obtain ⟨hs', _, hv⟩ := (P.lift_step_iff hD ..).mp hs
  have hu := ((P.step_iff ..).mp hs').2.2
  change WithLp.toLp 2 (u' - P.σ • P.A p, v' - P.σ • D p) = _
  rw [hu, hv, drPoint, map_sub, map_sub, smul_sub, smul_sub]
  congr 2 <;> abel

variable {P} in
theorem IsOrbit.dualDR (ho : P.IsOrbit X Z U) (hD : P.IsLiftFactor D) (k : ℕ) :
    P.drPoint D (X (k + 1)) (P.dual (X (k + 1)) (U (k + 1))) =
      (P.lift D).dualDR (P.drPoint D (X k) (P.dual (X k) (U k))) := by
  obtain ⟨W, V, _, _, hl⟩ := ho.exists_lift hD 0 0
  rw [← P.lift_dualPoint hD (hl (k + 1)), ← P.lift_dualPoint hD (hl k)]
  exact (hl (k + 1)).dualDR (hl k)

variable {P} in
theorem IsOrbit.drPoint_eq_iterate (ho : P.IsOrbit X Z U) (hD : P.IsLiftFactor D) (k : ℕ) :
    P.drPoint D (X k) (P.dual (X k) (U k)) =
      (P.lift D).dualDR^[k] (P.drPoint D (X 0) (P.dual (X 0) (U 0))) := by
  obtain ⟨W, V, _, _, hl⟩ := ho.exists_lift hD 0 0
  rw [← P.lift_dualPoint hD (hl k), ← P.lift_dualPoint hD (hl 0)]
  exact hl.dualPoint_eq_iterate k

theorem drPoint_eq_iterate (hD : P.IsLiftFactor D) {Y : ℕ → K} {u₀ : K}
    (ho : IsPrimalDualOrbit P.f P.g (fun _ => 0) P.A P.τ P.σ X Y) (h₀ : Y 0 = P.dual (X 0) u₀)
    (k : ℕ) : P.drPoint D (X k) (Y k) = (P.lift D).dualDR^[k] (P.drPoint D (X 0) (Y 0)) := by
  obtain ⟨Z, U, _, _, hu, hy⟩ := (P.isPrimalDualOrbit_iff X Y u₀ 0).mp ⟨ho, h₀⟩
  rw [hy k, hy 0]
  exact hu.drPoint_eq_iterate hD k

end Optimlib.LinearizedADMM
