module

public import Optimlib.Algorithm.LiftedADMM
public import Optimlib.Algorithm.ADMMConvergence

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace Optimlib.LinearizedADMM

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]
  {P : LinearizedADMM H K} {D : H →L[ℝ] H}

theorem IsLiftFactor.norm_sq_add_norm_sq (hD : P.IsLiftFactor D) (x : H) :
    ‖P.A x‖ ^ 2 + ‖D x‖ ^ 2 = (P.τ * P.σ)⁻¹ * ‖x‖ ^ 2 := by
  apply mul_left_cancel₀ P.σ_pos.ne'
  rw [mul_add, mul_inv_rev, ← mul_assoc, mul_inv_cancel_left₀ P.σ_pos.ne']
  exact (sub_eq_iff_eq_add'.mp ((P.proxMetric_inner x).symm.trans (hD.inner_eq x))).symm

variable (P) in
theorem lift_A_injective (D : H →L[ℝ] H) : Function.Injective (P.lift D).A :=
  neg_injective

theorem IsLiftFactor.lift_B_injective (hD : P.IsLiftFactor D) :
    Function.Injective (P.lift D).B := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have he : ‖(P.lift D).B x‖ ^ 2 = (P.τ * P.σ)⁻¹ * ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact hD.norm_sq_add_norm_sq x
  simpa [hx, P.τ_pos.ne', P.σ_pos.ne'] using he.symm

variable (P)

theorem step_self_iff (x : H) (u z : K) :
    P.Step x u z x u ↔ z = P.A x ∧ IsFenchelSaddle P.f P.g (fun _ => 0) P.A x u := by
  have hd : u = P.dual x u ↔ P.A x = prox P.g P.σ⁻¹ (P.σ⁻¹ • u + P.A x) := by
    rw [P.dual_eq, eq_comm, add_eq_left, smul_eq_zero, or_iff_right P.σ_pos.ne', sub_eq_zero]
  rw [P.step_iff, sub_self, map_zero, smul_zero, add_zero,
    ← isPrimalDualStep_self_iff P.proper_f P.convex_f P.closed_f P.proper_g P.convex_g
      P.closed_g (convexOn_const 0 convex_univ) (differentiable_const _) P.τ_pos P.σ_pos,
    isPrimalDualStep_zero_iff, two_smul, add_sub_cancel_right]
  change _ ↔ z = P.A x ∧ x = prox P.f P.τ (x - P.τ • P.A.adjoint u) ∧ u = P.dual x u
  constructor
  · rintro ⟨hz, hx, hu⟩
    exact ⟨hz.trans (hd.mp hu).symm, by rwa [← hu] at hx, hu⟩
  rintro ⟨rfl, hx, hu⟩
  exact ⟨hd.mp hu, by rwa [← hu], hu⟩

theorem lift_isSaddle_iff (hD : P.IsLiftFactor D)
    (q : ADMMState (WithLp 2 (K × H)) H (WithLp 2 (K × H))) :
    (P.lift D).IsSaddle q ↔ IsFenchelSaddle P.f P.g (fun _ => 0) P.A q.z q.y.fst ∧
      q.x.fst = P.A q.z ∧ q.x.snd = D q.z ∧ q.y.snd = 0 := by
  rw [← ADMMProblem.step_self_iff]
  refine (P.lift_step_iff hD q.z q.x.fst q.x.snd q.y.fst q.y.snd
    q.z q.x.fst q.x.snd q.y.fst q.y.snd).trans ?_
  rw [P.step_self_iff, sub_self, map_zero, smul_zero]
  constructor
  · rintro ⟨⟨hz, hs⟩, hw, hv⟩
    exact ⟨hs, hz, by simpa only [hv, smul_zero, add_zero] using hw, hv⟩
  rintro ⟨hs, hz, hw, hv⟩
  exact ⟨⟨hz, hs⟩, by rw [hv, smul_zero, add_zero, hw], hv⟩

theorem liftState_isSaddle_iff (hD : P.IsLiftFactor D) (x : H) (y : K) :
    (P.lift D).IsSaddle (liftState x (P.A x) (D x) y 0) ↔
      IsFenchelSaddle P.f P.g (fun _ => 0) P.A x y := by
  simp [P.lift_isSaddle_iff hD, liftState]

variable {P} {X : ℕ → H} {Z U Y : ℕ → K} {a : H} {b : K}

theorem IsOrbit.tendsto (ho : P.IsOrbit X Z U)
    (hab : IsFenchelSaddle P.f P.g (fun _ => 0) P.A a b) :
    ∃ x y, IsFenchelSaddle P.f P.g (fun _ => 0) P.A x y ∧
      Tendsto X atTop (𝓝 x) ∧ Tendsto Z atTop (𝓝 (P.A x)) ∧ Tendsto U atTop (𝓝 y) ∧
      Tendsto (fun n => P.dual (X n) (U n)) atTop (𝓝 y) := by
  obtain ⟨D, _, hD⟩ := P.exists_liftFactor
  obtain ⟨W, V, _, _, hl⟩ := ho.exists_lift hD 0 0
  have hp := (P.liftState_isSaddle_iff hD a b).mpr hab
  obtain ⟨q, hq, hzw, hx, huv⟩ := hl.tendsto_saddle_of_injective hp (P.lift_A_injective D)
    hD.lift_B_injective
  obtain ⟨hs, he, _, _⟩ := (P.lift_isSaddle_iff hD q).mp hq
  have hz : Tendsto Z atTop (𝓝 (P.A q.z)) := by
    rw [← he]
    exact ((WithLp.continuous_fst 2 K H).tendsto _).comp hzw
  have hu : Tendsto U atTop (𝓝 q.y.fst) := ((WithLp.continuous_fst 2 K H).tendsto _).comp huv
  refine ⟨q.z, q.y.fst, hs, hx, hz, hu, ?_⟩
  have hAx := (P.A.continuous.tendsto q.z).comp hx
  have hd := hu.add ((hAx.sub ((tendsto_add_atTop_iff_nat 1).mpr hz)).const_smul P.σ)
  rw [sub_self, smul_zero, add_zero] at hd
  exact hd.congr' (.of_forall fun n => (ho n).dual_eq.symm)

variable (P) in
theorem tendsto_primalDualOrbit {u₀ : K}
    (ho : IsPrimalDualOrbit P.f P.g (fun _ => 0) P.A P.τ P.σ X Y)
    (h₀ : Y 0 = P.dual (X 0) u₀) (hab : IsFenchelSaddle P.f P.g (fun _ => 0) P.A a b) :
    ∃ x y, IsFenchelSaddle P.f P.g (fun _ => 0) P.A x y ∧
      Tendsto (fun n => (X n, Y n)) atTop (𝓝 (x, y)) := by
  obtain ⟨Z, U, _, _, hu, hy⟩ := (P.isPrimalDualOrbit_iff X Y u₀ 0).mp ⟨ho, h₀⟩
  obtain ⟨x, y, hs, hx, _, _, hd⟩ := hu.tendsto hab
  rw [funext hy]
  exact ⟨x, y, hs, hx.prodMk_nhds hd⟩

end Optimlib.LinearizedADMM
