module

public import Optimlib.Algorithm.ADMMOptimality
public import Optimlib.Algorithm.ADMMSplitting

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace Optimlib.ADMMProblem

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

private theorem subgradient_limit {f : X → EReal} {x v : ℕ → X} {a b : X}
    (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f)
    (hx : Tendsto x atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (hs : ∀ n, v n ∈ convexSubdiff f (x n)) : b ∈ convexSubdiff f a := by
  have he (p q : X) : prox f 1 (p + q) = p ↔ q ∈ convexSubdiff f p := by
    rw [prox_eq_iff hf hc hl one_pos, add_sub_cancel_left, inv_one, one_smul]
  have ht := (isFirmlyNonexpansive_prox hf hc hl one_pos).lipschitz.continuous
  exact (he a b).mp (tendsto_nhds_unique_of_eventuallyEq
    ((ht.tendsto _).comp (hx.add hv)) hx (.of_forall fun n => (he _ _).mpr (hs n)))

variable {Z Y : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Y]
  {P : ADMMProblem X Z Y} {u : ℕ → ADMMState X Z Y} {p q : ADMMState X Z Y}

theorem IsOrbit.isSaddle_of_tendsto_subseq (hu : P.IsOrbit u) (hp : P.IsSaddle p)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : Tendsto (fun n => (u (φ n)).x) atTop (𝓝 q.x))
    (hz : Tendsto (fun n => (u (φ n)).z) atTop (𝓝 q.z))
    (hy : Tendsto (fun n => (u (φ n)).y) atTop (𝓝 q.y)) : P.IsSaddle q := by
  apply isSaddle_iff_kkt.mpr
  have ha := (P.A.continuous_of_finiteDimensional.tendsto _).comp hx
  have hb := (P.B.continuous_of_finiteDimensional.tendsto _).comp hz
  refine ⟨tendsto_nhds_unique ((ha.add hb).sub_const P.b)
    ((hu.tendsto_residual hp).comp hφ.tendsto_atTop), ?_⟩
  choose ψ hψ using fun n => Nat.exists_eq_succ_of_ne_zero
    ((Nat.succ_pos n).trans_le (hφ.id_le _)).ne'
  have hm : StrictMono ψ := by
    intro i j hij
    have h := hφ (Nat.succ_lt_succ hij)
    rwa [hψ i, hψ j, Nat.succ_lt_succ_iff] at h
  rw [← tendsto_add_atTop_iff_nat 1] at hx hz hy
  simp only [hψ] at hx hz hy
  have hu₁ := (P.A.toContinuousLinearMap.adjoint.continuous.tendsto _).comp hy
  have hu₂ := (P.B.toContinuousLinearMap.adjoint.continuous.tendsto _).comp hy
  have hd := (hu.tendsto_dualResidual hp).comp hm.tendsto_atTop
  have hv := hu₁.neg.add hd
  rw [add_zero] at hv
  exact ⟨subgradient_limit P.proper_f P.convex_f P.closed_f hx hv
      (fun n => (hu (ψ n)).x_subgradient),
    subgradient_limit P.proper_g P.convex_g P.closed_g hz hu₂.neg
      (fun n => (hu (ψ n)).z_subgradient)⟩

theorem IsOrbit.tendsto_saddle_of_injective (hu : P.IsOrbit u) (hp : P.IsSaddle p)
    (hA : Function.Injective P.A) (hB : Function.Injective P.B) :
    ∃ q, P.IsSaddle q ∧ Tendsto (fun k => (u k).x) atTop (𝓝 q.x) ∧
      Tendsto (fun k => (u k).z) atTop (𝓝 q.z) ∧ Tendsto (fun k => (u k).y) atTop (𝓝 q.y) := by
  obtain ⟨x, hx⟩ := hu.tendsto_x_of_injective hp hA
  obtain ⟨z, hz⟩ := hu.tendsto_z_of_injective hp hB
  obtain ⟨w, _, _, _, hy⟩ := hu.tendsto_dual hp
  refine ⟨⟨x, z, prox P.dualG P.ρ w⟩, ?_, hx, hz, hy⟩
  exact hu.isSaddle_of_tendsto_subseq hp strictMono_id hx hz hy

end Optimlib.ADMMProblem
