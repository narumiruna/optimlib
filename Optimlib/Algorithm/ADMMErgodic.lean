module

public import Optimlib.Algorithm.ADMM
public import Optimlib.Algorithm.Subgradient

@[expose] public section

set_option autoImplicit false

open Finset
open scoped RealInnerProductSpace

namespace Optimlib

variable {X Z Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {N : ℕ}

noncomputable def ADMMState.average (u : ℕ → ADMMState X Z Y) (N : ℕ) : ADMMState X Z Y :=
  ⟨iterateAverage (fun i => (u (i + 1)).x) N, iterateAverage (fun i => (u (i + 1)).z) N,
    iterateAverage (fun i => (u (i + 1)).y) N⟩

namespace ADMMProblem

open ADMMState

private theorem average_jensen {f : X → EReal} {x : ℕ → X} (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hN : 0 < N) (hx : ∀ i, x i ∈ effectiveDomain f) :
    iterateAverage x N ∈ effectiveDomain f ∧
      N * (f (iterateAverage x N)).toReal ≤ ∑ i ∈ range N, (f (x i)).toReal := by
  have h := (convex_realEpigraph_iff_on_domain hf).mp hc
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hw : ∑ _i ∈ range N, (N : ℝ)⁻¹ = 1 := by simp [nsmul_eq_mul, hn.ne']
  have hm (i : ℕ) (_ : i ∈ range N) := hx i
  constructor
  · simpa only [iterateAverage, ← Finset.smul_sum] using
      h.1.sum_mem (z := x) (fun _ _ => inv_nonneg.mpr hn.le) hw hm
  · rw [← le_inv_mul_iff₀ hn]
    simpa only [iterateAverage, ← Finset.smul_sum, smul_eq_mul, mul_sum] using
      h.map_sum_le (p := x) (fun _ _ => inv_nonneg.mpr hn.le) hw hm

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Y]
  {P : ADMMProblem X Z Y} {p : ADMMState X Z Y} {u : ℕ → ADMMState X Z Y}

theorem IsOrbit.average_mem_and_value_le (hu : P.IsOrbit u) (hN : 0 < N) :
    (average u N).x ∈ effectiveDomain P.f ∧ (average u N).z ∈ effectiveDomain P.g ∧
      N * P.value (average u N) ≤ ∑ i ∈ range N, P.value (u (i + 1)) := by
  obtain ⟨hx, hf⟩ := average_jensen (x := fun i => (u (i + 1)).x)
    P.proper_f P.convex_f hN (fun i => (hu i).x_optimality.1)
  obtain ⟨hz, hg⟩ := average_jensen (x := fun i => (u (i + 1)).z)
    P.proper_g P.convex_g hN (fun i => (hu i).z_optimality.1)
  refine ⟨hx, hz, ?_⟩
  unfold value
  rw [mul_add, sum_add_distrib]
  exact add_le_add hf hg

private theorem smul_residual_average_eq_sum (P : ADMMProblem X Z Y) (u : ℕ → ADMMState X Z Y)
    (hN : 0 < N) :
    (N : ℝ) • P.residual (average u N) = ∑ i ∈ range N, P.residual (u (i + 1)) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp only [residual, average, iterateAverage, map_smul, map_sum, smul_sub, smul_add,
    smul_inv_smul₀ hn.ne', sum_sub_distrib, sum_add_distrib, sum_const, card_range,
    ← Nat.cast_smul_eq_nsmul ℝ]

theorem IsOrbit.smul_residual_average (hu : P.IsOrbit u) (hN : 0 < N) :
    (P.ρ * N) • P.residual (average u N) = (u N).y - (u 0).y := by
  rw [mul_smul, smul_residual_average_eq_sum P u hN, Finset.smul_sum,
    ← sum_range_sub (fun i => (u i).y) N]
  exact sum_congr rfl fun i _ => by rw [(hu i).update, add_sub_cancel_left]

theorem IsOrbit.average_gap_le (hu : P.IsOrbit u) (hp : P.IsSaddle p) (hN : 0 < N) :
    0 ≤ P.lagrangianGap p (average u N) ∧
      P.lagrangianGap p (average u N) ≤ P.ρ * P.potential p (u 0) / (2 * N) := by
  obtain ⟨hx, hz, hv⟩ := hu.average_mem_and_value_le hN
  refine ⟨sub_nonneg.mpr (hp.lower _ hx hz), (le_div_iff₀ (by positivity)).mpr ?_⟩
  have hj : N * P.lagrangianGap p (average u N) ≤
      ∑ i ∈ range N, P.lagrangianGap p (u (i + 1)) := by
    unfold lagrangianGap
    rw [mul_sub, mul_add, ← real_inner_smul_right, smul_residual_average_eq_sum P u hN,
      inner_sum, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    exact sub_le_sub (add_le_add hv le_rfl) le_rfl
  have ht := sum_range_le_of_telescope (k := N)
    (e := fun i => 2 * P.lagrangianGap p (u (i + 1)))
    (v := fun i => P.ρ * P.potential p (u i)) (fun i _ => by
      rw [← mul_sub, mul_comm P.ρ, ← div_le_iff₀ P.ρ_pos]
      exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) ((hu i).mixed_decrease hp))
  rw [← mul_sum] at ht
  linarith only [hj, ht, mul_nonneg P.ρ_pos.le (P.potential_nonneg p (u N))]

theorem IsOrbit.average_residual_le (hu : P.IsOrbit u) (hp : P.IsSaddle p) (hN : 0 < N) :
    ‖P.residual (average u N)‖ ≤ 2 * √(P.potential p (u 0)) / N := by
  have hρ := P.ρ_pos
  have ht : Antitone fun i => P.potential p (u i) :=
    antitone_nat_of_succ_le fun i => (hu i).potential_le hp
  have hy (i : ℕ) : ‖(u i).y - p.y‖ ≤ P.ρ * √(P.potential p (u 0)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (P.potential_nonneg _ _), mul_comm, ← div_le_iff₀ (by positivity)]
    exact le_trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (sq_nonneg _)) (ht (Nat.zero_le i))
  have he := congrArg norm (hu.smul_residual_average hN)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at he
  rw [le_div_iff₀ (by positivity), ← mul_le_mul_iff_right₀ hρ]
  have h := norm_sub_le_norm_sub_add_norm_sub (u N).y p.y (u 0).y
  rw [norm_sub_rev p.y] at h
  linarith only [he, h, hy N, hy 0]

theorem IsOrbit.average_value_abs_le (hu : P.IsOrbit u) (hp : P.IsSaddle p) (hN : 0 < N) :
    |P.value (average u N) - P.value p| ≤
      (P.ρ * P.potential p (u 0) / 2 + 2 * ‖p.y‖ * √(P.potential p (u 0))) / N := by
  obtain ⟨h₀, hg⟩ := hu.average_gap_le hp hN
  have hi := (abs_real_inner_le_norm p.y _).trans
    (mul_le_mul_of_nonneg_left (hu.average_residual_le hp hN) (norm_nonneg _))
  rw [show P.value (average u N) - P.value p =
      P.lagrangianGap p (average u N) - ⟪p.y, P.residual (average u N)⟫ by
    unfold lagrangianGap
    ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg h₀]
  exact (add_le_add hg hi).trans_eq (by ring)

end ADMMProblem
end Optimlib
