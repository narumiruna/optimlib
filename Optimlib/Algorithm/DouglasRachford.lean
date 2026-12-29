/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Averaged
public import Optimlib.Variational.MaximalMonotone
import Mathlib.Tactic.Module

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {J K : H → H} {t : ℝ} {A B : H → Set H} {p : H}

theorem isFirmlyNonexpansive_coneProjection [CompleteSpace H] (C : ProperCone ℝ H) :
    IsFirmlyNonexpansive (coneProjection C) := by
  intro x y
  rw [real_inner_comm]
  exact coneProjection_norm_sub_sq_le_inner C x y

theorem douglasRachford_eq_average (J K : H → H) (z : H) :
    douglasRachford J K z = (1 - 1 / 2 : ℝ) • z +
      (1 / 2 : ℝ) • reflectedResolvent K (reflectedResolvent J z) := by
  unfold douglasRachford reflectedResolvent
  module

theorem isAveraged_douglasRachford (hJ : IsFirmlyNonexpansive J)
    (hK : IsFirmlyNonexpansive K) : IsAveraged (1 / 2) (douglasRachford J K) := by
  refine ⟨by norm_num, by norm_num, reflectedResolvent K ∘ reflectedResolvent J, ?_,
    douglasRachford_eq_average J K⟩
  have h := (isFirmlyNonexpansive_iff_reflection.mp hK).comp
    (isFirmlyNonexpansive_iff_reflection.mp hJ)
  rw [one_mul] at h
  exact h

theorem douglasRachford_residual_sq_le (hJ : IsFirmlyNonexpansive J)
    (hK : IsFirmlyNonexpansive K) (hp : douglasRachford J K p = p) (z : H) (k : ℕ) :
    let w := (douglasRachford J K)^[k] z
    (↑k + 1 : ℝ) * ‖K (reflectedResolvent J w) - J w‖ ^ 2 ≤ ‖z - p‖ ^ 2 := by
  have hk := (isAveraged_douglasRachford hJ hK).last_increment_sq_le hp z (Nat.succ_pos k)
  rw [Function.iterate_succ_apply', Nat.succ_sub_one, Nat.cast_succ,
      douglasRachford, add_sub_cancel_left] at hk
  convert hk using 1
  ring

variable [FiniteDimensional ℝ H] {f g : H → EReal}

theorem isFirmlyNonexpansive_prox (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) : IsFirmlyNonexpansive (prox f t) := by
  intro x y
  rw [real_inner_comm]
  exact prox_norm_sub_sq_le_inner hf hc hl ht x y

theorem exists_tendsto_douglasRachford (hJ : IsFirmlyNonexpansive J)
    (hK : IsFirmlyNonexpansive K) (hp : douglasRachford J K p = p) (z : H) :
    ∃ q, douglasRachford J K q = q ∧
      Tendsto (fun n => (douglasRachford J K)^[n] z) atTop (𝓝 q) ∧
      Tendsto (fun n => J ((douglasRachford J K)^[n] z)) atTop (𝓝 (J q)) := by
  obtain ⟨q, hq, h⟩ := (isAveraged_douglasRachford hJ hK).exists_tendsto_iterate hp z
  exact ⟨q, hq, h, hJ.lipschitz.continuous.continuousAt.tendsto.comp h⟩

theorem douglasRachford_tendsto_of_zero_mem_add (ht : 0 < t)
    (hJ : IsFirmlyNonexpansive J) (hK : IsFirmlyNonexpansive K)
    (hA : ∀ z, resolvent A t z = {J z}) (hB : ∀ z, resolvent B t z = {K z})
    (hp : 0 ∈ A p + B p) (z : H) :
    ∃ q, douglasRachford J K q = q ∧ 0 ∈ A (J q) + B (J q) ∧
      Tendsto (fun n => (douglasRachford J K)^[n] z) atTop (𝓝 q) ∧
      Tendsto (fun n => J ((douglasRachford J K)^[n] z)) atTop (𝓝 (J q)) := by
  have he := zero_mem_add_iff_exists_douglasRachford_fixedPoint ht hA hB
  obtain ⟨w, hw, _⟩ := (he p).mp hp
  obtain ⟨q, hq, htq⟩ := exists_tendsto_douglasRachford hJ hK hw z
  exact ⟨q, hq, (he _).mpr ⟨q, hq, rfl⟩, htq⟩

theorem IsMaximalMonotoneGraph.douglasRachford_tendsto (hA : IsMaximalMonotoneGraph A)
    (hB : IsMaximalMonotoneGraph B) (ht : 0 < t) (hp : 0 ∈ A p + B p) (z : H) :
    let J := hA.resolventMap ht
    let T := douglasRachford J (hB.resolventMap ht)
    ∃ q, T q = q ∧ 0 ∈ A (J q) + B (J q) ∧
      Tendsto (fun n => T^[n] z) atTop (𝓝 q) ∧
      Tendsto (fun n => J (T^[n] z)) atTop (𝓝 (J q)) :=
  douglasRachford_tendsto_of_zero_mem_add ht
    (hA.isFirmlyNonexpansive_resolventMap ht) (hB.isFirmlyNonexpansive_resolventMap ht)
    (hA.resolvent_eq_singleton ht) (hB.resolvent_eq_singleton ht) hp z

theorem douglasRachford_prox_tendsto (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hlf : LowerSemicontinuous f) (hlg : LowerSemicontinuous g) (ht : 0 < t)
    (hp : 0 ∈ convexSubdiff f p + convexSubdiff g p) (z : H) :
    let T := douglasRachford (prox f t) (prox g t)
    ∃ q, T q = q ∧ IsMinOn (f + g) Set.univ (prox f t q) ∧
      Tendsto (fun n => T^[n] z) atTop (𝓝 q) ∧
      Tendsto (fun n => prox f t (T^[n] z)) atTop (𝓝 (prox f t q)) := by
  obtain ⟨q, hq, _, he⟩ := douglasRachford_tendsto_of_zero_mem_add ht
    (isFirmlyNonexpansive_prox hf hcf hlf ht) (isFirmlyNonexpansive_prox hg hcg hlg ht)
    (resolvent_convexSubdiff hf hcf hlf ht) (resolvent_convexSubdiff hg hcg hlg ht) hp z
  exact ⟨q, hq, isMinOn_add_of_douglasRachford_fixedPoint hf hg hcf hcg hlf hlg ht hq, he⟩

theorem douglasRachford_prox_tendsto_of_isMinOn (hf : IsProperFunction f)
    (hg : IsProperFunction g) (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hlf : LowerSemicontinuous f) (hlg : LowerSemicontinuous g) (ht : 0 < t)
    (hcq : ∃ a ∈ effectiveDomain f, a ∈ effectiveDomain g ∧ ContinuousAt g a)
    (hp : IsMinOn (f + g) Set.univ p) (z : H) :
    ∃ x, IsMinOn (f + g) Set.univ x ∧ Tendsto
      (fun n => prox f t ((douglasRachford (prox f t) (prox g t))^[n] z)) atTop (𝓝 x) := by
  have hw := (isMinOn_add_iff_exists_douglasRachford_fixedPoint hf hg hcf hcg hlf hlg ht hcq p).mp hp
  have hs := (zero_mem_add_iff_exists_douglasRachford_fixedPoint ht
    (resolvent_convexSubdiff hf hcf hlf ht) (resolvent_convexSubdiff hg hcg hlg ht) p).mpr hw
  obtain ⟨q, _, hm, _, hl⟩ := douglasRachford_prox_tendsto hf hg hcf hcg hlf hlg ht hs z
  exact ⟨_, hm, hl⟩

end Optimlib
