module

public import Optimlib.Algorithm.AcceleratedGradient
public import Optimlib.Algorithm.ProximalErrorBound

@[expose] public section

set_option autoImplicit false

open Metric Set
open scoped NNReal

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

noncomputable def fistaRestartStep (f : H → ℝ) (g : H → EReal) (t : ℝ) (m : ℕ) (x : H) : H :=
  let z := acceleratedProximalGradient f g t x m
  if compositeObjective f g z ≤ compositeObjective f g x then z else x

noncomputable def restartedFISTA (f : H → ℝ) (g : H → EReal) (t : ℝ) (m : ℕ) (x : H) : ℕ → H :=
  fun k => (fistaRestartStep f g t m)^[k] x

variable {f : H → ℝ} {g : H → EReal} {t α c : ℝ} {m : ℕ} {x p : H} {L : ℝ≥0}

theorem restartedFISTA_succ (k : ℕ) :
    restartedFISTA f g t m x (k + 1) = fistaRestartStep f g t m (restartedFISTA f g t m x k) :=
  Function.iterate_succ_apply' _ _ _

variable (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
  (hlip : LipschitzWith L (gradient f)) (hg : IsProperFunction g)
  (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
  (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)

include hg hgc hgl ht

theorem fista_block_objective_le_iff (hm : 0 < m) (hx : x ∈ effectiveDomain g) :
    compositeObjective f g (acceleratedProximalGradient f g t x m) ≤ compositeObjective f g x ↔
      compositeValue f g (acceleratedProximalGradient f g t x m) ≤ compositeValue f g x := by
  rw [compositeObjective_eq_coe_compositeValue hg
    (acceleratedProximalGradient_mem hg hgc hgl ht (acceleratedProximalGradient_succ f g t x) hm),
    compositeObjective_eq_coe_compositeValue hg hx, EReal.coe_le_coe_iff]

theorem fistaRestartStep_value (hm : 0 < m) (hx : x ∈ effectiveDomain g) :
    compositeValue f g (fistaRestartStep f g t m x) =
      min (compositeValue f g (acceleratedProximalGradient f g t x m)) (compositeValue f g x) := by
  simp only [fistaRestartStep, fista_block_objective_le_iff hg hgc hgl ht hm hx,
    min_def, apply_ite (compositeValue f g)]

theorem restartedFISTA_mem_compositeSublevel (hm : 0 < m) (hx : x ∈ compositeSublevel f g c)
    (k : ℕ) : restartedFISTA f g t m x k ∈ compositeSublevel f g c := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [restartedFISTA_succ]
    unfold fistaRestartStep
    dsimp only
    split
    · next h => exact ⟨acceleratedProximalGradient_mem hg hgc hgl ht
        (acceleratedProximalGradient_succ f g t _) hm,
        ((fista_block_objective_le_iff hg hgc hgl ht hm ih.1).mp h).trans ih.2⟩
    · exact ih

include hc hd hlip hLt

theorem acceleratedProximalGradient_gap_le_infDist
    (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g)) (hm : 0 < m) (x : H) :
    compositeValue f g (acceleratedProximalGradient f g t x m) - compositeValue f g p ≤
      2 * infDist x (minimizers (compositeValue f g) (effectiveDomain g)) ^ 2 /
        (t * ((m : ℝ) + 1) ^ 2) := by
  obtain ⟨y, hy, he⟩ := exists_nearest_composite_minimizer hd.continuous hg hgl ⟨p, hp⟩ x
  rw [he, dist_eq_norm, ← eq_of_mem_minimizers hy hp]
  exact acceleratedProximalGradient_gap_le hc hd hlip hg hgc hgl ht hLt hy
    (acceleratedProximalGradient_succ f g t x) hm

theorem HasCompositeQuadraticGrowth.fista_block_gap_le
    (hq : HasCompositeQuadraticGrowth f g p α c) (hα : 0 < α) (hm : 0 < m)
    (hx : x ∈ compositeSublevel f g c) :
    compositeValue f g (acceleratedProximalGradient f g t x m) - compositeValue f g p ≤
      4 / (α * t * ((m : ℝ) + 1) ^ 2) * (compositeValue f g x - compositeValue f g p) := by
  refine (acceleratedProximalGradient_gap_le_infDist hc hd hlip hg hgc hgl ht hLt hq.1 hm x).trans ?_
  field_simp
  linarith only [hq.2 x hx]

theorem HasCompositeQuadraticGrowth.restartedFISTA_gap_le
    (hq : HasCompositeQuadraticGrowth f g p α c) (hα : 0 < α) (hm : 0 < m)
    (hx : x ∈ compositeSublevel f g c) (k : ℕ) :
    compositeValue f g (restartedFISTA f g t m x k) - compositeValue f g p ≤
      (4 / (α * t * ((m : ℝ) + 1) ^ 2)) ^ k * (compositeValue f g x - compositeValue f g p) := by
  refine le_geom (u := fun i => compositeValue f g (restartedFISTA f g t m x i) -
    compositeValue f g p) (by positivity) k ?_
  intro i _
  have hi := restartedFISTA_mem_compositeSublevel hg hgc hgl ht hm hx i
  rw [restartedFISTA_succ, fistaRestartStep_value hg hgc hgl ht hm hi.1]
  exact (sub_le_sub_right (min_le_left _ _) _).trans
    (hq.fista_block_gap_le hc hd hlip hg hgc hgl ht hLt hα hm hi)

theorem HasCompositeQuadraticGrowth.restartedFISTA_half
    (hq : HasCompositeQuadraticGrowth f g p α c) (hα : 0 < α) (hm : 0 < m)
    (hlen : 8 ≤ α * t * ((m : ℝ) + 1) ^ 2) (hx : x ∈ compositeSublevel f g c) (k : ℕ) :
    compositeValue f g (restartedFISTA f g t m x k) - compositeValue f g p ≤
      (1 / 2) ^ k * (compositeValue f g x - compositeValue f g p) := by
  refine (hq.restartedFISTA_gap_le hc hd hlip hg hgc hgl ht hLt hα hm hx k).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ k)
      (sub_nonneg.mpr (hq.1.2 hx.1)))
  rw [div_le_iff₀ (by positivity)]
  linarith only [hlen]

theorem fista_fixed_restart_gap_le (hq : ∀ c, HasCompositeQuadraticGrowth f g p α c)
    (hα : 0 < α) (hm : 0 < m) {u : ℕ → H} (hx : u 0 ∈ effectiveDomain g)
    (hstep : ∀ i, u (i + 1) = acceleratedProximalGradient f g t (u i) m) (k : ℕ) :
    compositeValue f g (u k) - compositeValue f g p ≤
      (4 / (α * t * ((m : ℝ) + 1) ^ 2)) ^ k * (compositeValue f g (u 0) - compositeValue f g p) := by
  refine le_geom (u := fun i => compositeValue f g (u i) - compositeValue f g p) (by positivity) k ?_
  intro i _
  rw [hstep]
  refine (hq (compositeValue f g (u i))).fista_block_gap_le hc hd hlip hg hgc hgl ht hLt hα hm
    ⟨?_, le_rfl⟩
  cases i with
  | zero => exact hx
  | succ j =>
    rw [hstep]
    exact acceleratedProximalGradient_mem hg hgc hgl ht (acceleratedProximalGradient_succ f g t _) hm

end Optimlib
