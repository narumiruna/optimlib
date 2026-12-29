/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Public checks for mixed linear error bounds
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.Hoffman

open Mixed

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Line" => EuclideanSpace ℝ Unit
local notation "EmptyRows" => EuclideanSpace ℝ Empty

/-- The negative entry drops out. Two positive entries use the Euclidean norm,
not the sup norm. -/
theorem clipped_euclidean :
    let v : Plane := !₂[-2, 3]
    ‖v‖ = Real.sqrt 13 ∧ ‖v⁺‖ = 3 ∧ ‖(!₂[3, 4] : Plane)⁺‖ = 5 := by
  intro v
  refine ⟨by norm_num [v, EuclideanSpace.norm_eq, Fin.sum_univ_two], ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    norm_num [norm_posPart_sq, v, Fin.sum_univ_two]
  · apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    norm_num [norm_posPart_sq, Fin.sum_univ_two]

/-- Sign reversal is not an allowed scale for the positive part. -/
theorem negative_scale_fails :
    let v : Plane := !₂[-2, 3]
    ((-1 : ℝ) • v)⁺ ≠ (-1 : ℝ) • v⁺ := by
  intro v h
  have he := congrArg (fun z : Plane => z 0) h
  change max ((-1 : ℝ) * -2) 0 = -1 * max (-2) 0 at he
  norm_num at he

private noncomputable def scalar (t : ℝ) : Line := WithLp.toLp 2 fun _ => t

private noncomputable def B : Plane →L[ℝ] Line :=
  -(EuclideanSpace.proj 0).smulRight (scalar 1)

private noncomputable def A : Plane →L[ℝ] Line :=
  ((EuclideanSpace.proj 0 + EuclideanSpace.proj 1) : Plane →L[ℝ] ℝ).smulRight (scalar 1)

/-- Translate both the lower bound and the affine line. -/
theorem mixed_mem (x : Plane) (s t : ℝ) :
    x ∈ polyhedron B (scalar s) A (scalar t) ↔ -x 0 ≤ s ∧ x 0 + x 1 = t := by
  change (∀ i, B x i ≤ scalar s i) ∧ A x = scalar t ↔ _
  simp [B, A, scalar, PiLp.ext_iff]

/-- For `x₁ ≥ 0, x₁+x₂ = 1`, the endpoint is nearest to `(-1,3)`. -/
theorem mixed_nearest :
    (!₂[0, 1] : Plane) ∈ minimizers (halfSquaredDist !₂[-1, 3])
      (polyhedron B (scalar 0) A (scalar 1)) := by
  rw [mem_minimizers_halfSquaredDist_iff convex_polyhedron, mixed_mem]
  refine ⟨by norm_num, fun w hw => ?_⟩
  obtain ⟨hi, he⟩ := (mixed_mem _ _ _).mp hw
  norm_num [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]
  linarith

/-- The nearest distance is strictly larger than the sum of block violations. -/
theorem mixed_distance :
    let x : Plane := !₂[-1, 3]
    Metric.infDist x (polyhedron B (scalar 0) A (scalar 1)) = Real.sqrt 5 ∧
      violation B (scalar 0) A (scalar 1) x = 2 := by
  intro x
  constructor
  · let p : Plane := !₂[0, 1]
    have hp : dist x p = Real.sqrt 5 := by
      norm_num [x, p, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    rw [← hp]
    refine (Metric.infDist_le_dist_of_mem mixed_nearest.1).antisymm
      ((Metric.le_infDist ⟨p, mixed_nearest.1⟩).mpr ?_)
    intro y hy
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev x p, norm_sub_rev x y,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← div_le_div_iff_of_pos_right (two_pos : (0 : ℝ) < 2)]
    exact mixed_nearest.2 hy
  · norm_num [x, violation, B, A, scalar, EuclideanSpace.norm_eq, posPart_apply]

/-- A unit coefficient fails even for a consistent two-row system. -/
theorem no_unit_hoffman :
    let x : Plane := !₂[-1, 3]
    ¬ ∃ p ∈ polyhedron B (scalar 0) A (scalar 1),
      ‖x - p‖ ≤ 1 * violation B (scalar 0) A (scalar 1) x := by
  intro x h
  have hle := infDist_le_of_hoffman h
  rw [mixed_distance.1, mixed_distance.2, one_mul, Real.sqrt_le_iff] at hle
  norm_num at hle

/-- On this unbounded ray, both bounds apply with no strict-feasibility hypothesis. -/
theorem two_sided_bound :
    let S := polyhedron B (scalar 0) A (scalar 1)
    ∃ H : ℝ, 1 < H ∧ ∀ x, Metric.infDist x S ≤ H * violation B (scalar 0) A (scalar 1) x ∧
      violation B (scalar 0) A (scalar 1) x ≤ (‖B‖ + ‖A‖) * Metric.infDist x S := by
  intro S
  have hne : S.Nonempty := ⟨_, mixed_nearest.1⟩
  obtain ⟨H, _, h⟩ := exists_hoffman_infDist B A
  refine ⟨H, ?_, fun x => ⟨h _ _ hne x, violation_le_infDist hne x⟩⟩
  have hle := h _ _ hne !₂[-1, 3]
  rw [mixed_distance.1, mixed_distance.2] at hle
  have hlt : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

/-- Changing both right-hand sides at once still uses a single constant. -/
theorem shifted_ray :
    ∃ H : ℝ, 0 < H ∧ ∀ s t : ℝ, ∃ p : Plane, s ≤ p 0 ∧ p 0 + p 1 = t ∧
      ‖(!₂[0, 1] : Plane) - p‖ ≤ H * (|s| + |1 - t|) := by
  obtain ⟨H, hH, h⟩ := exists_hoffman_rhs B A
  refine ⟨H, hH, fun s t => ?_⟩
  have hne : (polyhedron B (scalar (-s)) A (scalar t)).Nonempty :=
    ⟨!₂[s, t - s], (mixed_mem _ _ _).mpr (by simp)⟩
  obtain ⟨p, hp, hle⟩ := h _ _ _ _ hne _ mixed_nearest.1
  obtain ⟨hi, he⟩ := (mixed_mem _ _ _).mp hp
  refine ⟨p, neg_le_neg_iff.mp hi, he, ?_⟩
  simpa [scalar, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using hle

private noncomputable def opposite : ℝ →L[ℝ] Plane :=
  ContinuousLinearMap.toSpanSingleton ℝ !₂[1, -1]

private noncomputable def noEq : ℝ →L[ℝ] EmptyRows := 0

/-- `[0,1]` at zero: the omitted upper row allows a small positive step,
but not an arbitrary step. Outside the polar the masked residual can vanish. -/
theorem active_step :
    let d : Plane := !₂[1, 0]
    let I := {i | opposite 0 i = d i}
    activeViolation opposite noEq I 1 = 0 ∧
      (1 : ℝ) ∉ conePolar (activeDirections opposite noEq I) ∧
      (∃ t : ℝ, 0 < t ∧ t ∈ polyhedron opposite d noEq 0) ∧
      (2 : ℝ) ∉ polyhedron opposite d noEq 0 := by
  intro d I
  have h0 : (0 : ℝ) ∈ polyhedron opposite d noEq 0 := by
    refine ⟨fun i => ?_, map_zero _⟩
    fin_cases i <;> norm_num [d]
  have hu : (1 : ℝ) ∈ activeDirections opposite noEq I := by
    refine ⟨rfl, ?_⟩
    intro i hi
    fin_cases i
    · norm_num [I, d] at hi
    · norm_num [opposite, ContinuousLinearMap.toSpanSingleton_apply]
  have he := activeViolation_eq_zero_iff.mpr hu
  refine ⟨he, fun hp => (activeViolation_pos hp one_ne_zero).ne' he, ?_, ?_⟩
  · simpa using exists_step_mem_polyhedron h0 hu
  · intro h
    have hh := h.1 0
    norm_num [opposite, d, ContinuousLinearMap.toSpanSingleton_apply] at hh

/-- Opposite rows impose the single equality `x = t`, with exact residual. -/
theorem opposite_rows (t x : ℝ) :
    polyhedron opposite !₂[t, -t] noEq 0 = {t} ∧
      violation opposite !₂[t, -t] noEq 0 x = |x - t| := by
  constructor
  · ext p
    change ((∀ i, opposite p i ≤ (!₂[t, -t] : Plane) i) ∧ noEq p = 0) ↔ p = t
    simp [Fin.forall_fin_two, opposite, ContinuousLinearMap.toSpanSingleton_apply, noEq,
      le_antisymm_iff]
  · rw [show noEq = 0 from rfl, violation_zero_eq]
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [norm_posPart_sq, sq_abs]
    simp only [Fin.sum_univ_two, opposite, ContinuousLinearMap.toSpanSingleton_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change max (x * 1 - t) 0 ^ 2 + max (x * -1 - -t) 0 ^ 2 = (x - t) ^ 2
    rcases le_total t x with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring

/-- Repeating the inequality does change the Euclidean residual. It does
not obstruct the existence of a uniform feasible witness. -/
theorem repeated_rows :
    let C := ContinuousLinearMap.toSpanSingleton ℝ (!₂[1, 1] : Plane)
    violation C 0 noEq 0 1 = Real.sqrt 2 ∧
      ∃ H : ℝ, 0 < H ∧ ∀ t x : ℝ, ∃ p ≤ t,
        ‖x - p‖ ≤ H * violation C !₂[t, t] noEq 0 x := by
  intro C
  constructor
  · norm_num [violation, C, ContinuousLinearMap.toSpanSingleton_apply, EuclideanSpace.norm_eq,
      posPart_apply, Fin.sum_univ_two, noEq]
  · obtain ⟨H, hH, h⟩ := exists_hoffman C noEq
    refine ⟨H, hH, fun t x => ?_⟩
    have ht : t ∈ polyhedron C !₂[t, t] noEq 0 := by
      refine ⟨fun i => ?_, rfl⟩
      fin_cases i <;> simp [C, ContinuousLinearMap.toSpanSingleton_apply]
    obtain ⟨p, hp, hle⟩ := h _ _ ⟨t, ht⟩ x
    exact ⟨p, by simpa [C, ContinuousLinearMap.toSpanSingleton_apply] using hp.1 0, hle⟩

/-- No constraints: the witness must coincide with the trial point. -/
theorem empty_rows (x : ℝ) :
    ∃ p ∈ polyhedron noEq 0 noEq 0, x = p ∧ violation noEq 0 noEq 0 x = 0 := by
  have hx : x ∈ polyhedron noEq 0 noEq 0 := ⟨le_rfl, rfl⟩
  obtain ⟨_, _, h⟩ := exists_hoffman noEq noEq
  obtain ⟨p, hp, hle⟩ := h _ _ ⟨x, hx⟩ x
  have he := violation_eq_zero_iff.mpr hx
  rw [he, mul_zero] at hle
  exact ⟨p, hp, sub_eq_zero.mp (norm_eq_zero.mp (hle.antisymm (norm_nonneg _))), he⟩

/-- Nonempty row types, zero maps and a zero-dimensional domain. -/
theorem zero_dimension :
    let C : EmptyRows →L[ℝ] Line := 0
    ∃ H : ℝ, 0 < H ∧ ∀ x, ∃ p ∈ polyhedron C 0 C 0,
      ‖x - p‖ ≤ H * violation C 0 C 0 x := by
  intro C
  obtain ⟨H, hH, h⟩ := exists_hoffman C C
  exact ⟨H, hH, h _ _ ⟨0, le_rfl, rfl⟩⟩

/-- A consistent zero row has no effect. The inconsistent row `0 ≤ -1`
has positive violation and no feasible witness for any proposed bound. -/
theorem zero_row (x H : ℝ) :
    let C : ℝ →L[ℝ] Line := 0
    violation C (scalar 1) noEq 0 x = 0 ∧
      violation C (scalar (-1)) noEq 0 x = 1 ∧
      ¬ ∃ p ∈ polyhedron C (scalar (-1)) noEq 0,
        ‖x - p‖ ≤ H * violation C (scalar (-1)) noEq 0 x := by
  intro C
  refine ⟨violation_eq_zero_iff.mpr ⟨fun _ => zero_le_one, rfl⟩, ?_, ?_⟩
  · rw [show noEq = 0 from rfl, violation_zero_eq]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_posPart_sq]
    norm_num [C, scalar]
  · rintro ⟨p, hp, _⟩
    exact (by norm_num : ¬ (0 : ℝ) ≤ -1) (hp.1 ())

/-- The point measurement may ignore a coordinate. The residual measurement
may vanish on a negative vector, since it only sees the positive part. -/
theorem relaxed_measurements :
    let f := fun z : Plane => |z 0|
    let g := fun y : Plane => ‖y⁺‖
    f !₂[0, 1] = 0 ∧ g !₂[-1, 0] = 0 ∧
      ∃ H : ℝ, 0 < H ∧ ∀ d x : Plane, ∃ p ≤ d,
        f (x - p) ≤ H * g (x - d)⁺ := by
  intro f g
  have hg (t : ℝ) (ht : 0 ≤ t) (y : Plane) : g (t • y) = t * g y := by
    simp only [g, posPart_smul ht, norm_smul_of_nonneg ht]
  have hf (t : ℝ) (ht : 0 ≤ t) (z : Plane) : f (t • z) = t * f z := by
    simp only [f, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht]
  obtain ⟨H, hH, h⟩ := exists_hoffman_measurement (ContinuousLinearMap.id ℝ Plane) f g
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).abs (fun _ => abs_nonneg _) hf
    continuous_posPart.norm (fun _ => norm_nonneg _) hg
    (fun y hy hne => by simpa [g, posPart_of_nonneg hy] using norm_pos_iff.mpr hne)
  refine ⟨by simp [f], ?_, H, hH, fun d x => h d ⟨d, by simp⟩ x⟩
  exact norm_eq_zero.mpr (posPart_eq_zero.mpr (by intro i; fin_cases i <;> norm_num))

/-- If the measurement misses the positive residual `(1,1)`, the repeated
inequality `x ≤ 0` at `x = 1` has no bounded correction. -/
theorem missed_positive_residual (H : ℝ) :
    let g := fun y : Plane => |y 0 - y 1|
    Continuous g ∧ (∀ y, 0 ≤ g y) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ y, g (t • y) = t * g y) ∧
      ¬ ∃ p : ℝ, p ≤ 0 ∧ ‖(1 : ℝ) - p‖ ≤ H * g (!₂[1, 1] : Plane)⁺ := by
  intro g
  refine ⟨?_, fun _ => abs_nonneg _, ?_, ?_⟩
  · exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).sub
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).abs
  · intro t ht y
    simp only [g, PiLp.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg ht]
  · rintro ⟨p, hp, hle⟩
    norm_num [g, posPart_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - p)] at hle
    linarith

end Optimlib.Examples.Hoffman

#print axioms Optimlib.Mixed.violation
#print axioms Optimlib.Mixed.posPart_apply
#print axioms Optimlib.Mixed.norm_posPart_sq
#print axioms Optimlib.Mixed.norm_posPart_le
#print axioms Optimlib.Mixed.posPart_smul
#print axioms Optimlib.Mixed.violation_nonneg
#print axioms Optimlib.Mixed.continuous_violation
#print axioms Optimlib.Mixed.violation_smul
#print axioms Optimlib.Mixed.violation_zero_eq
#print axioms Optimlib.Mixed.violation_eq_zero_iff
#print axioms Optimlib.Mixed.isClosed_polyhedron
#print axioms Optimlib.Mixed.mask
#print axioms Optimlib.Mixed.mask_smul
#print axioms Optimlib.Mixed.norm_mask_le
#print axioms Optimlib.Mixed.activeDirections
#print axioms Optimlib.Mixed.activeViolation
#print axioms Optimlib.Mixed.activeViolation_smul
#print axioms Optimlib.Mixed.activeViolation_eq_zero_iff
#print axioms Optimlib.Mixed.activeViolation_pos
#print axioms Optimlib.Mixed.exists_active_bound
#print axioms Optimlib.Mixed.exists_step_mem_polyhedron
#print axioms Optimlib.Mixed.sub_mem_polar_activeDirections
#print axioms Optimlib.Mixed.activeViolation_sub_le
#print axioms Optimlib.Mixed.exists_hoffman
#print axioms Optimlib.Mixed.infDist_le_of_hoffman
#print axioms Optimlib.Mixed.exists_hoffman_infDist
#print axioms Optimlib.Mixed.violation_le_infDist
#print axioms Optimlib.Mixed.hoffman_rhs
#print axioms Optimlib.Mixed.exists_hoffman_rhs
#print axioms Optimlib.Mixed.exists_hoffman_measurement

#print axioms Optimlib.Examples.Hoffman.clipped_euclidean
#print axioms Optimlib.Examples.Hoffman.negative_scale_fails
#print axioms Optimlib.Examples.Hoffman.mixed_mem
#print axioms Optimlib.Examples.Hoffman.mixed_nearest
#print axioms Optimlib.Examples.Hoffman.mixed_distance
#print axioms Optimlib.Examples.Hoffman.no_unit_hoffman
#print axioms Optimlib.Examples.Hoffman.two_sided_bound
#print axioms Optimlib.Examples.Hoffman.shifted_ray
#print axioms Optimlib.Examples.Hoffman.active_step
#print axioms Optimlib.Examples.Hoffman.opposite_rows
#print axioms Optimlib.Examples.Hoffman.repeated_rows
#print axioms Optimlib.Examples.Hoffman.empty_rows
#print axioms Optimlib.Examples.Hoffman.zero_dimension
#print axioms Optimlib.Examples.Hoffman.zero_row
#print axioms Optimlib.Examples.Hoffman.relaxed_measurements
#print axioms Optimlib.Examples.Hoffman.missed_positive_residual
