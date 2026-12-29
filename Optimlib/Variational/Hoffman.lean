/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.Moreau
public import Optimlib.Duality.AffineBound
public import Optimlib.Problem.NearestPoint

/-!
# Hoffman's global error bound

One constant works for every consistent choice of right-hand sides of a fixed mixed
linear system. Project onto the polyhedron, then bound the displacement in the polar
of the homogeneous active system. There are only finitely many active sets.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib.Mixed

variable {X κ τ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [Fintype κ] [Fintype τ]

/-- The inequality residual counts only positive violations. Each block has the
Euclidean norm; the two block norms are added. -/
noncomputable def violation (B : X →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
    (A : X →L[ℝ] EuclideanSpace ℝ τ) (b : EuclideanSpace ℝ τ) (x : X) : ℝ :=
  ‖(B x - d)⁺‖ + ‖A x - b‖

omit [Fintype κ] in
/-- Positive part acts coordinatewise. -/
theorem posPart_apply (v : EuclideanSpace ℝ κ) (i : κ) : v⁺ i = max (v i) 0 := rfl

/-- The squared norm of positive violations is a sum, not a maximum. -/
theorem norm_posPart_sq (v : EuclideanSpace ℝ κ) :
    ‖v⁺‖ ^ 2 = ∑ i, (max (v i) 0) ^ 2 :=
  EuclideanSpace.real_norm_sq_eq _

private theorem norm_posPart_le_of_le {v w : EuclideanSpace ℝ κ} (h : v ≤ w) :
    ‖v⁺‖ ≤ ‖w‖ := by
  apply norm_le_norm_of_abs_le_abs
  rw [abs_of_nonneg (posPart_nonneg v), posPart_def]
  exact sup_le (h.trans (le_abs_self w)) (abs_nonneg w)

/-- Removing negative components does not increase the norm. -/
theorem norm_posPart_le (v : EuclideanSpace ℝ κ) : ‖v⁺‖ ≤ ‖v‖ :=
  norm_posPart_le_of_le le_rfl

omit [Fintype κ] in
/-- Positive scaling commutes with the positive part, including at scale zero. -/
theorem posPart_smul {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ κ) :
    (t • v)⁺ = t • v⁺ := by
  ext i
  simp only [posPart_apply, PiLp.smul_apply, smul_eq_mul, mul_max_of_nonneg _ _ ht, mul_zero]

/-- The violation is nonnegative, whether or not the system is consistent. -/
theorem violation_nonneg (B : X →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
    (A : X →L[ℝ] EuclideanSpace ℝ τ) (b : EuclideanSpace ℝ τ) (x : X) :
    0 ≤ violation B d A b x :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The residual is continuous even as the set of violated rows changes. -/
theorem continuous_violation (B : X →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
    (A : X →L[ℝ] EuclideanSpace ℝ τ) (b : EuclideanSpace ℝ τ) :
    Continuous (violation B d A b) :=
  (continuous_posPart.comp (B.continuous.sub continuous_const)).norm.add
    (A.continuous.sub continuous_const).norm

/-- Simultaneously scaling the point and both right-hand sides scales the violation. -/
theorem violation_smul (B : X →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
    (A : X →L[ℝ] EuclideanSpace ℝ τ) (b : EuclideanSpace ℝ τ) (x : X) {t : ℝ}
    (ht : 0 ≤ t) : violation B (t • d) A (t • b) (t • x) = t * violation B d A b x := by
  rw [violation, violation, map_smul, map_smul, ← smul_sub, ← smul_sub, posPart_smul ht,
    norm_smul_of_nonneg ht, norm_smul_of_nonneg ht, mul_add]

/-- Specialization to inequalities only. -/
@[simp] theorem violation_zero_eq (B : X →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
    (x : X) : violation B d (0 : X →L[ℝ] EuclideanSpace ℝ τ) 0 x = ‖(B x - d)⁺‖ := by
  simp [violation]

variable {B : X →L[ℝ] EuclideanSpace ℝ κ} {d : EuclideanSpace ℝ κ}
  {A : X →L[ℝ] EuclideanSpace ℝ τ} {b : EuclideanSpace ℝ τ} {x p : X}

/-- A point is feasible exactly when its violation is zero. -/
theorem violation_eq_zero_iff : violation B d A b x = 0 ↔ x ∈ polyhedron B d A b := by
  rw [violation, add_eq_zero_iff_of_nonneg_left (norm_nonneg _) (norm_nonneg _),
    norm_eq_zero, norm_eq_zero, posPart_eq_zero, sub_nonpos, sub_eq_zero]
  rfl

/-- The feasible set of a mixed linear system is closed. -/
theorem isClosed_polyhedron : IsClosed (polyhedron B d A b) :=
  (isClosed_le B.continuous continuous_const).inter (isClosed_eq A.continuous continuous_const)

/-! ## Homogeneous systems on selected rows -/

/-- Keep the rows in `I` and replace every other coordinate by zero. -/
noncomputable def mask (I : Set κ) (v : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (I.indicator v.ofLp)

omit [Fintype κ] in
/-- Masking commutes with scalar multiplication. -/
theorem mask_smul (I : Set κ) (t : ℝ) (v : EuclideanSpace ℝ κ) :
    mask I (t • v) = t • mask I v := by
  ext i
  by_cases hi : i ∈ I <;> simp [mask, hi]

/-- Deleting rows cannot increase the Euclidean norm. -/
theorem norm_mask_le (I : Set κ) (v : EuclideanSpace ℝ κ) : ‖mask I v‖ ≤ ‖v‖ := by
  apply norm_le_norm_of_abs_le_abs
  intro i
  change |I.indicator v.ofLp i| ≤ |v i|
  by_cases hi : i ∈ I <;> simp [hi]

omit [Fintype κ] in
private theorem continuous_mask (I : Set κ) : Continuous (mask I) := by
  apply (PiLp.continuous_toLp 2 (fun _ : κ => ℝ)).comp
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ I
  · simpa only [Set.indicator_of_mem hi] using
      (PiLp.continuous_apply 2 (fun _ : κ => ℝ) i)
  · simp only [Set.indicator_of_notMem hi]
    exact continuous_const

/-- Directions that preserve the equalities and do not increase the selected rows. -/
def activeDirections (B : X →L[ℝ] EuclideanSpace ℝ κ)
    (A : X →L[ℝ] EuclideanSpace ℝ τ) (I : Set κ) : Set X :=
  {u | A u = 0 ∧ ∀ i ∈ I, B u i ≤ 0}

/-- Residual of the homogeneous active system, independent of the right-hand sides. -/
noncomputable def activeViolation (B : X →L[ℝ] EuclideanSpace ℝ κ)
    (A : X →L[ℝ] EuclideanSpace ℝ τ) (I : Set κ) (u : X) : ℝ :=
  ‖mask I (B u)⁺‖ + ‖A u‖

/-- Homogeneity holds for every selection of inequality rows. -/
theorem activeViolation_smul (I : Set κ) (u : X) {t : ℝ} (ht : 0 ≤ t) :
    activeViolation B A I (t • u) = t * activeViolation B A I u := by
  rw [activeViolation, activeViolation, map_smul, map_smul, posPart_smul ht, mask_smul,
    norm_smul_of_nonneg ht, norm_smul_of_nonneg ht, mul_add]

/-- Only the selected rows and the equalities must be satisfied. -/
theorem activeViolation_eq_zero_iff {I : Set κ} {u : X} :
    activeViolation B A I u = 0 ↔ u ∈ activeDirections B A I := by
  rw [activeViolation, add_eq_zero_iff_of_nonneg_left (norm_nonneg _) (norm_nonneg _),
    norm_eq_zero, norm_eq_zero]
  constructor
  · rintro ⟨h, he⟩
    refine ⟨he, fun i hi => ?_⟩
    have h' : I.indicator (B u)⁺.ofLp i = 0 := congrArg (fun v : EuclideanSpace ℝ κ => v i) h
    rw [Set.indicator_of_mem hi] at h'
    exact posPart_eq_zero.mp h'
  · rintro ⟨he, h⟩
    refine ⟨?_, he⟩
    ext i
    change I.indicator (B u)⁺.ofLp i = 0
    by_cases hi : i ∈ I
    · rw [Set.indicator_of_mem hi]
      exact posPart_eq_zero.mpr (h i hi)
    · exact Set.indicator_of_notMem hi _

variable [FiniteDimensional ℝ X]

/-- A nonzero vector in the polar cannot satisfy the active system. -/
theorem activeViolation_pos {I : Set κ} {u : X}
    (hu : u ∈ conePolar (activeDirections B A I)) (hne : u ≠ 0) :
    0 < activeViolation B A I u := by
  refine lt_of_le_of_ne (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun h => ?_
  exact hne (real_inner_self_nonpos.mp
    (mem_conePolar.mp hu u (activeViolation_eq_zero_iff.mp h.symm)))

/-- Compactness gives a positive minimum on the unit section of a closed cone.
If the section is empty, the cone has no nonzero elements. -/
private theorem exists_norm_le_mul_on_cone (K : ProperCone ℝ X) (f : X → ℝ)
    (hc : Continuous f) (hn : ∀ u, 0 ≤ f u)
    (hs : ∀ (t : ℝ), 0 ≤ t → ∀ u, f (t • u) = t * f u)
    (hp : ∀ u ∈ K, u ≠ 0 → 0 < f u) :
    ∃ H : ℝ, 0 < H ∧ ∀ u ∈ K, ‖u‖ ≤ H * f u := by
  let S := Metric.sphere (0 : X) 1 ∩ (K : Set X)
  have unit (u : X) (hu : u ∈ K) (h : u ≠ 0) : ‖u‖⁻¹ • u ∈ S := by
    refine ⟨mem_sphere_zero_iff_norm.mpr ?_, K.smul_mem hu (by positivity)⟩
    rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  by_cases hne : S.Nonempty
  · obtain ⟨v, hv, hmin⟩ := ((isCompact_sphere 0 1).inter_right K.isClosed).exists_isMinOn
      hne hc.continuousOn
    have hpos := hp v hv.2 (norm_pos_iff.mp (mem_sphere_zero_iff_norm.mp hv.1 ▸ one_pos))
    refine ⟨(f v)⁻¹, inv_pos.mpr hpos, fun u hu => ?_⟩
    by_cases h : u = 0
    · rw [h, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hpos.le) (hn _)
    have hle : f v ≤ f (‖u‖⁻¹ • u) := hmin (unit u hu h)
    rwa [hs _ (by positivity), le_inv_mul_iff₀ (norm_pos_iff.mpr h), mul_comm,
      ← le_inv_mul_iff₀ hpos] at hle
  · refine ⟨1, one_pos, fun u hu => ?_⟩
    have h : u = 0 := by
      by_contra h
      exact hne ⟨_, unit u hu h⟩
    rw [h, norm_zero, one_mul]
    exact hn _

/-- One bound on the polar works simultaneously for every active set. -/
theorem exists_active_bound (B : X →L[ℝ] EuclideanSpace ℝ κ) (A : X →L[ℝ] EuclideanSpace ℝ τ) :
    ∃ H : ℝ, 0 < H ∧ ∀ I, ∀ u ∈ conePolar (activeDirections B A I),
      ‖u‖ ≤ H * activeViolation B A I u := by
  have hn (I : Set κ) (u : X) : 0 ≤ activeViolation B A I u :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc (I : Set κ) : Continuous (activeViolation B A I) :=
    ((continuous_mask I).comp (continuous_posPart.comp B.continuous)).norm.add A.continuous.norm
  choose H hH hbound using fun I => exists_norm_le_mul_on_cone
    (conePolar (activeDirections B A I)) _ (hc I) (hn I)
    (fun _ ht u => activeViolation_smul I u ht) (fun _ hu => activeViolation_pos hu)
  obtain ⟨J, hmax⟩ := Finite.exists_max H
  exact ⟨H J, hH J, fun I u hu =>
    (hbound I u hu).trans (mul_le_mul_of_nonneg_right (hmax I) (hn I u))⟩

/-! ## Projection and the global estimate -/

omit [FiniteDimensional ℝ X] [Fintype τ] in
/-- Each active direction admits one positive step satisfying *all* rows.
The inactive inequalities hold strictly at the base point. -/
theorem exists_step_mem_polyhedron (hp : p ∈ polyhedron B d A b) {u : X}
    (hu : u ∈ activeDirections B A {i | B p i = d i}) :
    ∃ t : ℝ, 0 < t ∧ p + t • u ∈ polyhedron B d A b := by
  have hrows : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, B p i + t * B u i ≤ d i := by
    refine eventually_all.mpr fun i => ?_
    rcases (hp.1 i).eq_or_lt with hi | hi
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos ht.le (hu.2 i hi))).trans hi.le
    · have hc : Continuous (fun t : ℝ => B p i + t * B u i) :=
        continuous_const.add (continuous_id.mul continuous_const)
      exact hc.continuousWithinAt.tendsto.eventually_le_const (by simpa using hi)
  obtain ⟨t, ht, hi⟩ := (eventually_mem_nhdsWithin.and hrows).exists
  refine ⟨t, ht, ?_, ?_⟩
  · rw [map_add, map_smul]
    exact hi
  · rw [map_add, map_smul, hu.1, smul_zero, add_zero, hp.2]

omit [Fintype τ] in
/-- The displacement from a nearest point pairs nonpositively with each active direction. -/
theorem sub_mem_polar_activeDirections
    (hp : p ∈ minimizers (halfSquaredDist x) (polyhedron B d A b)) :
    x - p ∈ conePolar (activeDirections B A {i | B p i = d i}) := by
  obtain ⟨hp, hmin⟩ := (mem_minimizers_halfSquaredDist_iff convex_polyhedron x p).mp hp
  refine mem_conePolar.mpr fun u hu => ?_
  obtain ⟨t, ht, hfeas⟩ := exists_step_mem_polyhedron hp hu
  have h := hmin _ hfeas
  rwa [add_sub_cancel_left, real_inner_smul_right, mul_nonneg_iff_of_pos_left ht,
    ← neg_sub x p, inner_neg_left, neg_nonneg] at h

omit [FiniteDimensional ℝ X] in
/-- On active rows the displaced homogeneous residual is exact. Dropping the
remaining rows can only decrease its norm. -/
theorem activeViolation_sub_le (hp : p ∈ polyhedron B d A b) (x : X) :
    activeViolation B A {i | B p i = d i} (x - p) ≤ violation B d A b x := by
  let I := {i | B p i = d i}
  have h : mask I (B (x - p))⁺ = mask I (B x - d)⁺ := by
    ext i
    by_cases hi : i ∈ I
    · have he : B p i = d i := hi
      simp [mask, hi, posPart_apply, he]
    · simp [mask, hi]
  rw [activeViolation, h, map_sub, hp.2, violation]
  exact add_le_add_left (norm_mask_le _ _) _

/-- Hoffman's theorem with a feasible witness. The same positive constant works
for all consistent right-hand sides, including lower-dimensional polyhedra. -/
theorem exists_hoffman (B : X →L[ℝ] EuclideanSpace ℝ κ) (A : X →L[ℝ] EuclideanSpace ℝ τ) :
    ∃ H : ℝ, 0 < H ∧ ∀ d b, (polyhedron B d A b).Nonempty → ∀ x,
      ∃ p ∈ polyhedron B d A b, ‖x - p‖ ≤ H * violation B d A b x := by
  obtain ⟨H, hH, hbound⟩ := exists_active_bound B A
  refine ⟨H, hH, fun d b hne x => ?_⟩
  obtain ⟨p, hp, _⟩ := existsUnique_nearestPoint hne isClosed_polyhedron convex_polyhedron x
  exact ⟨p, hp.1, (hbound _ _ (sub_mem_polar_activeDirections hp)).trans
    (mul_le_mul_of_nonneg_left (activeViolation_sub_le hp.1 x) hH.le)⟩

omit [FiniteDimensional ℝ X] in
/-- A witness bounds the distance with the very same constant. -/
theorem infDist_le_of_hoffman {H : ℝ}
    (h : ∃ p ∈ polyhedron B d A b, ‖x - p‖ ≤ H * violation B d A b x) :
    Metric.infDist x (polyhedron B d A b) ≤ H * violation B d A b x := by
  obtain ⟨p, hp, hle⟩ := h
  exact (Metric.infDist_le_dist_of_mem hp).trans (by rwa [dist_eq_norm])

/-- Uniform distance bound on nonempty polyhedra. -/
theorem exists_hoffman_infDist (B : X →L[ℝ] EuclideanSpace ℝ κ) (A : X →L[ℝ] EuclideanSpace ℝ τ) :
    ∃ H : ℝ, 0 < H ∧ ∀ d b, (polyhedron B d A b).Nonempty → ∀ x,
      Metric.infDist x (polyhedron B d A b) ≤ H * violation B d A b x := by
  obtain ⟨H, hH, h⟩ := exists_hoffman B A
  exact ⟨H, hH, fun d b hne x => infDist_le_of_hoffman (h d b hne x)⟩

/-- The operator norms give the converse estimate. -/
theorem violation_le_infDist (hne : (polyhedron B d A b).Nonempty) (x : X) :
    violation B d A b x ≤ (‖B‖ + ‖A‖) * Metric.infDist x (polyhedron B d A b) := by
  obtain ⟨p, hp, he⟩ := isClosed_polyhedron.exists_infDist_eq_dist hne x
  rw [he, dist_eq_norm, add_mul, violation, ← hp.2, ← map_sub]
  refine add_le_add ?_ (A.le_opNorm _)
  refine (norm_posPart_le_of_le (sub_le_sub_left hp.1 _)).trans ?_
  rw [← map_sub]
  exact B.le_opNorm _

omit [FiniteDimensional ℝ X] in
/-- Moving the right-hand sides moves every feasible point by at most the
original Hoffman constant times the sum of the perturbation norms. -/
theorem hoffman_rhs {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ d b, (polyhedron B d A b).Nonempty → ∀ x,
      ∃ p ∈ polyhedron B d A b, ‖x - p‖ ≤ H * violation B d A b x)
    {d' : EuclideanSpace ℝ κ} {b' : EuclideanSpace ℝ τ}
    (hne : (polyhedron B d' A b').Nonempty) (hx : x ∈ polyhedron B d A b) :
    ∃ p ∈ polyhedron B d' A b', ‖x - p‖ ≤ H * (‖d - d'‖ + ‖b - b'‖) := by
  obtain ⟨p, hp, hle⟩ := h d' b' hne x
  refine ⟨p, hp, hle.trans (mul_le_mul_of_nonneg_left ?_ hH)⟩
  rw [violation, hx.2]
  exact add_le_add_left (norm_posPart_le_of_le (sub_le_sub_right hx.1 _)) _

/-- Uniform right-hand-side stability, with no boundedness assumption on either set. -/
theorem exists_hoffman_rhs (B : X →L[ℝ] EuclideanSpace ℝ κ) (A : X →L[ℝ] EuclideanSpace ℝ τ) :
    ∃ H : ℝ, 0 < H ∧ ∀ d b d' b', (polyhedron B d' A b').Nonempty →
      ∀ x ∈ polyhedron B d A b, ∃ p ∈ polyhedron B d' A b',
        ‖x - p‖ ≤ H * (‖d - d'‖ + ‖b - b'‖) := by
  obtain ⟨H, hH, h⟩ := exists_hoffman B A
  exact ⟨H, hH, fun _ _ _ _ hne _ hx => hoffman_rhs hH.le h hne hx⟩

/-! ## Positively homogeneous measurements -/

private theorem exists_le_mul_norm (f : X → ℝ) (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hs : ∀ (t : ℝ), 0 ≤ t → ∀ x, f (t • x) = t * f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, f x ≤ C * ‖x‖ := by
  obtain ⟨C, hC, hmax⟩ : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Metric.sphere (0 : X) 1, f x ≤ C := by
    by_cases h : (Metric.sphere (0 : X) 1).Nonempty
    · obtain ⟨v, _, hv⟩ := (isCompact_sphere 0 1).exists_isMaxOn h hc.continuousOn
      exact ⟨f v + 1, add_pos_of_nonneg_of_pos (hn v) one_pos,
        fun _ hx => (hv hx).trans (le_add_of_nonneg_right zero_le_one)⟩
    · exact ⟨1, one_pos, fun x hx => (h ⟨x, hx⟩).elim⟩
  refine ⟨C, hC, fun x => ?_⟩
  by_cases h : x = 0
  · have h0 := hs 0 le_rfl x
    simpa [h] using h0.le
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : X) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hle := hmax _ hu
  rwa [hs _ (by positivity), inv_mul_le_iff₀ (norm_pos_iff.mpr h), mul_comm] at hle

/-- Hoffman's measurement form for weak inequalities. Unlike the original
hypotheses, strict positivity is needed only for the residual measurement on
nonzero nonnegative vectors. Neither measurement has to be monotone. -/
theorem exists_hoffman_measurement (B : X →L[ℝ] EuclideanSpace ℝ κ) (f : X → ℝ)
    (g : EuclideanSpace ℝ κ → ℝ)
    (hf : Continuous f) (hfn : ∀ x, 0 ≤ f x)
    (hfs : ∀ (t : ℝ), 0 ≤ t → ∀ x, f (t • x) = t * f x)
    (hg : Continuous g) (hgn : ∀ y, 0 ≤ g y)
    (hgs : ∀ (t : ℝ), 0 ≤ t → ∀ y, g (t • y) = t * g y)
    (hgp : ∀ y, 0 ≤ y → y ≠ 0 → 0 < g y) :
    ∃ H : ℝ, 0 < H ∧ ∀ d, {p | B p ≤ d}.Nonempty → ∀ x,
      ∃ p, B p ≤ d ∧ f (x - p) ≤ H * g (B x - d)⁺ := by
  obtain ⟨C, hC, hupper⟩ := exists_le_mul_norm f hf hfn hfs
  obtain ⟨D, hD, hlower⟩ := exists_norm_le_mul_on_cone (nonnegOrthant κ) g hg hgn hgs
    (fun y hy => hgp y ((mem_nonnegOrthant y).mp hy))
  let A : X →L[ℝ] EuclideanSpace ℝ Empty := 0
  obtain ⟨H, hH, h⟩ := exists_hoffman B A
  refine ⟨C * (H * D), by positivity, fun d hne x => ?_⟩
  obtain ⟨z, hz⟩ := hne
  obtain ⟨p, hp, hle⟩ := h d 0 ⟨z, hz, rfl⟩ x
  rw [show A = 0 from rfl, violation_zero_eq] at hle
  refine ⟨p, hp.1, (hupper _).trans ?_⟩
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_left
    (hlower _ ((mem_nonnegOrthant _).mpr (posPart_nonneg (B x - d)))) hH.le)) hC.le

end Optimlib.Mixed
