/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Hoffman (1952), §2: approximate solutions of linear inequalities

[On Approximate Solutions of Systems of Linear Inequalities](https://nvlpubs.nist.gov/nistpubs/jres/049/4/V49.N04.A05.pdf),
p. 263, definition (3) and the Theorem. The proof gives a constant independent of
the right-hand side. Below the source theorem we give our own applications and
counterexamples; we do not estimate the constants from §§3–5 of the paper.
-/

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib.Hoffman1952

variable {X κ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [Fintype κ]

/-- Hoffman's Theorem with both measurements as in (3). The library result
only uses nonnegativity of the point measurement, not its strict positivity. -/
theorem measurement_bound (A : X →L[ℝ] EuclideanSpace ℝ κ) (f : X → ℝ)
    (g : EuclideanSpace ℝ κ → ℝ)
    (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x ∧ (f x = 0 ↔ x = 0))
    (hfs : ∀ (t : ℝ), 0 ≤ t → ∀ x, f (t • x) = t * f x)
    (hg : Continuous g) (hg₀ : ∀ y, 0 ≤ g y ∧ (g y = 0 ↔ y = 0))
    (hgs : ∀ (t : ℝ), 0 ≤ t → ∀ y, g (t • y) = t * g y) :
    ∃ H : ℝ, 0 < H ∧ ∀ b, {p | A p ≤ b}.Nonempty → ∀ x,
      ∃ p, A p ≤ b ∧ f (x - p) ≤ H * g (A x - b)⁺ := by
  refine Mixed.exists_hoffman_measurement A f g hf (fun x => (hf₀ x).1) hfs
    hg (fun y => (hg₀ y).1) hgs ?_
  exact fun y _ hy => lt_of_le_of_ne (hg₀ y).1 fun h => hy ((hg₀ y).2.mp h.symm)

private theorem norm_bound (A : X →L[ℝ] EuclideanSpace ℝ κ) :
    ∃ H : ℝ, 0 < H ∧ ∀ b, {p | A p ≤ b}.Nonempty → ∀ x,
      ∃ p, A p ≤ b ∧ ‖x - p‖ ≤ H * ‖(A x - b)⁺‖ :=
  measurement_bound A (‖·‖) (‖·‖)
    continuous_norm (fun x => ⟨norm_nonneg x, norm_eq_zero⟩)
    (fun _ ht => norm_smul_of_nonneg ht)
    continuous_norm (fun y => ⟨norm_nonneg y, norm_eq_zero⟩)
    (fun _ ht => norm_smul_of_nonneg ht)

omit [FiniteDimensional ℝ X] in
private theorem exists_level {a : X} (ha : a ≠ 0) (t : ℝ) : ∃ x, ⟪a, x⟫ = t :=
  ⟨(t / ⟪a, a⟫) • a, by
    rw [real_inner_smul_right, div_mul_cancel₀ _ (real_inner_self_pos.mpr ha).ne']⟩

/-- Translate a halfspace by any amount while keeping its normal fixed. -/
theorem translated_halfspace {a : X} (ha : a ≠ 0) :
    ∃ H : ℝ, 0 < H ∧ ∀ (t : ℝ) (x : X),
      ∃ p, ⟪a, p⟫ ≤ t ∧ ‖x - p‖ ≤ H * max (⟪a, x⟫ - t) 0 := by
  let row := fun r : ℝ => (WithLp.toLp 2 (fun _ : Unit => r) : EuclideanSpace ℝ Unit)
  let A := (innerSL ℝ a).smulRight (row 1)
  have hA (x : X) (i : Unit) : A x i = ⟪a, x⟫ := by
    change ⟪a, x⟫ * 1 = _
    rw [mul_one]
  obtain ⟨H, hH, h⟩ := norm_bound A
  refine ⟨H, hH, fun t x => ?_⟩
  obtain ⟨z, hz⟩ := exists_level ha t
  have hne : {p | A p ≤ row t}.Nonempty :=
    ⟨z, fun i => ((hA z i).trans hz).le⟩
  obtain ⟨p, hp, hle⟩ := h _ hne x
  refine ⟨p, (hA p ()).symm.le.trans (hp ()), ?_⟩
  simpa [EuclideanSpace.norm_eq, Mixed.posPart_apply, hA, row, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (le_max_right _ (0 : ℝ))] using hle

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The parallel rows `a` and `2a` allow independent shifts. Either row
can bind, and both bind when `t = 2s`. -/
theorem parallel_halfspaces {a : X} (ha : a ≠ 0) :
    ∃ H : ℝ, 0 < H ∧ ∀ (s t : ℝ) (x : X),
      ∃ p, ⟪a, p⟫ ≤ s ∧ 2 * ⟪a, p⟫ ≤ t ∧
        ‖x - p‖ ≤ H * Real.sqrt (max (⟪a, x⟫ - s) 0 ^ 2 +
          max (2 * ⟪a, x⟫ - t) 0 ^ 2) := by
  let A := (innerSL ℝ a).smulRight (!₂[1, 2] : Plane)
  have h₀ (x : X) : A x 0 = ⟪a, x⟫ := mul_one _
  have h₁ (x : X) : A x 1 = 2 * ⟪a, x⟫ := mul_comm _ _
  obtain ⟨H, hH, h⟩ := norm_bound A
  refine ⟨H, hH, fun s t x => ?_⟩
  obtain ⟨z, hz⟩ := exists_level ha (min s (t / 2))
  have hne : {p | A p ≤ !₂[s, t]}.Nonempty := by
    refine ⟨z, fun i => ?_⟩
    fin_cases i
    · exact ((h₀ z).trans hz).le.trans (min_le_left _ _)
    · change A z 1 ≤ t
      rw [h₁, hz]
      linarith [min_le_right s (t / 2)]
  obtain ⟨p, hp, hle⟩ := h _ hne x
  refine ⟨p, (h₀ p).symm.le.trans (hp 0), (h₁ p).symm.le.trans (hp 1), ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (A x - !₂[s, t])⁺), Mixed.norm_posPart_sq] at hle
  simpa [Fin.sum_univ_two, h₀, h₁] using hle

/-- This valid measurement increases when its second coordinate is deleted.
Thus one cannot assume monotonicity under masking. -/
theorem nonmonotone_measurement (A : X →L[ℝ] Plane) :
    let g := fun y : Plane => ‖y‖ + |y 0 - y 1|
    g !₂[1, 1] < g !₂[1, 0] ∧
      ∃ H : ℝ, 0 < H ∧ ∀ b, {p | A p ≤ b}.Nonempty → ∀ x,
        ∃ p, A p ≤ b ∧ ‖x - p‖ ≤ H * g (A x - b)⁺ := by
  intro g
  constructor
  · norm_num [g, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · refine measurement_bound A (‖·‖) g continuous_norm (fun x => ⟨norm_nonneg x, norm_eq_zero⟩)
      (fun _ ht => norm_smul_of_nonneg ht) ?_ ?_ ?_
    · exact continuous_norm.add (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).sub
        (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).abs)
    · intro y
      refine ⟨add_nonneg (norm_nonneg _) (abs_nonneg _), ?_⟩
      dsimp only [g]
      rw [add_eq_zero_iff_of_nonneg_left (norm_nonneg _) (abs_nonneg _), norm_eq_zero]
      exact ⟨And.left, by rintro rfl; simp⟩
    · intro t ht y
      simp only [g, norm_smul_of_nonneg ht, PiLp.smul_apply, smul_eq_mul, ← mul_sub,
        abs_mul, abs_of_nonneg ht, mul_add]

/-- A single test point `x = 1` for `a x ≤ 0` forces `H ≥ 1/a`. -/
theorem coefficient_lower_bound {a H : ℝ} (ha : 0 < a)
    (h : ∃ p : ℝ, a * p ≤ 0 ∧ ‖(1 : ℝ) - p‖ ≤ H * max (a * 1 - 0) 0) :
    1 / a ≤ H := by
  obtain ⟨p, hp, hle⟩ := h
  rw [Real.norm_eq_abs, mul_one, sub_zero, max_eq_left ha.le] at hle
  apply (div_le_iff₀ ha).mpr
  exact ((le_sub_self_iff _).mpr (nonpos_of_mul_nonpos_right hp ha)).trans
    ((le_abs_self _).trans hle)

/-- Consistency for every positive coefficient does not give a matrix-independent bound. -/
theorem no_matrix_independent_bound :
    ¬ ∃ H : ℝ, 0 < H ∧ ∀ a : ℝ, 0 < a → ∀ x : ℝ,
      ∃ p : ℝ, a * p ≤ 0 ∧ ‖x - p‖ ≤ H * max (a * x - 0) 0 := by
  rintro ⟨H, hH, h⟩
  have ha : 0 < 1 / (H + 1) := by positivity
  have hle := coefficient_lower_bound ha (h _ ha 1)
  rw [one_div_one_div] at hle
  linarith

/-- Nonlinear contrast to the theorem: `x² ≤ 0` has no local linear error
bound at zero. Compare the equality version in the preimage-bound tests. -/
theorem no_square_inequality_bound :
    ¬ ∃ H : ℝ, 0 < H ∧ ∀ᶠ x in 𝓝 (0 : ℝ),
      ∃ p : ℝ, p ^ 2 ≤ 0 ∧ ‖x - p‖ ≤ H * max (x ^ 2) 0 := by
  rintro ⟨H, hH, h⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨x, hx, hsmall⟩ := exists_between (lt_min hδ (one_div_pos.mpr hH))
  obtain ⟨hδx, hHx⟩ := lt_min_iff.mp hsmall
  obtain ⟨p, hp, hle⟩ := hb (y := x) (by simpa [Real.dist_eq, abs_of_pos hx] using hδx)
  have hp₀ := sq_eq_zero_iff.mp (hp.antisymm (sq_nonneg _))
  rw [hp₀, sub_zero, Real.norm_of_nonneg hx.le, max_eq_left (sq_nonneg _),
    sq, ← mul_assoc] at hle
  exact not_lt_of_ge hle ((mul_lt_iff_lt_one_left hx).mpr ((lt_div_iff₀' hH).mp hHx))

end Optimlib.Hoffman1952

#print axioms Optimlib.Mixed.exists_hoffman_measurement
#print axioms Optimlib.Hoffman1952.measurement_bound
#print axioms Optimlib.Hoffman1952.translated_halfspace
#print axioms Optimlib.Hoffman1952.parallel_halfspaces
#print axioms Optimlib.Hoffman1952.nonmonotone_measurement
#print axioms Optimlib.Hoffman1952.coefficient_lower_bound
#print axioms Optimlib.Hoffman1952.no_matrix_independent_bound
#print axioms Optimlib.Hoffman1952.no_square_inequality_bound
