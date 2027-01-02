import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.RowCompression

open AuxiliaryRows Finset PolynomialCount MvPolynomial Real
open scoped Classical BigOperators

theorem quadratic_fiber :
    ∃ s : Finset (Unit → ℝ), s.card ≤ 8 ∧ ∀ x, x ∈ s ↔ x () ^ 2 = 1 := by
  obtain ⟨s, hs, h⟩ := exists_regular_fiber (C := 2) (∅ : Finset Unit)
    (le_refl 1) (fun _ => X () ^ 2) (fun _ => 1) (by
      intro i
      rw [sq]
      exact (wt_mul _ _ _).trans (add_le_add (wt_X _ _) (wt_X _ _))) (by
      intro x hx w
      have he : x () ^ 2 = 1 := by simpa using hx ()
      refine ⟨fun _ => w () * x () / 2, funext fun i => ?_⟩
      cases i
      simp [sq]
      linear_combination w () * he)
  exact ⟨s, by simpa using hs, by simpa using h⟩

private noncomputable def family :
    RationalFamily Unit Unit univ (fun _ => univ) 2 2 1 1 where
  num _ _ _ := 1
  den _ _ := X ()
  num_degree _ _ _ _ := by simp [weightedTotalDegree, support_one]
  den_degree _ _ _ := (wt_X _ _).trans (by simp [blockWeight])
  num_vars _ _ _ _ := subset_univ _
  den_vars _ _ _ := subset_univ _

theorem pole_excluded : ¬ family.Valid 0 := by
  intro h
  simpa [family] using h 1 (by simp) 0

private noncomputable def z (_ : Fin 2) (y : Bool) : EuclideanSpace ℝ Unit :=
  WithLp.toLp 2 fun _ => if y then 0 else 10

private noncomputable def w (_ : Fin 2) (y : Bool) : ℝ := if y then 1 / 3 else 2 / 3

private noncomputable def p (i : ℕ) : ℝ := if i = 0 then 1 else 1 / 2

theorem unequal_masses :
    WeightedTarget 2 10 p (fun _ => 1) family.coefficients z w (fun _ => true) := by
  let v : Fin 2 → EuclideanSpace ℝ Unit := fun _ => WithLp.toLp 2 fun _ => 1
  refine ⟨⟨1, by intro i hi j; simp [family]⟩, v, ?_, ?_, ?_⟩
  · intro i hi j
    have he : family.coefficients i ⟨1, by intro i hi j; simp [family]⟩ j = v j := by
      ext
      simp [family, RationalFamily.coefficients, RationalFamily.vector, v]
    rw [he, sub_self, norm_zero]
    positivity
  · intro j
    norm_num [v, z, PiLp.inner_apply]
  · intro j i hi
    have hh := (mem_Icc.mp hi).1
    norm_num [Fintype.sum_bool, v, z, w, PiLp.inner_apply, Real.inner_apply, p,
      show i ≠ 0 by omega]

theorem tied_stages :
    (∑ x, if WeightedTarget 2 10 p (fun _ => 1) family.coefficients z w x
      then ∏ j, w j (x j) else 0) ≤
    (3 : ℝ) ^ (2 * (1 : ℕ) * 2 ^ 2) * exp ((46 + (8 * 1 + 16) * 1) * 2 * 2 ^ 2) *
      ∏ i ∈ Icc 1 2, (p i / p (i - 1)) ^ (2 - (1 : ℕ)) := by
  have hz : ∀ j y, ‖z j y‖ ≤ 10 := by
    intro j y
    cases y <;> norm_num [z, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  have hp : AntitoneOn p (Set.Icc 0 2) := by
    intro i _ j _ hij
    by_cases h : i = 0
    · rw [h]; simp [p]; split <;> norm_num
    · simp [p, h, show j ≠ 0 by omega]
  simpa only [Nat.cast_ofNat, Nat.cast_one] using family.block_target_le
    (d := fun _ => 1) (m := 1) (W := 2) (n := 3) (A := 2) (b₀ := 1) (k := 1)
    (le_refl _) (le_refl _) (by decide) (by decide) (by simp) (by simp) (by simp)
    (le_refl _) le_rfl (by norm_num) (by decide) (by norm_num) (by simp [p])
    (by simp [p]) hp (by norm_num [p]) (by simp) (fun _ _ _ _ _ => le_rfl) hz
    (by intro j x; cases x <;> norm_num [w]) (by intro j; norm_num [Fintype.sum_bool, w])

theorem two_tables :
    let T := univ.image fun a (_ : Fin 2) => (a : Bool)
    ∃ s : Finset (Fin 2), s.card = 1 ∧ T.card ≤
      2 ^ ((26 + 0) * 1) * Fintype.card Bool ^ (3 * (∅ : Finset Unit).card) *
        (T.image fun y (i : ↥s) => y i.val).card := by
  intro T
  let v (a : Bool) : MvPolynomial Unit ℝ := C (if a then 4 else 0)
  have ha := table_count_of_polynomials (M := 1) (n := 2) (A := 0) (D := 1) (ρ := 1) ∅ v (fun _ => X ()) (fun _ => 1)
    (by decide) (by simp) (by simp) le_rfl (by norm_num)
    (by simp [v]) (by simp [v]) (by simp) (by simp) (by norm_num)
    le_rfl (by simp) (by simp) T
  refine (ha ?_).imp fun s h => ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))⟩
  swap
  · congr 2
    exact Subsingleton.elim _ _
  intro y hy
  obtain ⟨a, _, rfl⟩ := mem_image.mp hy
  refine ⟨fun _ => if a then 4 else 0, by simp, fun i => ?_, ?_⟩
  · simp [v]
  intro b c h
  cases b <;> cases c <;> norm_num [v] at *

theorem mixed_cost (W : ℝ) (hW : 1 < W) (q : ℕ → ℝ) (h0 : q 0 = 0) :
    (W ^ q 2) ^ (2 : ℕ) *
      (∏ i ∈ Icc 1 2, (W ^ (-q i) / W ^ (-q (i-1))) ^ (2 - (if i = 1 then 3 else 1 : ℕ))) =
      W ^ (q 1 + q 2) := by
  rw [alphabet_product (zero_lt_one.trans hW) h0 2 2 (fun i => if i = 1 then 3 else 1)]
  congr 1
  rw [show Icc 1 2 = ({1,2} : Finset ℕ) by decide]
  norm_num [h0]
  ring

end Optimlib.Examples.RowCompression

#print axioms Optimlib.PolynomialCount.card_le_of_weights
#print axioms Optimlib.exists_compact_repair
#print axioms Optimlib.AuxiliaryRows.expect_le_of_option
#print axioms Optimlib.AuxiliaryRows.product_le_of_uniform
#print axioms Optimlib.PolynomialCount.exists_generic_shifts
#print axioms Optimlib.PolynomialCount.Chart
#print axioms Optimlib.PolynomialCount.Chart.compress
#print axioms Optimlib.PolynomialCount.Sparse
#print axioms Optimlib.PolynomialCount.listBound
#print axioms Optimlib.PolynomialCount.exists_compression
#print axioms Optimlib.PolynomialCount.blockWeight
#print axioms Optimlib.PolynomialCount.exists_perturbed_lists
#print axioms Optimlib.PolynomialCount.exists_secant
#print axioms Optimlib.PolynomialCount.exists_enclosure
#print axioms Optimlib.PolynomialCount.exists_regular_fiber
#print axioms Optimlib.PolynomialCount.polynomial_multipliers
#print axioms Optimlib.PolynomialCount.jacobian_surjective
#print axioms Optimlib.PolynomialCount.exists_restriction
#print axioms Optimlib.PolynomialCount.table_count_of_polynomials
#print axioms Optimlib.PolynomialCount.Chart.Ratio
#print axioms Optimlib.PolynomialCount.Chart.slots
#print axioms Optimlib.PolynomialCount.Chart.slots_pos
#print axioms Optimlib.PolynomialCount.Chart.Pass
#print axioms Optimlib.PolynomialCount.Chart.compress_ratios
#print axioms Optimlib.PolynomialCount.wt_mul
#print axioms Optimlib.PolynomialCount.wt_pderiv
#print axioms Optimlib.PolynomialCount.wt_rename
#print axioms Optimlib.PolynomialCount.wt_sum
#print axioms Optimlib.PolynomialCount.wt_X
#print axioms Optimlib.PolynomialCount.wt_det
#print axioms Optimlib.PolynomialCount.test
#print axioms Optimlib.PolynomialCount.test_weight
#print axioms Optimlib.PolynomialCount.test_vars
#print axioms Optimlib.PolynomialCount.test_iff
#print axioms Optimlib.PolynomialCount.test_eq
#print axioms Optimlib.AuxiliaryRows.RationalFamily.weighted_reindex
#print axioms Optimlib.AuxiliaryRows.RationalFamily.block_target_le
#print axioms Optimlib.AuxiliaryRows.RowTest.graph
#print axioms Optimlib.AuxiliaryRows.RowTest.cover_of_catalogue
#print axioms Optimlib.AuxiliaryRows.wt_denominator
#print axioms Optimlib.AuxiliaryRows.exists_cleared_domain
#print axioms Optimlib.AuxiliaryRows.covers_of_ratios
#print axioms Optimlib.AuxiliaryRows.fit_le_of_ratios
#print axioms Optimlib.AuxiliaryRows.target_le_of_ratios
#print axioms Optimlib.AuxiliaryRows.RationalFamily
#print axioms Optimlib.AuxiliaryRows.RationalFamily.bidegree_le
#print axioms Optimlib.AuxiliaryRows.RationalFamily.denominator_degree_le
#print axioms Optimlib.AuxiliaryRows.RationalFamily.Valid
#print axioms Optimlib.AuxiliaryRows.RationalFamily.vector
#print axioms Optimlib.AuxiliaryRows.RationalFamily.coefficients
#print axioms Optimlib.AuxiliaryRows.RationalFamily.valid_iff
#print axioms Optimlib.AuxiliaryRows.RationalFamily.finite_parameters
#print axioms Optimlib.AuxiliaryRows.WeightedTarget
#print axioms Optimlib.AuxiliaryRows.RationalFamily.weighted_target_le
#print axioms Optimlib.AuxiliaryRows.RationalFamily.weighted_target_le_of_size
#print axioms Optimlib.AuxiliaryRows.exists_numerator
#print axioms Optimlib.AuxiliaryRows.RationalFamily.exists_chart
#print axioms Optimlib.AuxiliaryRows.RationalFamily.candidateCount
#print axioms Optimlib.AuxiliaryRows.RationalFamily.candidateCount_le
#print axioms Optimlib.AuxiliaryRows.RationalFamily.target_le
#print axioms Optimlib.AuxiliaryRows.RationalFamily.reindex
#print axioms Optimlib.AuxiliaryRows.RationalFamily.valid_reindex
#print axioms Optimlib.AuxiliaryRows.exists_thinning
#print axioms Optimlib.PolynomialCount.Matches
#print axioms Optimlib.PolynomialCount.Chart.table_count
#print axioms Optimlib.AuxiliaryRows.alphabet_product
#print axioms Optimlib.AuxiliaryRows.restriction_card_le
#print axioms Optimlib.AuxiliaryRows.restriction_card_le_of_savings
#print axioms Optimlib.AuxiliaryRows.RationalFamily.label_count
#print axioms Optimlib.PolynomialCount.card_le_restriction
#print axioms Optimlib.Examples.RowCompression.quadratic_fiber
#print axioms Optimlib.Examples.RowCompression.pole_excluded
#print axioms Optimlib.Examples.RowCompression.unequal_masses
#print axioms Optimlib.Examples.RowCompression.tied_stages
#print axioms Optimlib.Examples.RowCompression.two_tables
#print axioms Optimlib.Examples.RowCompression.mixed_cost
