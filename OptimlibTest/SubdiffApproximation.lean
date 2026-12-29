import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples.SubdiffApproximation

theorem quadratic_correction :
    let q := fun x : ℝ => (↑(‖x‖ ^ 2 / 2 : ℝ) : EReal)
    3 ∈ epsilonSubdiff q 0 (9 / 2) ∧ prox q 2 6 = 2 ∧
      2 ∈ convexSubdiff q 2 ∧ ‖(0 : ℝ) - 2‖ ^ 2 ≤ 2 * (9 / 2) ∧
      ∃ y v, v ∈ convexSubdiff q y ∧ ‖y - 0‖ ≤ 3 ∧ ‖v - 3‖ ≤ 3 / 2 := by
  intro q
  have hf : IsProperFunction q := isProperFunction_coe _
  have he : fenchelConjugate q = q := fenchelConjugate_halfNormSq
  have hc : Convex ℝ (realEpigraph q) := he ▸ convex_realEpigraph_fenchelConjugate q
  have hl : LowerSemicontinuous q := he ▸ lowerSemicontinuous_fenchelConjugate q
  have hu : 3 ∈ epsilonSubdiff q 0 (9 / 2) := by
    rw [mem_epsilonSubdiff_iff_fenchelYoung hf, he]
    norm_num [q, Real.norm_eq_abs]
  have ht : (0 : ℝ) < 2 := by norm_num
  have hp : prox q 2 6 = 2 := by
    rw [prox_eq_iff hf hc hl ht, mem_convexSubdiff_coe_iff]
    intro y
    norm_num [Real.inner_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (y - 2)]
  have h := prox_correction_of_mem_epsilonSubdiff hf hc hl hu ht
  norm_num [smul_eq_mul, hp] at h
  refine ⟨hu, hp, h, by norm_num, ?_⟩
  simpa only [show (9 / 2 : ℝ) / 3 = 3 / 2 by norm_num] using
    exists_mem_convexSubdiff_of_mem_epsilonSubdiff hf hc hl hu
      (by norm_num) (show (0 : ℝ) < 3 by norm_num)

theorem indicator_correction_sharp :
    let f := convexIndicator (Icc (0 : ℝ) 1)
    2 ∈ epsilonSubdiff f 0 2 ∧ prox f (1 / 2) 1 = 1 ∧
      0 ∈ convexSubdiff f 1 ∧ ‖(0 : ℝ) - 1‖ ^ 2 = (1 / 2) * 2 := by
  intro f
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hf : IsProperFunction f := isProperFunction_convexIndicator_iff.mpr ⟨0, h₀⟩
  have hc : Convex ℝ (realEpigraph f) := convex_realEpigraph_convexIndicator (convex_Icc _ _)
  have hl : LowerSemicontinuous f := by
    have he : realEpigraph f = Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) := by
      ext ⟨x, r⟩
      by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [mem_realEpigraph, f, hx]
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph, he]
    exact isClosed_Icc.prod isClosed_Ici
  have hu : 2 ∈ epsilonSubdiff f 0 2 := by
    refine ⟨by simp [f, h₀], hf.ne_bot _, fun y => ?_⟩
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · unfold f
      rw [convexIndicator_of_mem h₀, convexIndicator_of_mem hy, zero_add, zero_add,
        EReal.coe_le_coe_iff, Real.inner_apply, sub_zero]
      linarith [hy.2]
    · simp [f, hy]
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have hp : prox f (1 / 2) 1 = 1 := by
    rw [prox_eq_iff hf hc hl ht, sub_self, smul_zero, zero_mem_convexSubdiff_iff hf]
    exact isMinOn_univ_iff.mpr fun y => by
      by_cases hy : y ∈ Icc (0 : ℝ) 1 <;> simp [f, h₁, hy]
  have h := prox_correction_of_mem_epsilonSubdiff hf hc hl hu ht
  norm_num [smul_eq_mul, hp] at h
  exact ⟨hu, hp, h, by norm_num⟩

theorem equal_radii {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {f : H → EReal} {x u : H} {ε : ℝ} (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f)
    (hu : u ∈ epsilonSubdiff f x ε) (hε : 0 ≤ ε) :
    ∃ y v, v ∈ convexSubdiff f y ∧ ‖y - x‖ ≤ Real.sqrt ε ∧ ‖v - u‖ ≤ Real.sqrt ε := by
  rcases hε.eq_or_lt with h | h
  · subst ε
    rw [epsilonSubdiff_zero] at hu
    exact ⟨x, u, hu, by simp, by simp⟩
  simpa only [Real.div_sqrt] using exists_mem_convexSubdiff_of_mem_epsilonSubdiff hf hc hl hu
    h.le (Real.sqrt_pos.mpr h)

theorem neg_sqrt_requires_displacement {ε : ℝ} (hε : 0 < ε) :
    let f := fun x : ℝ => if 0 ≤ x then (↑(-Real.sqrt x) : EReal) else ⊤
    (epsilonSubdiff f 0 ε).Nonempty ∧ convexSubdiff f 0 = ∅ ∧
      (0 : ℝ) ∈ closure {x | (convexSubdiff f x).Nonempty} := by
  intro f
  have hx : 0 ∈ effectiveDomain f := by simp [mem_effectiveDomain, f]
  have hf : IsProperFunction f := by
    refine ⟨fun x => ?_, 0, hx⟩
    unfold f
    split <;> simp [-EReal.coe_neg]
  have he : realEpigraph f = {p : ℝ × ℝ | p.1 ∈ Ici 0 ∧ -Real.sqrt p.1 ≤ p.2} := by
    ext ⟨x, r⟩
    by_cases h : 0 ≤ x <;> simp [mem_realEpigraph, f, h, -EReal.coe_neg]
  have hc : Convex ℝ (realEpigraph f) := by
    have hs : ConcaveOn ℝ (Ici 0) Real.sqrt := by
      refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab => ?_⟩
      have h := (Even.convexOn_pow even_two).2 (mem_univ (Real.sqrt x)) (mem_univ (Real.sqrt y))
        ha hb hab
      dsimp only at h
      rw [Real.sq_sqrt hx, Real.sq_sqrt hy] at h
      exact Real.le_sqrt_of_sq_le h
    rw [he]
    exact hs.neg.convex_epigraph
  have hl : LowerSemicontinuous f := by
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph, he]
    exact (isClosed_Ici.preimage continuous_fst).inter
      (isClosed_le (Real.continuous_sqrt.comp continuous_fst).neg continuous_snd)
  rw [closure_domain_convexSubdiff hf hc hl]
  refine ⟨epsilonSubdiff_nonempty hf hc hl hx hε, eq_empty_of_forall_notMem ?_, subset_closure hx⟩
  intro u hu
  obtain ⟨t, ht, hsmall⟩ := exists_pos_mul_lt zero_lt_one (-u)
  have h := hu.2.2 (t ^ 2)
  rw [show f 0 = 0 by simp [f], zero_add, sub_zero, Real.inner_apply] at h
  unfold f at h
  rw [ite_eq_left (sq_nonneg _), Real.sqrt_sq ht.le, EReal.coe_le_coe_iff] at h
  linarith only [h, mul_lt_mul_of_pos_right hsmall ht]

theorem exp_small_slope_without_minimum {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    let f := fun x => (Real.exp x : EReal)
    (⨅ x, f x) = 0 ∧ (∀ x, f x ≠ 0) ∧
      ∃ y v, v ∈ convexSubdiff f y ∧ ‖y - Real.log ε‖ ≤ r ∧ ‖v‖ ≤ ε / r := by
  intro f
  have hx : ∀ z, f (Real.log ε) ≤ f z + ε := by
    intro z
    unfold f
    rw [Real.exp_log hε, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact le_add_of_nonneg_left (Real.exp_pos z).le
  have hp (x : ℝ) : 0 < f x := by unfold f; exact_mod_cast Real.exp_pos x
  refine ⟨le_antisymm ?_ (le_iInf fun x => (hp x).le), fun x => (hp x).ne',
    exists_mem_convexSubdiff_of_epsilon_min (isProperFunction_coe Real.exp)
      (convex_realEpigraph_coe_iff.mpr convexOn_exp)
      (continuous_coe_real_ereal.comp Real.continuous_exp).lowerSemicontinuous hx hε.le hr⟩
  rw [← EReal.le_of_forall_lt_iff_le]
  intro z hz
  exact iInf_le_of_le (Real.log z) (by unfold f; rw [Real.exp_log (by exact_mod_cast hz)])

#print axioms Optimlib.prox_correction_of_mem_epsilonSubdiff
#print axioms Optimlib.exists_mem_convexSubdiff_of_mem_epsilonSubdiff
#print axioms Optimlib.closure_domain_convexSubdiff
#print axioms Optimlib.exists_mem_convexSubdiff_of_epsilon_min
#print axioms quadratic_correction
#print axioms indicator_correction_sharp
#print axioms equal_radii
#print axioms neg_sqrt_requires_displacement
#print axioms exp_small_slope_without_minimum

end Optimlib.Examples.SubdiffApproximation
