import Optimlib

set_option autoImplicit false

open Set
open scoped Pointwise RealInnerProductSpace

namespace Optimlib.Examples.EpsilonSubdiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem quadratic_ball (x : H) {ε : ℝ} (hε : 0 ≤ ε) :
    epsilonSubdiff (fun y => ↑(‖y‖ ^ 2 / 2 : ℝ)) x ε = Metric.closedBall x (Real.sqrt (2 * ε)) := by
  ext u
  rw [mem_epsilonSubdiff_iff_fenchelYoung (isProperFunction_coe (fun y : H => ‖y‖ ^ 2 / 2)),
    fenchelConjugate_halfNormSq, ← EReal.coe_add, EReal.coe_le_coe_iff, Metric.mem_closedBall,
    dist_eq_norm, Real.le_sqrt (norm_nonneg _) (by positivity), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

theorem excluded_bases (x : H) (ε : ℝ) :
    epsilonSubdiff (fun _ => ⊤) x ε = ∅ ∧ epsilonSubdiff (fun _ => ⊥) x ε = ∅ := by
  simp [epsilonSubdiff]

theorem quadratic_sum_split :
    let q (x : ℝ) := (↑(‖x‖ ^ 2 / 2 : ℝ) : EReal)
    2 ∈ epsilonSubdiff (q + q) 0 1 ∧ 2 ∉ epsilonSubdiff q 0 1 ∧
      ∃ δ ∈ Icc (0 : ℝ) 1, 2 ∈ epsilonSubdiff q 0 δ + epsilonSubdiff q 0 (1 - δ) := by
  intro q
  have hp : IsProperFunction q := isProperFunction_coe _
  have he : fenchelConjugate q = q := fenchelConjugate_halfNormSq
  have hc : Convex ℝ (realEpigraph q) := he ▸ convex_realEpigraph_fenchelConjugate q
  have hx : (0 : ℝ) ∈ intrinsicInterior ℝ (effectiveDomain q) := by
    apply interior_subset_intrinsicInterior
    simp [q]
  have h : 1 ∈ epsilonSubdiff q 0 (1 / 2) := by
    rw [mem_epsilonSubdiff_iff_fenchelYoung hp, he]
    norm_num [q, ← EReal.coe_add]
  have h₂ : 2 ∈ epsilonSubdiff (q + q) 0 1 := by
    have h' := add_epsilonSubdiff_subset q q 0 (1 / 2) (1 / 2) (add_mem_add h h)
    norm_num at h'
    exact h'
  refine ⟨h₂, ?_, ?_⟩
  · rw [mem_epsilonSubdiff_iff_fenchelYoung hp, he]
    norm_num [q, Real.norm_eq_abs, ← EReal.coe_add, ← EReal.coe_one]
  · rw [epsilonSubdiff_add_of_ri hp hp hc hc ⟨0, hx, hx⟩] at h₂
    simpa only [mem_iUnion, exists_prop] using h₂

noncomputable def negRoot (x : ℝ) : EReal := if 0 ≤ x then ↑(-Real.sqrt x) else ⊤

private theorem negRoot_epi :
    realEpigraph negRoot = {p : ℝ × ℝ | p.1 ∈ Ici 0 ∧ -Real.sqrt p.1 ≤ p.2} := by
  ext ⟨x, t⟩
  by_cases hx : 0 ≤ x <;> simp [mem_realEpigraph, negRoot, hx, -EReal.coe_neg]

private theorem negRoot_convex : Convex ℝ (realEpigraph negRoot) := by
  have hc : ConcaveOn ℝ (Ici 0) Real.sqrt := by
    refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab => ?_⟩
    have h := (Even.convexOn_pow even_two).2 (mem_univ (Real.sqrt x)) (mem_univ (Real.sqrt y))
      ha hb hab
    dsimp only at h
    rw [Real.sq_sqrt hx, Real.sq_sqrt hy] at h
    exact Real.le_sqrt_of_sq_le h
  rw [negRoot_epi]
  exact hc.neg.convex_epigraph

private theorem negRoot_proper : IsProperFunction negRoot := by
  refine ⟨fun x => ?_, 0, by simp [mem_effectiveDomain, negRoot]⟩
  unfold negRoot
  split <;> simp [-EReal.coe_neg]

theorem negRoot_boundary {ε : ℝ} (hε : 0 < ε) :
    (epsilonSubdiff negRoot 0 ε).Nonempty ∧ epsilonSubdiff negRoot 0 0 = ∅ := by
  have hx : 0 ∈ effectiveDomain negRoot := by simp [mem_effectiveDomain, negRoot]
  have hl : LowerSemicontinuous negRoot := by
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph, negRoot_epi]
    exact (isClosed_Ici.preimage continuous_fst).inter
      (isClosed_le (Real.continuous_sqrt.comp continuous_fst).neg continuous_snd)
  refine ⟨epsilonSubdiff_nonempty negRoot_proper negRoot_convex hl hx hε,
    eq_empty_of_forall_notMem ?_⟩
  intro u hu
  obtain ⟨t, ht, hsmall⟩ := exists_pos_mul_lt zero_lt_one (-u)
  rw [epsilonSubdiff_zero] at hu
  have h := hu.2.2 (t ^ 2)
  rw [show negRoot 0 = 0 by simp [negRoot], zero_add, sub_zero, Real.inner_apply,
    negRoot, ite_eq_left (sq_nonneg _), Real.sqrt_sq ht.le, EReal.coe_le_coe_iff] at h
  linarith only [h, mul_lt_mul_of_pos_right hsmall ht]

theorem missing_qualification :
    let g := convexIndicator ({0} : Set ℝ)
    (¬ ∃ a ∈ intrinsicInterior ℝ (effectiveDomain negRoot),
      a ∈ intrinsicInterior ℝ (effectiveDomain g)) ∧
      0 ∈ epsilonSubdiff (negRoot + g) 0 0 ∧
      0 ∉ ⋃ δ ∈ Icc (0 : ℝ) 0, epsilonSubdiff negRoot 0 δ + epsilonSubdiff g 0 (0 - δ) := by
  intro g
  have hm : 0 ∈ epsilonSubdiff (negRoot + g) 0 0 := by
    rw [epsilonSubdiff_zero, mem_convexSubdiff]
    have h₀ : (negRoot + g) 0 = 0 := by simp [negRoot, g]
    refine ⟨by simp [h₀], by simp [h₀], fun y => ?_⟩
    by_cases hy : y = 0
    · simp [hy]
    simp [h₀, g, hy, EReal.add_top_of_ne_bot (negRoot_proper.ne_bot y)]
  have hn : 0 ∉ ⋃ δ ∈ Icc (0 : ℝ) 0, epsilonSubdiff negRoot 0 δ + epsilonSubdiff g 0 (0 - δ) := by
    intro h
    obtain ⟨δ, hδ, hv⟩ := mem_iUnion₂.mp h
    rw [le_antisymm hδ.2 hδ.1, (negRoot_boundary zero_lt_one).2, empty_add] at hv
    exact hv
  refine ⟨fun hcq => hn ?_, hm, hn⟩
  have hg : IsProperFunction g := isProperFunction_convexIndicator_iff.mpr (singleton_nonempty 0)
  rwa [← epsilonSubdiff_add_of_ri negRoot_proper hg negRoot_convex
    (convex_realEpigraph_convexIndicator (convex_singleton _)) hcq]

theorem exp_approximate_minimum {ε : ℝ} (hε : 0 < ε) :
    (⨅ x, (Real.exp x : EReal)) = 0 ∧
      0 ∈ epsilonSubdiff (fun x => ↑(Real.exp x)) (Real.log ε) ε ∧
      ∀ x, 0 ∉ epsilonSubdiff (fun y => ↑(Real.exp y)) x 0 := by
  have hp := isProperFunction_coe Real.exp
  refine ⟨le_antisymm ?_ (le_iInf fun x => by exact_mod_cast (Real.exp_pos x).le),
    (zero_mem_epsilonSubdiff_iff hp).mpr (fun y => ?_), fun x h => ?_⟩
  · rw [← EReal.le_of_forall_lt_iff_le]
    intro r hr
    exact iInf_le_of_le (Real.log r) (by rw [Real.exp_log (by exact_mod_cast hr)])
  · rw [Real.exp_log hε, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact le_add_of_nonneg_left (Real.exp_pos y).le
  · have h' := (zero_mem_epsilonSubdiff_iff hp).mp h (x - 1)
    rw [EReal.coe_zero, add_zero, EReal.coe_le_coe_iff] at h'
    exact (Real.exp_lt_exp.mpr (sub_lt_self x zero_lt_one)).not_ge h'

#print axioms Optimlib.mem_epsilonSubdiff
#print axioms Optimlib.mem_epsilonSubdiff_coe_iff
#print axioms Optimlib.epsilonSubdiff_zero
#print axioms Optimlib.epsilonSubdiff_eq_empty_of_neg
#print axioms Optimlib.epsilonSubdiff_mono
#print axioms Optimlib.iInter_epsilonSubdiff_pos
#print axioms Optimlib.convex_epsilonSubdiff
#print axioms Optimlib.isClosed_epsilonSubdiff
#print axioms Optimlib.mem_epsilonSubdiff_iff_fenchelYoung
#print axioms Optimlib.zero_mem_epsilonSubdiff_iff
#print axioms Optimlib.add_epsilonSubdiff_subset
#print axioms Optimlib.epsilonSubdiff_nonempty
#print axioms Optimlib.epsilonSubdiff_add_of_ri
#print axioms quadratic_ball
#print axioms excluded_bases
#print axioms quadratic_sum_split
#print axioms negRoot_boundary
#print axioms missing_qualification
#print axioms exp_approximate_minimum

end Optimlib.Examples.EpsilonSubdiff
