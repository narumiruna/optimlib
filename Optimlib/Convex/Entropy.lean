/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Optimlib.Convex.Biconjugate

@[expose] public section

set_option autoImplicit false

namespace Optimlib

open Real

variable {ι : Type*} [Fintype ι] {p q : EuclideanSpace ℝ ι}

def probabilitySimplex (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

theorem mem_probabilitySimplex : p ∈ probabilitySimplex ι ↔
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := Iff.rfl

theorem convex_probabilitySimplex (ι : Type*) [Fintype ι] : Convex ℝ (probabilitySimplex ι) :=
  fun p hp q hq a b ha hb hab =>
    ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]⟩

theorem isClosed_probabilitySimplex (ι : Type*) [Fintype ι] : IsClosed (probabilitySimplex ι) := by
  rw [probabilitySimplex, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun i =>
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ => PiLp.continuous_apply 2 _ i) continuous_const)

theorem probabilitySimplex_apply_mem_Icc (hp : p ∈ probabilitySimplex ι) (i : ι) :
    p i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hp.1 i, (Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)).trans_eq hp.2⟩

theorem isCompact_probabilitySimplex (ι : Type*) [Fintype ι] : IsCompact (probabilitySimplex ι) := by
  have hk : IsCompact (Set.Icc (0 : ι → ℝ) 1) := isCompact_Icc
  refine (hk.image (PiLp.continuous_toLp 2 (fun _ : ι => ℝ))).of_isClosed_subset
    (isClosed_probabilitySimplex ι) ?_
  intro x hx
  exact ⟨x.ofLp, ⟨hx.1, fun i => (probabilitySimplex_apply_mem_Icc hx i).2⟩, rfl⟩

theorem probabilitySimplex_nonempty (ι : Type*) [Fintype ι] [Nonempty ι] :
    (probabilitySimplex ι).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨WithLp.toLp 2 (fun j => if j = i then 1 else 0), ?_⟩
  simp [mem_probabilitySimplex, apply_ite]

theorem hasDerivAt_mul_log_sub_half_sq {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s => s * log s - s ^ 2 / 2) (log x + 1 - x) x := by
  have h : HasDerivAt (fun s => s ^ 2 / 2) x x := by
    simpa using ((hasDerivAt_id' x).fun_pow 2).div_const 2
  exact (hasDerivAt_mul_log hx.ne').fun_sub h

theorem convexOn_mul_log_sub_half_sq :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun s => s * log s - s ^ 2 / 2) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := fun s => log s + 1 - s) (f'' := fun s => s⁻¹ - 1)
    (continuous_mul_log.sub ((continuous_id.pow 2).div_const 2)).continuousOn ?_ ?_ ?_
  · rw [interior_Icc]
    exact fun _ hx => (hasDerivAt_mul_log_sub_half_sq hx.1).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun x hx => (((hasDerivAt_log hx.1.ne').add_const 1).fun_sub
      (hasDerivAt_id' x)).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun _ hx => sub_nonneg.mpr ((one_le_inv₀ hx.1).mpr hx.2.le)

noncomputable def negEntropy (p : EuclideanSpace ℝ ι) : ℝ := ∑ i, p i * log (p i)

theorem continuous_negEntropy : Continuous (negEntropy (ι := ι)) :=
  continuous_finsetSum _ fun i _ => continuous_mul_log.comp (PiLp.continuous_apply 2 _ i)

theorem convexOn_negEntropy : ConvexOn ℝ (probabilitySimplex ι) negEntropy := by
  refine ⟨convex_probabilitySimplex ι, fun p hp q hq a b ha hb hab => ?_⟩
  simp only [negEntropy, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => convexOn_mul_log.2 (hp.1 i) (hq.1 i) ha hb hab

noncomputable def simplexNegEntropy (p : EuclideanSpace ℝ ι) : EReal := by
  classical
  exact if p ∈ probabilitySimplex ι then (negEntropy p : EReal) else ⊤

theorem simplexNegEntropy_of_mem (hp : p ∈ probabilitySimplex ι) :
    simplexNegEntropy p = negEntropy p := by simp [simplexNegEntropy, hp]

theorem simplexNegEntropy_of_notMem (hp : p ∉ probabilitySimplex ι) :
    simplexNegEntropy p = ⊤ := by simp [simplexNegEntropy, hp]

theorem isProperFunction_simplexNegEntropy [Nonempty ι] :
    IsProperFunction (simplexNegEntropy (ι := ι)) := by
  constructor
  · intro p
    by_cases hp : p ∈ probabilitySimplex ι <;> simp [simplexNegEntropy, hp]
  · obtain ⟨p, hp⟩ := probabilitySimplex_nonempty ι
    exact ⟨p, by simp [mem_effectiveDomain, simplexNegEntropy_of_mem hp]⟩

private theorem realEpigraph_simplexNegEntropy :
    realEpigraph (simplexNegEntropy (ι := ι)) =
      {z : EuclideanSpace ℝ ι × ℝ | z.1 ∈ probabilitySimplex ι ∧ negEntropy z.1 ≤ z.2} := by
  ext ⟨p, t⟩
  by_cases hp : p ∈ probabilitySimplex ι <;> simp [mem_realEpigraph, simplexNegEntropy, hp]

theorem convex_realEpigraph_simplexNegEntropy :
    Convex ℝ (realEpigraph (simplexNegEntropy (ι := ι))) := by
  rw [realEpigraph_simplexNegEntropy]
  exact convexOn_negEntropy.convex_epigraph

theorem lowerSemicontinuous_simplexNegEntropy :
    LowerSemicontinuous (simplexNegEntropy (ι := ι)) := by
  rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_simplexNegEntropy]
  exact ((isClosed_probabilitySimplex ι).preimage continuous_fst).inter
    (isClosed_le (continuous_negEntropy.comp continuous_fst) continuous_snd)

noncomputable def relativeEntropy (p q : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, p i * log (p i / q i)

private theorem mul_log_div_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * log (a / b) ∧ (a - b = a * log (a / b) → a = b) := by
  have hr := div_nonneg ha hb.le
  have hl := mul_le_mul_of_nonneg_right (self_sub_one_le_mul_log hr) hb.le
  rw [sub_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ hb.ne'] at hl
  refine ⟨hl, fun h => by_contra fun hne => ?_⟩
  have hs := mul_lt_mul_of_pos_right
    (self_sub_one_lt_mul_log hr (mt (div_eq_one_iff_eq hb.ne').mp hne)) hb
  rw [sub_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ hb.ne'] at hs
  exact hs.ne h

theorem relativeEntropy_nonneg (hp : p ∈ probabilitySimplex ι) (hq : q ∈ probabilitySimplex ι)
    (hpos : ∀ i, 0 < q i) : 0 ≤ relativeEntropy p q := by
  calc
    0 = ∑ i, (p i - q i) := by rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
    _ ≤ relativeEntropy p q := Finset.sum_le_sum fun i _ =>
      (mul_log_div_bound (hp.1 i) (hpos i)).1

theorem relativeEntropy_eq_zero_iff (hp : p ∈ probabilitySimplex ι) (hq : q ∈ probabilitySimplex ι)
    (hpos : ∀ i, 0 < q i) : relativeEntropy p q = 0 ↔ p = q := by
  constructor
  · intro h
    have he : ∑ i, (p i - q i) = relativeEntropy p q := by
      rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self, h]
    have hc := (Finset.sum_eq_sum_iff_of_le
      (fun i _ => (mul_log_div_bound (hp.1 i) (hpos i)).1)).mp he
    ext i
    exact (mul_log_div_bound (hp.1 i) (hpos i)).2 (hc i (Finset.mem_univ i))
  · rintro rfl
    exact Finset.sum_eq_zero fun i _ => by simp [(hpos i).ne']

end Optimlib
