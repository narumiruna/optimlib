module

public import Optimlib.Algorithm.FrankWolfeRate

@[expose] public section

set_option autoImplicit false

open scoped NNReal RealInnerProductSpace Classical

namespace Optimlib.FrankWolfe

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [CompleteSpace H] {A : ι → H} {f : H → ℝ} {B μ μA : ℝ} {L : ℝ≥0} {p : H}

noncomputable def awayGap (A : ι → H) (f : H → ℝ) (a : ι → ℝ) (v : ι) : ℝ :=
  ⟪gradient f (barycenter A a), A v - barycenter A a⟫

noncomputable def awayStepSize (A : ι → H) (f : H → ℝ) (B : ℝ) (a : ι → ℝ) (s v : ι) : ℝ :=
  let d := frankWolfeGap f (barycenter A a) (A s)
  let e := awayGap A f a v
  min (if d < e then awayMax a v else 1) (max d e / B)

def IsAwayDrop (A : ι → H) (f : H → ℝ) (B : ℝ) (a : ι → ℝ) (s v : ι) : Prop :=
  frankWolfeGap f (barycenter A a) (A s) < awayGap A f a v ∧ awayMax a v ≤ awayGap A f a v / B

variable [DecidableEq ι]

noncomputable def awayStepWeights (A : ι → H) (f : H → ℝ) (B : ℝ) (a : ι → ℝ) (s v : ι) : ι → ℝ :=
  if frankWolfeGap f (barycenter A a) (A s) < awayGap A f a v then
    awayWeights a v (awayStepSize A f B a s v)
  else fwWeights a s (awayStepSize A f B a s v)

section Step

variable {a : ι → ℝ} {s v : ι}

omit [DecidableEq ι] in
private theorem lt_one_of_away (ha : IsWeights a) (hs : IsFWAtom A (gradient f (barycenter A a)) s)
    (h : frankWolfeGap f (barycenter A a) (A s) < awayGap A f a v) : a v < 1 := by
  refine (ha.le_one v).lt_of_ne fun he => ?_
  have hx : barycenter A a = A v := by
    rw [barycenter, Finset.sum_eq_single_of_mem v (Finset.mem_univ v), he, one_smul]
    intro i _ hi
    have hn : i ∉ support a := by simp [(ha.eq_one_iff_support_eq_singleton v).mp he, hi]
    rw [le_antisymm (not_lt.mp (mt mem_support.mpr hn)) (ha.1 i), zero_smul]
  have hp := (frankWolfeGap_nonneg (ha.barycenter_mem A) hs.isLinearMinOracle).trans_lt h
  simp [awayGap, hx] at hp

omit [DecidableEq ι] in
theorem awayStepSize_nonneg (hB : 0 < B) (ha : IsWeights a)
    (hs : IsFWAtom A (gradient f (barycenter A a)) s) (v : ι) :
    0 ≤ awayStepSize A f B a s v := by
  have hd := frankWolfeGap_nonneg (ha.barycenter_mem A) hs.isLinearMinOracle
  exact le_min (ite_nonneg (ha.awayMax_nonneg v) zero_le_one)
    (div_nonneg (hd.trans (le_max_left _ _)) hB.le)

theorem awayStepWeights_preserves (A : ι → H) (f : H → ℝ) (hB : 0 < B) :
    PreservesWeights A f (awayStepWeights A f B) := by
  intro a s v ha hs _
  have hγ := awayStepSize_nonneg hB ha hs v
  unfold awayStepWeights
  split
  next h =>
    apply ha.awayWeights (lt_one_of_away ha hs h) hγ
    simp only [awayStepSize, ite_eq_left h, min_le_iff, le_refl, true_or]
  next h =>
    apply ha.fwWeights _ hγ
    simp only [awayStepSize, ite_eq_right h, min_le_iff, le_refl, true_or]

theorem awayStep_decrease (hm : IsSmoothModel A f L B) (ha : IsWeights a)
    (hs : IsFWAtom A (gradient f (barycenter A a)) s)
    (hv : IsAwayAtom A a (gradient f (barycenter A a)) v) :
    f (barycenter A (awayStepWeights A f B a s v)) ≤ f (barycenter A a) -
      awayStepSize A f B a s v * max (frankWolfeGap f (barycenter A a) (A s)) (awayGap A f a v) / 2 := by
  have hx := ha.barycenter_mem A
  have hy := (awayStepWeights_preserves A f hm.pos ha hs hv).barycenter_mem A
  have hγ := awayStepSize_nonneg hm.pos ha hs v
  by_cases h : frankWolfeGap f (barycenter A a) (A s) < awayGap A f a v
  · rw [max_eq_right h.le]
    refine hm.decrease hx hy hx (subset_convexHull ℝ _ (Set.mem_range_self v)) ?_ hγ ?_
    · rw [awayStepWeights, ite_eq_left h, barycenter_awayWeights]
    · simp only [awayStepSize, max_eq_right h.le]
      exact min_le_right _ _
  · rw [max_eq_left (le_of_not_gt h)]
    refine hm.decrease hx hy hs.isLinearMinOracle.mem hx ?_ hγ ?_
    · rw [awayStepWeights, ite_eq_right h, barycenter_fwWeights]
    · simp only [awayStepSize, max_eq_left (le_of_not_gt h)]
      exact min_le_right _ _

theorem awayStep_contraction (hm : IsSmoothModel A f L B)
    (hc : ConvexOn ℝ (convexHull ℝ (Set.range A)) f) (hp : p ∈ minimizers f (convexHull ℝ (Set.range A)))
    (ha : IsWeights a) (hs : IsFWAtom A (gradient f (barycenter A a)) s)
    (hv : IsAwayAtom A a (gradient f (barycenter A a)) v)
    (hg : 2 * μA * (f (barycenter A a) - f p) ≤ pairwiseGap A f a s v ^ 2)
    (hn : ¬ IsAwayDrop A f B a s v) :
    f (barycenter A (awayStepWeights A f B a s v)) - f p ≤
      (1 - min (1 / 2) (μA / (4 * B))) * (f (barycenter A a) - f p) := by
  let d := frankWolfeGap f (barycenter A a) (A s)
  let e := awayGap A f a v
  have hx := ha.barycenter_mem A
  have hd := awayStep_decrease hm ha hs hv
  change _ ≤ _ - min (if d < e then awayMax a v else 1) (max d e / B) * max d e / 2 at hd
  rcases le_or_gt (max d e / B) (if d < e then awayMax a v else 1) with h | h
  · rw [min_eq_right h] at hd
    rw [← div_div]
    apply contraction_of_decrease hm.pos (hp.2 hx) hd
    have hpos : 0 ≤ pairwiseGap A f a s v := by
      rw [pairwiseGap, inner_sub_right]
      exact sub_nonneg.mpr (hs v)
    have he : pairwiseGap A f a s v = d + e := by
      simp only [pairwiseGap, d, e, frankWolfeGap, awayGap, inner_sub_right]
      ring
    have hle : pairwiseGap A f a s v ≤ 2 * max d e := by
      rw [he, two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    linarith only [hg, pow_le_pow_left₀ hpos hle 2]
  · rw [min_eq_left h.le] at hd
    have hfw : ¬d < e := by
      intro hde
      rw [ite_eq_left hde, max_eq_right hde.le] at h
      exact hn ⟨hde, h.le⟩
    rw [ite_eq_right hfw, max_eq_left (le_of_not_gt hfw)] at hd
    have hgap : f (barycenter A a) - f p ≤ d :=
      sub_le_frankWolfeGap hc hx (hm.diff _ hx) hs.isLinearMinOracle hp.1
    have hm' := mul_le_mul_of_nonneg_right (min_le_left (1 / 2) (μA / (4 * B)))
      (sub_nonneg.mpr (hp.2 hx))
    linarith only [hd, hgap, hm']

end Step

abbrev IsAwayStepOrbit (A : ι → H) (f : H → ℝ) (B : ℝ) (a : ℕ → ι → ℝ) (s v : ℕ → ι) : Prop :=
  IsAtomOrbit A f (awayStepWeights A f B) a s v

theorem exists_awayStepOrbit (A : ι → H) (f : H → ℝ) (hB : 0 < B) {a₀ : ι → ℝ} (ha : IsWeights a₀) :
    ∃ a s v, a 0 = a₀ ∧ IsAwayStepOrbit A f B a s v :=
  exists_atomOrbit ha (awayStepWeights_preserves A f hB)

namespace IsAwayStepOrbit

variable {a : ℕ → ι → ℝ} {s v : ℕ → ι} (h : IsAwayStepOrbit A f B a s v)

include h

theorem weights (hB : 0 < B) (k : ℕ) : IsWeights (a k) :=
  h.isWeights (awayStepWeights_preserves A f hB) k

theorem support_drop (hB : 0 < B) {k : ℕ} (hd : IsAwayDrop A f B (a k) (s k) (v k)) :
    support (a (k + 1)) = (support (a k)).erase (v k) := by
  have ha := h.weights hB k
  rw [h.update, awayStepWeights, ite_eq_left hd.1]
  simp only [awayStepSize, ite_eq_left hd.1, max_eq_right hd.1.le, min_eq_left hd.2]
  exact support_awayWeights_drop _ _ (lt_one_of_away ha (h.fw k) hd.1) ha

theorem support_card_le (hB : 0 < B) (k : ℕ) :
    (support (a (k + 1))).card ≤ (support (a k)).card + 1 := by
  rw [h.update, awayStepWeights]
  split
  · have hγ := awayStepSize_nonneg hB (h.weights hB k) (h.fw k) (v k)
    exact (Finset.card_le_card (support_awayWeights_subset _ _ _ hγ)).trans (Nat.le_succ _)
  next hfw =>
    refine (Finset.card_le_card (support_fwWeights_subset _ _ _ ?_)).trans (Finset.card_insert_le _ _)
    simp only [awayStepSize, ite_eq_right hfw, min_le_iff, le_refl, true_or]

theorem drop_count_le (hB : 0 < B) (N : ℕ) :
    let drops := Nat.count (fun k => IsAwayDrop A f B (a k) (s k) (v k)) N
    let adds := Nat.count (fun k => (support (a k)).card < (support (a (k + 1))).card) N
    drops + (support (a N)).card ≤ (support (a 0)).card + adds ∧ drops + adds ≤ N := by
  dsimp only
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases hd : IsAwayDrop A f B (a k) (s k) (v k)
    · have hc : (support (a (k + 1))).card + 1 = (support (a k)).card := by
        rw [h.support_drop hB hd]
        exact Finset.card_erase_add_one (mem_support.mpr (h.away k).1)
      rw [ite_eq_left hd, ite_eq_right (show ¬(support (a k)).card < (support (a (k + 1))).card by omega)]
      omega
    · rw [ite_eq_right hd]
      have hc := h.support_card_le hB k
      split <;> omega

theorem objective_le (hm : IsSmoothModel A f L B) (hc : ConvexOn ℝ (convexHull ℝ (Set.range A)) f)
    (hp : p ∈ minimizers f (convexHull ℝ (Set.range A)))
    (hg : ∀ k, 2 * μA * (f (barycenter A (a k)) - f p) ≤ pairwiseGap A f (a k) (s k) (v k) ^ 2)
    (N : ℕ) :
    f (barycenter A (a N)) - f p ≤ (1 - min (1 / 2) (μA / (4 * B))) ^
      (N - Nat.count (fun k => IsAwayDrop A f B (a k) (s k) (v k)) N) * (f (barycenter A (a 0)) - f p) := by
  let P := fun k => IsAwayDrop A f B (a k) (s k) (v k)
  induction N with
  | zero => simp
  | succ k ih =>
    have ha := h.weights hm.pos k
    rw [Nat.count_succ]
    by_cases hd : P k
    · rw [ite_eq_left hd, Nat.add_sub_add_right]
      have hdec := awayStep_decrease hm ha (h.fw k) (h.away k)
      have hγ := awayStepSize_nonneg hm.pos ha (h.fw k) (v k)
      have hgap := frankWolfeGap_nonneg (ha.barycenter_mem A) (h.fw k).isLinearMinOracle
      rw [h.update]
      refine (sub_le_sub_right (hdec.trans (sub_le_self _ ?_)) _).trans ih
      exact div_nonneg (mul_nonneg hγ (le_max_of_le_left hgap)) (by norm_num)
    · have he : k + 1 - (Nat.count P k + 0) = k - Nat.count P k + 1 := by
        have := Nat.count_le (n := k) P
        omega
      rw [ite_eq_right hd, he, pow_succ', mul_assoc]
      have hq : 0 ≤ 1 - min (1 / 2) (μA / (4 * B)) := by
        linarith only [min_le_left (1 / 2) (μA / (4 * B))]
      rw [h.update]
      exact (awayStep_contraction hm hc hp ha (h.fw k) (h.away k) (hg k) hd).trans
        (mul_le_mul_of_nonneg_left ih hq)

theorem linear_rate [FiniteDimensional ℝ H] (hm : IsSmoothModel A f L B) (hμ : 0 < μ)
    (hc : StrongConvexOn (convexHull ℝ (Set.range A)) μ f)
    (hp : p ∈ minimizers f (convexHull ℝ (Set.range A))) :
    ∃ μA : ℝ, 0 < μA ∧ 1 - min (1 / 2) (μA / (4 * B)) ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ N : ℕ,
      f (barycenter A (a N)) - f p ≤ (1 - min (1 / 2) (μA / (4 * B))) ^
        ((N + 1 - (support (a 0)).card) / 2) * (f (barycenter A (a 0)) - f p) := by
  obtain ⟨μA, hμA, hg⟩ := exists_geometric_bound A hμ hc hm.diff
  have hB := hm.pos
  have hq : 1 - min (1 / 2) (μA / (4 * B)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [min_le_left (1 / 2) (μA / (4 * B))], sub_lt_self _ (by positivity)⟩
  refine ⟨μA, hμA, hq, fun N => ?_⟩
  have hc' := strongConvexOn_zero.mp (hc.mono hμ.le)
  refine (h.objective_le hm hc' hp (fun k => hg p hp.1 _ (h.weights hB k) _ _ (h.fw k) (h.away k)) N).trans ?_
  refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.1.le hq.2.le ?_)
    (sub_nonneg.mpr (hp.2 (h.initial.barycenter_mem A)))
  have hcount := h.drop_count_le hB N
  have hpos := Finset.card_pos.mpr (h.weights hB N).support_nonempty
  dsimp only at hcount
  omega

end IsAwayStepOrbit

end Optimlib.FrankWolfe
