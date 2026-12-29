module

public import Optimlib.Algorithm.FrankWolfeRate

@[expose] public section

set_option autoImplicit false

open scoped NNReal RealInnerProductSpace

namespace Optimlib.FrankWolfe

variable {ι H : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def redistribute (a : ι → ℝ) (σ : ι → ι) (j : ι) : ℝ :=
  ∑ i, if σ i = j then a i else 0

theorem redistribute_id (a : ι → ℝ) : redistribute a id = a := by
  funext j
  simp [redistribute]

theorem redistribute_transfer (a : ι → ℝ) (σ : ι → ι) (s v : ι) :
    pairwiseWeights (redistribute a σ) s v (redistribute a σ v) =
      redistribute a (fun i => if σ i = v then s else σ i) := by
  funext j
  have h (P : Prop) [Decidable P] : (if P then redistribute a σ v else 0) =
      ∑ i, if P then (if σ i = v then a i else 0) else 0 := by
    by_cases hp : P <;> simp [hp, redistribute]
  rw [pairwiseWeights, h, h, redistribute, redistribute, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : σ i = v
  · by_cases hj : j = v <;> simp [hi, hj, Ne.symm, eq_comm]
  · simp [hi]

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {A : ι → H} {f : H → ℝ} {B μ μA : ℝ} {L : ℝ≥0} {p : H}

noncomputable def pairwiseStepSize (A : ι → H) (f : H → ℝ) (B : ℝ) (a : ι → ℝ) (s v : ι) : ℝ :=
  min (a v) (pairwiseGap A f a s v / B)

noncomputable def pairwiseStepWeights (A : ι → H) (f : H → ℝ) (B : ℝ) (a : ι → ℝ) (s v : ι) : ι → ℝ :=
  pairwiseWeights a s v (pairwiseStepSize A f B a s v)

def IsPairwiseTransfer (A : ι → H) (f : H → ℝ) (B : ℝ) (a : ι → ℝ) (s v : ι) : Prop :=
  a v ≤ pairwiseGap A f a s v / B

section Step

variable {a : ι → ℝ} {s v : ι}

omit [DecidableEq ι] in
theorem pairwiseGap_nonneg (hs : IsFWAtom A (gradient f (barycenter A a)) s) (v : ι) :
    0 ≤ pairwiseGap A f a s v := by
  rw [pairwiseGap, inner_sub_right]
  exact sub_nonneg.mpr (hs v)

omit [DecidableEq ι] in
theorem pairwiseStepSize_nonneg (hB : 0 < B) (ha : IsWeights a)
    (hs : IsFWAtom A (gradient f (barycenter A a)) s) (v : ι) :
    0 ≤ pairwiseStepSize A f B a s v :=
  le_min (ha.1 v) (div_nonneg (pairwiseGap_nonneg hs v) hB.le)

theorem pairwiseStepWeights_preserves (A : ι → H) (f : H → ℝ) (hB : 0 < B) :
    PreservesWeights A f (pairwiseStepWeights A f B) := by
  intro a s v ha hs _
  exact ha.pairwiseWeights s (pairwiseStepSize_nonneg hB ha hs v) (min_le_left _ _)

theorem pairwiseStep_decrease (hm : IsSmoothModel A f L B) (ha : IsWeights a)
    (hs : IsFWAtom A (gradient f (barycenter A a)) s)
    (hv : IsAwayAtom A a (gradient f (barycenter A a)) v) :
    f (barycenter A (pairwiseStepWeights A f B a s v)) ≤
      f (barycenter A a) - pairwiseStepSize A f B a s v * pairwiseGap A f a s v / 2 := by
  have hy := (pairwiseStepWeights_preserves A f hm.pos ha hs hv).barycenter_mem A
  exact hm.decrease (ha.barycenter_mem A) hy hs.isLinearMinOracle.mem
    (subset_convexHull ℝ _ (Set.mem_range_self v)) (barycenter_pairwiseWeights _ _ _ _ _)
    (pairwiseStepSize_nonneg hm.pos ha hs v) (min_le_right _ _)

theorem pairwiseStep_contraction (hm : IsSmoothModel A f L B)
    (hp : p ∈ minimizers f (convexHull ℝ (Set.range A)))
    (ha : IsWeights a) (hs : IsFWAtom A (gradient f (barycenter A a)) s)
    (hv : IsAwayAtom A a (gradient f (barycenter A a)) v)
    (hg : 2 * μA * (f (barycenter A a) - f p) ≤ pairwiseGap A f a s v ^ 2)
    (hn : ¬ IsPairwiseTransfer A f B a s v) :
    f (barycenter A (pairwiseStepWeights A f B a s v)) - f p ≤
      (1 - min (1 / 2) (μA / B)) * (f (barycenter A a) - f p) := by
  have hd := pairwiseStep_decrease hm ha hs hv
  rw [pairwiseStepSize, min_eq_right (le_of_not_ge hn)] at hd
  exact contraction_of_decrease hm.pos (hp.2 (ha.barycenter_mem A)) hd hg

end Step

abbrev IsPairwiseOrbit (A : ι → H) (f : H → ℝ) (B : ℝ) (a : ℕ → ι → ℝ) (s v : ℕ → ι) : Prop :=
  IsAtomOrbit A f (pairwiseStepWeights A f B) a s v

theorem exists_pairwiseOrbit (A : ι → H) (f : H → ℝ) (hB : 0 < B) {a₀ : ι → ℝ} (ha : IsWeights a₀) :
    ∃ a s v, a 0 = a₀ ∧ IsPairwiseOrbit A f B a s v :=
  exists_atomOrbit ha (pairwiseStepWeights_preserves A f hB)

namespace IsPairwiseOrbit

variable {a : ℕ → ι → ℝ} {s v : ℕ → ι} (h : IsPairwiseOrbit A f B a s v)

include h

theorem weights (hB : 0 < B) (k : ℕ) : IsWeights (a k) :=
  h.isWeights (pairwiseStepWeights_preserves A f hB) k

theorem antitone (hm : IsSmoothModel A f L B) : Antitone fun k => f (barycenter A (a k)) := by
  apply antitone_nat_of_succ_le
  intro k
  have ha := h.weights hm.pos k
  have hγ := pairwiseStepSize_nonneg hm.pos ha (h.fw k) (v k)
  have hd := pairwiseStep_decrease hm ha (h.fw k) (h.away k)
  rw [h.update]
  exact hd.trans (sub_le_self _ (div_nonneg (mul_nonneg hγ (pairwiseGap_nonneg (h.fw k) _))
    (by norm_num)))

theorem strict_decrease_of_transfer (hm : IsSmoothModel A f L B) {k : ℕ}
    (ht : IsPairwiseTransfer A f B (a k) (s k) (v k)) :
    f (barycenter A (a (k + 1))) < f (barycenter A (a k)) := by
  have hv := (h.away k).1
  have hg := (div_pos_iff_of_pos_right hm.pos).mp (hv.trans_le ht)
  have hd := pairwiseStep_decrease hm (h.weights hm.pos k) (h.fw k) (h.away k)
  rw [pairwiseStepSize, min_eq_left ht] at hd
  rw [h.update]
  exact hd.trans_lt (sub_lt_self _ (div_pos (mul_pos hv hg) (by norm_num)))

theorem redistribution_of_transfers {k n : ℕ}
    (ht : ∀ i < n, IsPairwiseTransfer A f B (a (k + i)) (s (k + i)) (v (k + i))) :
    ∃ σ : ι → ι, a (k + n) = redistribute (a k) σ := by
  induction n with
  | zero => exact ⟨id, (redistribute_id _).symm⟩
  | succ n ih =>
    obtain ⟨σ, he⟩ := ih fun i hi => ht i (Nat.lt_succ_of_lt hi)
    refine ⟨fun i => if σ i = v (k + n) then s (k + n) else σ i, ?_⟩
    rw [← Nat.add_assoc, h.update, pairwiseStepWeights, pairwiseStepSize,
      min_eq_left (ht n (Nat.lt_succ_self _)), he, redistribute_transfer]

theorem transfer_count_lt (hm : IsSmoothModel A f L B) {k n : ℕ}
    (ht : ∀ i < n, IsPairwiseTransfer A f B (a (k + i)) (s (k + i)) (v (k + i))) :
    n < Fintype.card ι ^ Fintype.card ι := by
  have hanti : StrictAntiOn (fun i => f (barycenter A (a (k + i)))) (Set.Iic n) := by
    refine strictAntiOn_of_succ_lt Set.ordConnected_Iic fun i _ _ hi => ?_
    change i + 1 ≤ n at hi
    change f (barycenter A (a (k + (i + 1)))) < _
    rw [← Nat.add_assoc]
    exact h.strict_decrease_of_transfer hm (ht i hi)
  choose σ hσ using fun i : Fin (n + 1) => h.redistribution_of_transfers (k := k) (n := i.val)
    fun j hj => ht j (hj.trans_le (Nat.le_of_lt_succ i.isLt))
  have hinj : Function.Injective σ := by
    intro i j he
    apply Fin.ext
    apply hanti.injOn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
    dsimp only
    rw [hσ i, hσ j, he]
  have hc := Fintype.card_le_of_injective σ hinj
  rwa [Fintype.card_fin, Fintype.card_fun] at hc

theorem exists_normal_step (hm : IsSmoothModel A f L B) (k : ℕ) :
    ∃ i < Fintype.card ι ^ Fintype.card ι,
      ¬ IsPairwiseTransfer A f B (a (k + i)) (s (k + i)) (v (k + i)) := by
  by_contra! ht
  exact lt_irrefl _ (h.transfer_count_lt hm ht)

theorem objective_le (hm : IsSmoothModel A f L B) (hp : p ∈ minimizers f (convexHull ℝ (Set.range A)))
    (hg : ∀ k, 2 * μA * (f (barycenter A (a k)) - f p) ≤ pairwiseGap A f (a k) (s k) (v k) ^ 2)
    (N : ℕ) :
    f (barycenter A (a N)) - f p ≤ (1 - min (1 / 2) (μA / B)) ^
      (N / (Fintype.card ι ^ Fintype.card ι)) * (f (barycenter A (a 0)) - f p) := by
  let M := Fintype.card ι ^ Fintype.card ι
  let e (k : ℕ) := f (barycenter A (a k)) - f p
  let q := 1 - min (1 / 2) (μA / B)
  have hq : 0 ≤ q := by unfold q; linarith only [min_le_left (1 / 2) (μA / B)]
  have hmono : Antitone e := fun _ _ hij => sub_le_sub_right (h.antitone hm hij) _
  have hblock (k : ℕ) : e (k + M) ≤ q * e k := by
    obtain ⟨i, hi, hn⟩ := h.exists_normal_step hm k
    have hgood : e (k + i + 1) ≤ q * e (k + i) := by
      unfold e
      rw [h.update]
      exact pairwiseStep_contraction hm hp (h.weights hm.pos _) (h.fw _) (h.away _) (hg _) hn
    refine (hmono (show k + i + 1 ≤ k + M from ?_)).trans (hgood.trans ?_)
    · rw [Nat.add_assoc]
      exact Nat.add_le_add_left hi k
    · exact mul_le_mul_of_nonneg_left (hmono (Nat.le_add_right _ _)) hq
  have hiter (n : ℕ) : e (n * M) ≤ q ^ n * e 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, pow_succ', mul_assoc]
      exact (hblock _).trans (mul_le_mul_of_nonneg_left ih hq)
  exact (hmono (Nat.div_mul_le_self N M)).trans (hiter _)

theorem linear_rate [FiniteDimensional ℝ H] (hm : IsSmoothModel A f L B) (hμ : 0 < μ)
    (hc : StrongConvexOn (convexHull ℝ (Set.range A)) μ f)
    (hp : p ∈ minimizers f (convexHull ℝ (Set.range A))) :
    ∃ μA : ℝ, 0 < μA ∧ 1 - min (1 / 2) (μA / B) ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ N : ℕ,
      f (barycenter A (a N)) - f p ≤ (1 - min (1 / 2) (μA / B)) ^
        (N / (Fintype.card ι ^ Fintype.card ι)) * (f (barycenter A (a 0)) - f p) := by
  obtain ⟨μA, hμA, hg⟩ := exists_geometric_bound A hμ hc hm.diff
  have hB := hm.pos
  have hq : 1 - min (1 / 2) (μA / B) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [min_le_left (1 / 2) (μA / B)], sub_lt_self _ (by positivity)⟩
  exact ⟨μA, hμA, hq, h.objective_le hm hp
    (fun k => hg p hp.1 _ (h.weights hB k) _ _ (h.fw k) (h.away k))⟩

end IsPairwiseOrbit

end Optimlib.FrankWolfe
