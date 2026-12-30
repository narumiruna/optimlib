/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Optimality.FritzJohn
public import Optimlib.Convex.Recession

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace Optimlib.NLP

variable {X ι κ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [Fintype ι] [Fintype κ]
variable {f : X → ℝ} {g : ι → X → ℝ} {h : κ → X → ℝ} {x : X}

noncomputable def multiplierMap (g : ι → X → ℝ) (h : κ → X → ℝ) (x : X) :
    ((ι → ℝ) × (κ → ℝ)) →L[ℝ] X :=
  (Fintype.linearCombination ℝ (fun i => gradient (g i) x) |>.coprod
    (Fintype.linearCombination ℝ (fun j => gradient (h j) x))).toContinuousLinearMap

theorem multiplierMap_apply (g : ι → X → ℝ) (h : κ → X → ℝ) (x : X)
    (p : (ι → ℝ) × (κ → ℝ)) : multiplierMap g h x p =
      ∑ i, p.1 i • gradient (g i) x + ∑ j, p.2 j • gradient (h j) x := rfl

def multiplierSet (f : X → ℝ) (g : ι → X → ℝ) (h : κ → X → ℝ) (x : X) :
    Set ((ι → ℝ) × (κ → ℝ)) := {p | KKT f g h x p.1 p.2}

theorem mem_multiplierSet_iff {p : (ι → ℝ) × (κ → ℝ)} :
    p ∈ multiplierSet f g h x ↔ x ∈ feasibleSet g h ∧ (∀ i, 0 ≤ p.1 i) ∧
      (∀ i, p.1 i * g i x = 0) ∧ multiplierMap g h x p = -gradient f x := by
  rw [eq_neg_iff_add_eq_zero, add_comm, multiplierMap_apply]
  change KKT f g h x p.1 p.2 ↔ _
  constructor
  · intro hp
    exact ⟨hp.feasible, hp.nonneg, hp.complementary, by rw [← add_assoc]; exact hp.stationarity⟩
  · rintro ⟨hx, hn, hc, hs⟩
    exact ⟨hx, hn, hc, by rw [← add_assoc] at hs; exact hs⟩

theorem isClosed_multiplierSet (f : X → ℝ) (g : ι → X → ℝ) (h : κ → X → ℝ) (x : X) :
    IsClosed (multiplierSet f g h x) := by
  rw [show multiplierSet f g h x = {p | p ∈ multiplierSet f g h x} from rfl]
  simp_rw [mem_multiplierSet_iff, Set.ofPred_and, Set.ofPred_forall]
  exact isClosed_const.inter ((isClosed_iInter fun i => isClosed_le continuous_const
    ((continuous_apply i).comp continuous_fst)).inter ((isClosed_iInter fun i =>
      isClosed_eq (((continuous_apply i).comp continuous_fst).mul continuous_const)
        continuous_const).inter (isClosed_eq (multiplierMap g h x).continuous continuous_const)))

theorem convex_multiplierSet (f : X → ℝ) (g : ι → X → ℝ) (h : κ → X → ℝ) (x : X) :
    Convex ℝ (multiplierSet f g h x) := by
  intro p hp q hq a b ha hb hab
  rw [mem_multiplierSet_iff] at hp hq ⊢
  refine ⟨hp.1, fun i => add_nonneg (mul_nonneg ha (hp.2.1 i)) (mul_nonneg hb (hq.2.1 i)),
    ?_, ?_⟩
  · intro i
    simp [add_mul, mul_assoc, hp.2.2.1, hq.2.2.1]
  · rw [map_add, map_smul, map_smul, hp.2.2.2, hq.2.2.2, ← add_smul, hab, one_smul]

theorem MFCQ.isBounded_multiplierSet (hq : MFCQ g h x) (f : X → ℝ) :
    Bornology.IsBounded (multiplierSet f g h x) := by
  by_contra hb
  obtain ⟨p, hp, hn⟩ := exists_unit_mem_recessionCone_of_unbounded
    (isClosed_multiplierSet f g h x) (convex_multiplierSet f g h x) hb
  have hne : multiplierSet f g h x ≠ ∅ := fun he => hb (by rw [he]; exact Bornology.isBounded_empty)
  obtain ⟨q, hq'⟩ := Set.ne_empty_iff_nonempty.mp hne
  have hr (t : ℝ) (ht : 0 ≤ t) := mem_multiplierSet_iff.mp (hp q hq' t ht)
  obtain ⟨_, _, hc, hs⟩ := mem_multiplierSet_iff.mp hq'
  have he := hr 1 zero_le_one
  rw [one_smul] at he
  suffices p = 0 by simp [this] at hn
  refine hq.eq_zero_of_homogeneous ?_ ?_ ?_
  · intro i
    by_contra! hi
    let t := (q.1 i + 1) / (-p.1 i)
    have ht : 0 ≤ t := div_nonneg (add_nonneg ((mem_multiplierSet_iff.mp hq').2.1 i)
      zero_le_one) (neg_nonneg.mpr hi.le)
    have ht' : 0 ≤ q.1 i + t * p.1 i := (hr t ht).2.1 i
    have heq : t * (-p.1 i) = q.1 i + 1 := div_mul_cancel₀ _ (neg_pos.mpr hi).ne'
    linarith only [ht', heq]
  · intro i
    simpa [add_mul, hc] using he.2.2.1 i
  · change multiplierMap g h x p = 0
    simpa [hs] using he.2.2.2

theorem MFCQ.isCompact_multiplierSet (hq : MFCQ g h x) (f : X → ℝ) :
    IsCompact (multiplierSet f g h x) :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_multiplierSet _ _ _ _,
    hq.isBounded_multiplierSet f⟩

theorem mfcq_of_nonempty_bounded_multiplierSet (hne : (multiplierSet f g h x).Nonempty)
    (hb : Bornology.IsBounded (multiplierSet f g h x)) : MFCQ g h x := by
  obtain ⟨p, hp⟩ := hne
  rw [mfcq_iff_no_abnormal (mem_multiplierSet_iff.mp hp).1 f]
  rintro ⟨μ, ν, hj⟩
  have hz : multiplierMap g h x (μ, ν) = 0 := by
    rw [multiplierMap_apply]
    simpa using hj.stationarity
  have hr : (μ, ν) ∈ recessionCone (multiplierSet f g h x) := by
    intro q hq t ht
    rw [mem_multiplierSet_iff] at hq ⊢
    refine ⟨hq.1, fun i => add_nonneg (hq.2.1 i) (mul_nonneg ht (hj.nonneg i)), ?_, ?_⟩
    · intro i
      simp [add_mul, mul_assoc, hq.2.2.1, hj.complementary]
    · rw [map_add, map_smul, hz, smul_zero, add_zero, hq.2.2.2]
  rw [recessionCone_eq_singleton_of_isBounded ⟨p, hp⟩ hb, Set.mem_singleton_iff] at hr
  exact (hj.nontrivial.resolve_left (not_not.mpr rfl)) hr

theorem mfcq_iff_nonempty_bounded_multiplierSet (hx : x ∈ feasibleSet g h)
    (hm : IsLocalMinOn f (feasibleSet g h) x) (hf : DifferentiableAt ℝ f x)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hh : ∀ j, ContDiffAt ℝ 1 (h j) x) :
    MFCQ g h x ↔ (multiplierSet f g h x).Nonempty ∧ Bornology.IsBounded (multiplierSet f g h x) := by
  refine ⟨fun hq => ?_, fun h => mfcq_of_nonempty_bounded_multiplierSet h.1 h.2⟩
  obtain ⟨μ, ν, hk⟩ := hq.exists_kkt hx hm hf hg hh
  exact ⟨⟨(μ, ν), hk⟩, hq.isBounded_multiplierSet f⟩

theorem LICQ.multiplierSet_eq_singleton (hq : LICQ g h x) {μ : ι → ℝ} {ν : κ → ℝ}
    (hk : KKT f g h x μ ν) : multiplierSet f g h x = {(μ, ν)} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hk, fun p hp => ?_⟩
  exact Prod.ext (hq.kkt_unique hp hk).1 (hq.kkt_unique hp hk).2

end Optimlib.NLP
