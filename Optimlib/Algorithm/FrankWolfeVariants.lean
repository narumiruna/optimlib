module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.FrankWolfe

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def IsWeights (a : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1

noncomputable def barycenter (A : ι → H) (a : ι → ℝ) : H :=
  ∑ i, a i • A i

noncomputable def support (a : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i => 0 < a i

def IsFWAtom (A : ι → H) (g : H) (s : ι) : Prop :=
  ∀ i, ⟪g, A s⟫ ≤ ⟪g, A i⟫

def IsAwayAtom (A : ι → H) (a : ι → ℝ) (g : H) (v : ι) : Prop :=
  0 < a v ∧ ∀ i, 0 < a i → ⟪g, A i⟫ ≤ ⟪g, A v⟫

noncomputable def awayMax (a : ι → ℝ) (v : ι) : ℝ :=
  a v / (1 - a v)

variable {A : ι → H} {a : ι → ℝ} {g x : H} {i s v : ι} {γ : ℝ}

@[simp] theorem mem_support : i ∈ support a ↔ 0 < a i := by
  simp [support]

theorem IsWeights.support_nonempty (ha : IsWeights a) : (support a).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ha.2 ▸ one_ne_zero : ∑ i, a i ≠ 0)
  exact ⟨i, mem_support.mpr ((ha.1 i).lt_of_ne hi.symm)⟩

theorem IsWeights.le_one (ha : IsWeights a) (i : ι) : a i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => ha.1 j) (Finset.mem_univ i)).trans_eq ha.2

theorem IsWeights.barycenter_mem (ha : IsWeights a) (A : ι → H) :
    barycenter A a ∈ convexHull ℝ (Set.range A) :=
  (convex_convexHull ℝ _).sum_mem (fun i _ => ha.1 i) ha.2
    fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i)

theorem mem_convexHull_iff_exists_weights :
    x ∈ convexHull ℝ (Set.range A) ↔ ∃ a, IsWeights a ∧ barycenter A a = x := by
  classical
  constructor
  · rw [convexHull_range_eq_exists_affineCombination]
    rintro ⟨t, w, hw, hsum, rfl⟩
    refine ⟨fun i => if i ∈ t then w i else 0, ⟨?_, ?_⟩, ?_⟩
    · intro i
      dsimp only
      split
      · exact hw i ‹_›
      · exact le_rfl
    · simpa [← Finset.sum_filter] using hsum
    · simp [barycenter, ite_smul,
        Finset.affineCombination_eq_linear_combination t A w hsum]
  · rintro ⟨a, ha, rfl⟩
    exact ha.barycenter_mem A

theorem exists_fwAtom [Nonempty ι] (A : ι → H) (g : H) : ∃ s, IsFWAtom A g s :=
  Finite.exists_min fun i => ⟪g, A i⟫

theorem IsWeights.exists_awayAtom (ha : IsWeights a) (A : ι → H) (g : H) :
    ∃ v, IsAwayAtom A a g v := by
  obtain ⟨v, hv, hm⟩ := (support a).exists_max_image (fun i => ⟪g, A i⟫) ha.support_nonempty
  exact ⟨v, mem_support.mp hv, fun i hi => hm i (mem_support.mpr hi)⟩

theorem inner_barycenter (A : ι → H) (a : ι → ℝ) (g : H) :
    ⟪g, barycenter A a⟫ = ∑ i, a i * ⟪g, A i⟫ := by
  simp only [barycenter, inner_sum, real_inner_smul_right]

theorem IsFWAtom.le_barycenter (hs : IsFWAtom A g s) (ha : IsWeights a) :
    ⟪g, A s⟫ ≤ ⟪g, barycenter A a⟫ := by
  rw [inner_barycenter]
  calc
    _ = ∑ i, a i * ⟪g, A s⟫ := by rw [← Finset.sum_mul, ha.2, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (ha.1 i)

theorem IsFWAtom.le_of_mem (hs : IsFWAtom A g s) (hx : x ∈ convexHull ℝ (Set.range A)) :
    ⟪g, A s⟫ ≤ ⟪g, x⟫ := by
  obtain ⟨a, ha, rfl⟩ := mem_convexHull_iff_exists_weights.mp hx
  exact hs.le_barycenter ha

theorem IsAwayAtom.barycenter_le (hv : IsAwayAtom A a g v) (ha : IsWeights a) :
    ⟪g, barycenter A a⟫ ≤ ⟪g, A v⟫ := by
  rw [inner_barycenter]
  calc
    _ ≤ ∑ i, a i * ⟪g, A v⟫ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases (ha.1 i).eq_or_lt with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (hv.2 i h) h.le
    _ = _ := by rw [← Finset.sum_mul, ha.2, one_mul]

theorem IsWeights.awayMax_nonneg (ha : IsWeights a) (v : ι) : 0 ≤ awayMax a v :=
  div_nonneg (ha.1 v) (sub_nonneg.mpr (ha.le_one v))

theorem IsWeights.eq_one_iff_support_eq_singleton (ha : IsWeights a) (v : ι) :
    a v = 1 ↔ support a = {v} := by
  classical
  constructor
  · intro hv
    have hz : ∑ i ∈ Finset.univ.erase v, a i = 0 := by
      have h := Finset.add_sum_erase Finset.univ a (Finset.mem_univ v)
      rwa [ha.2, hv, add_eq_left] at h
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha.1 i)).mp hz
    ext i
    by_cases hi : i = v
    · simp [hi, hv]
    · simp [hi, hzero i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)]
  · intro hs
    refine Eq.trans (Finset.sum_eq_single_of_mem v (Finset.mem_univ _) ?_).symm ha.2
    intro i _ hi
    have h : i ∉ support a := by simp [hs, hi]
    exact le_antisymm (not_lt.mp (mt mem_support.mpr h)) (ha.1 i)

theorem IsWeights.awayMax_pos_iff (ha : IsWeights a) (hv : 0 < a v) :
    0 < awayMax a v ↔ support a ≠ {v} := by
  rw [awayMax, div_pos_iff_of_pos_left hv, sub_pos, lt_iff_le_and_ne,
    and_iff_right (ha.le_one v), ne_eq, ha.eq_one_iff_support_eq_singleton]

theorem IsWeights.awayMax_eq_zero_of_singleton (ha : IsWeights a) (hs : support a = {v}) :
    awayMax a v = 0 := by
  simp [awayMax, (ha.eq_one_iff_support_eq_singleton v).mpr hs]

variable [DecidableEq ι]

noncomputable def fwWeights (a : ι → ℝ) (s : ι) (γ : ℝ) (i : ι) : ℝ :=
  (1 - γ) * a i + if i = s then γ else 0

noncomputable def awayWeights (a : ι → ℝ) (v : ι) (γ : ℝ) (i : ι) : ℝ :=
  (1 + γ) * a i - if i = v then γ else 0

noncomputable def pairwiseWeights (a : ι → ℝ) (s v : ι) (γ : ℝ) (i : ι) : ℝ :=
  a i + (if i = s then γ else 0) - (if i = v then γ else 0)

theorem IsWeights.fwWeights (ha : IsWeights a) (s : ι) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsWeights (fwWeights a s γ) := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hγ1) (ha.1 i)) (ite_nonneg hγ le_rfl)
  · simp [FrankWolfe.fwWeights, Finset.sum_add_distrib, ← Finset.mul_sum, ha.2]

theorem IsWeights.awayWeights (ha : IsWeights a) (hav : a v < 1) (hγ : 0 ≤ γ)
    (hmax : γ ≤ awayMax a v) : IsWeights (awayWeights a v γ) := by
  constructor
  · intro i
    unfold FrankWolfe.awayWeights
    split
    · subst i
      linarith only [(le_div_iff₀ (sub_pos.mpr hav)).mp hmax]
    · rw [sub_zero]
      exact mul_nonneg (by positivity) (ha.1 i)
  · simp [FrankWolfe.awayWeights, Finset.sum_sub_distrib, ← Finset.mul_sum, ha.2]

theorem IsWeights.pairwiseWeights (ha : IsWeights a) (s : ι) (hγ : 0 ≤ γ)
    (hmax : γ ≤ a v) : IsWeights (pairwiseWeights a s v γ) := by
  constructor
  · intro i
    apply sub_nonneg.mpr
    refine le_trans ?_ (le_add_of_nonneg_right (ite_nonneg hγ le_rfl))
    split
    · subst i
      exact hmax
    · exact ha.1 i
  · simp [FrankWolfe.pairwiseWeights, Finset.sum_sub_distrib, Finset.sum_add_distrib, ha.2]

theorem IsWeights.awayWeights_iff (ha : IsWeights a) (hav : a v < 1) (hγ : 0 ≤ γ) :
    IsWeights (FrankWolfe.awayWeights a v γ) ↔ γ ≤ awayMax a v := by
  refine ⟨fun hw => ?_, ha.awayWeights hav hγ⟩
  have h := hw.1 v
  rw [FrankWolfe.awayWeights, ite_eq_left rfl] at h
  rw [awayMax, le_div_iff₀ (sub_pos.mpr hav)]
  linarith only [h]

theorem IsWeights.pairwiseWeights_iff (ha : IsWeights a) (hsv : s ≠ v) (hγ : 0 ≤ γ) :
    IsWeights (FrankWolfe.pairwiseWeights a s v γ) ↔ γ ≤ a v := by
  refine ⟨fun hw => ?_, ha.pairwiseWeights s hγ⟩
  simpa [FrankWolfe.pairwiseWeights, Ne.symm hsv] using hw.1 v

theorem barycenter_fwWeights (A : ι → H) (a : ι → ℝ) (s : ι) (γ : ℝ) :
    barycenter A (fwWeights a s γ) = barycenter A a + γ • (A s - barycenter A a) := by
  simp only [barycenter, fwWeights, add_smul, mul_smul, ite_smul, zero_smul,
    Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sub_smul, one_smul, smul_sub]
  abel

theorem barycenter_awayWeights (A : ι → H) (a : ι → ℝ) (v : ι) (γ : ℝ) :
    barycenter A (awayWeights a v γ) = barycenter A a + γ • (barycenter A a - A v) := by
  simp only [barycenter, awayWeights, sub_smul, mul_smul, ite_smul, zero_smul,
    Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [add_smul, one_smul, smul_sub, add_sub_assoc]

theorem barycenter_pairwiseWeights (A : ι → H) (a : ι → ℝ) (s v : ι) (γ : ℝ) :
    barycenter A (pairwiseWeights a s v γ) = barycenter A a + γ • (A s - A v) := by
  simp only [barycenter, pairwiseWeights, sub_smul, add_smul, ite_smul, zero_smul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, smul_sub, add_sub_assoc]

theorem support_fwWeights_subset (a : ι → ℝ) (s : ι) (γ : ℝ) (hγ1 : γ ≤ 1) :
    support (fwWeights a s γ) ⊆ insert s (support a) := by
  intro i hi
  rw [Finset.mem_insert, mem_support]
  refine or_iff_not_imp_left.mpr fun h => ?_
  rw [mem_support, fwWeights, ite_eq_right h, add_zero] at hi
  exact pos_of_mul_pos_right hi (sub_nonneg.mpr hγ1)

theorem support_awayWeights_subset (a : ι → ℝ) (v : ι) (γ : ℝ) (hγ : 0 ≤ γ) :
    support (awayWeights a v γ) ⊆ support a := by
  intro i hi
  rw [mem_support, awayWeights, sub_pos] at hi
  exact mem_support.mpr (pos_of_mul_pos_right ((ite_nonneg hγ le_rfl).trans_lt hi)
    (by positivity))

theorem support_awayWeights_drop (a : ι → ℝ) (v : ι) (hav : a v < 1) (ha : IsWeights a) :
    support (awayWeights a v (awayMax a v)) = (support a).erase v := by
  have hm := ha.awayMax_nonneg v
  ext i
  rw [Finset.mem_erase, mem_support, mem_support, awayWeights]
  by_cases h : i = v
  · subst i
    have he : awayMax a v * (1 - a v) = a v := div_mul_cancel₀ _ (sub_pos.mpr hav).ne'
    simp only [ite_true, ne_eq, not_true_eq_false, false_and, iff_false, not_lt]
    linarith only [he]
  · simp [h, mul_pos_iff_of_pos_left (show 0 < 1 + awayMax a v by positivity)]

theorem support_fwWeights_full (a : ι → ℝ) (s : ι) :
    support (fwWeights a s 1) = {s} := by
  ext i
  by_cases h : i = s <;> simp [fwWeights, h]

theorem IsWeights.support_pairwiseWeights_transfer (ha : IsWeights a) (s : ι) (hv : 0 < a v) :
    support (FrankWolfe.pairwiseWeights a s v (a v)) = insert s ((support a).erase v) := by
  ext i
  rw [Finset.mem_insert, Finset.mem_erase, mem_support, mem_support, FrankWolfe.pairwiseWeights]
  by_cases hi : i = s
  · subst i
    by_cases h : s = v
    · simp [h, hv]
    · simp [h, add_pos_of_nonneg_of_pos (ha.1 s) hv]
  · by_cases h : i = v
    · subst i
      simp [hi]
    · simp [hi, h]

end Optimlib.FrankWolfe
