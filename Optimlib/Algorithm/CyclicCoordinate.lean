module

public import Optimlib.Algorithm.BlockCoordinate
public import Optimlib.Algorithm.ProximalErrorBound

@[expose] public section

set_option autoImplicit false

open Metric
open scoped NNReal RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

noncomputable def cyclicPrefix (f : PiLp 2 E → ℝ) (g : ∀ i, E i → EReal) (t : ℝ)
    (σ : Fin (Fintype.card ι) ≃ ι) (x : PiLp 2 E) : ℕ → PiLp 2 E
  | 0 => x
  | k + 1 => if h : k < Fintype.card ι then
      blockCoordinateStep f g t (cyclicPrefix f g t σ x k) (σ ⟨k, h⟩)
    else cyclicPrefix f g t σ x k

noncomputable def cyclicSweep (f : PiLp 2 E → ℝ) (g : ∀ i, E i → EReal) (t : ℝ)
    (σ : Fin (Fintype.card ι) ≃ ι) (x : PiLp 2 E) : PiLp 2 E :=
  cyclicPrefix f g t σ x (Fintype.card ι)

noncomputable def cyclicSweepEnergy (f : PiLp 2 E → ℝ) (g : ∀ i, E i → EReal) (t : ℝ)
    (σ : Fin (Fintype.card ι) ≃ ι) (x : PiLp 2 E) : ℝ :=
  ∑ k ∈ Finset.range (Fintype.card ι),
    ‖cyclicPrefix f g t σ x (k + 1) - cyclicPrefix f g t σ x k‖ ^ 2

noncomputable def cyclicSweepConstant (ι : Type*) [Fintype ι] (t : ℝ) (L : ℝ≥0) : ℝ :=
  t⁻¹ + Real.sqrt (Fintype.card ι) * L

noncomputable def cyclicCoordinate (f : PiLp 2 E → ℝ) (g : ∀ i, E i → EReal) (t : ℝ)
    (σ : Fin (Fintype.card ι) ≃ ι) (x : PiLp 2 E) : ℕ → PiLp 2 E
  | 0 => x
  | k + 1 => cyclicSweep f g t σ (cyclicCoordinate f g t σ x k)

variable {f : PiLp 2 E → ℝ} {g : ∀ i, E i → EReal} {t : ℝ} {L : ℝ≥0}
  (σ : Fin (Fintype.card ι) ≃ ι) (x : PiLp 2 E)

theorem cyclicPrefix_succ {k : ℕ} (hk : k < Fintype.card ι) :
    cyclicPrefix f g t σ x (k + 1) =
      blockCoordinateStep f g t (cyclicPrefix f g t σ x k) (σ ⟨k, hk⟩) := by
  rw [cyclicPrefix, dite_eq_left hk]

theorem cyclicPrefix_apply (k : ℕ) (i : ι) :
    cyclicPrefix f g t σ x k i = if (σ.symm i).val < k then
      let y := cyclicPrefix f g t σ x (σ.symm i).val
      prox (g i) t (y i - t • gradient f y i)
    else x i := by
  induction k with
  | zero => simp [cyclicPrefix]
  | succ k ih =>
    by_cases hk : k < Fintype.card ι
    · rw [cyclicPrefix_succ σ x hk, blockCoordinateStep]
      by_cases hi : i = σ ⟨k, hk⟩
      · subst i
        simp
      · rw [blockReplace_apply_of_ne _ _ hi, ih]
        have hne : (σ.symm i).val ≠ k := fun he => hi
          ((σ.apply_symm_apply i).symm.trans (congrArg σ (Fin.ext he)))
        simp only [show (σ.symm i).val < k + 1 ↔ (σ.symm i).val < k by omega]
    · rw [cyclicPrefix, dite_eq_right hk, ih, ite_eq_left (by omega), ite_eq_left (by omega)]

theorem cyclicSweep_apply (i : ι) :
    cyclicSweep f g t σ x i =
      prox (g i) t (x i - t • gradient f (cyclicPrefix f g t σ x (σ.symm i).val) i) := by
  rw [cyclicSweep, cyclicPrefix_apply, ite_eq_left (σ.symm i).isLt]
  dsimp only
  rw [cyclicPrefix_apply, ite_eq_right (lt_irrefl _)]

theorem cyclicSweepEnergy_eq :
    cyclicSweepEnergy f g t σ x = ‖cyclicSweep f g t σ x - x‖ ^ 2 := by
  rw [cyclicSweepEnergy, ← Fin.sum_univ_eq_sum_range, PiLp.norm_sq_eq_of_L2,
    ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cyclicPrefix_succ σ x i.isLt, blockCoordinateStep, norm_blockReplace_sub,
    PiLp.sub_apply, cyclicSweep_apply, σ.symm_apply_apply]
  rw [cyclicPrefix_apply σ x i.val (σ i), σ.symm_apply_apply, ite_eq_right (lt_irrefl _)]

theorem norm_cyclicSweep_sub_prefix_le (k : ℕ) :
    ‖cyclicSweep f g t σ x - cyclicPrefix f g t σ x k‖ ≤ ‖cyclicSweep f g t σ x - x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [PiLp.sub_apply, PiLp.sub_apply, cyclicPrefix_apply]
  split
  · rw [cyclicSweep, cyclicPrefix_apply, ite_eq_left (σ.symm i).isLt]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg _
  · exact le_rfl

private theorem reciprocal_step {a b K M : ℝ} (n : ℕ) (hK : 0 ≤ K) (hM : 2 * K ≤ M)
    (ha : a ≤ M / (n + 1)) (h : b ^ 2 ≤ K * (a - b)) : b ≤ M / (n + 1 + 1) := by
  rw [le_div_iff₀ (by positivity)] at ha ⊢
  by_contra! hlt
  have hb : 0 < b := pos_of_mul_pos_left (lt_of_le_of_lt (by linarith) hlt) (by positivity)
  have hk : K < b * (n + 1) := by linarith only [hM, hlt, mul_nonneg hb.le (Nat.cast_nonneg n)]
  have h₁ := mul_le_mul_of_nonneg_left (show (a - b) * (n + 1) ≤ b by linarith only [ha, hlt]) hK
  linarith only [h₁, mul_lt_mul_of_pos_right hk hb,
    mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ n + 1 by positivity)]

private theorem geometric_step {a b t C d α : ℝ} (ht : 0 < t) (hC : 0 < C) (hα : 0 < α)
    (hab : b ≤ a) (hq : α * d ^ 2 / 2 ≤ b) (h : b ^ 2 ≤ 2 * t * C ^ 2 * d ^ 2 * (a - b)) :
    b ≤ 1 / (1 + α / (4 * t * C ^ 2)) * a := by
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  rcases (show 0 ≤ b from le_trans (by positivity) hq).eq_or_lt with hb | hb
  · rwa [← hb, zero_mul, hb]
  rw [mul_add, mul_one, mul_div_assoc', ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hb
  linarith only [mul_le_mul_of_nonneg_left h hα.le, mul_le_mul_of_nonneg_right hq
    (mul_nonneg (show 0 ≤ 4 * t * C ^ 2 by positivity) (sub_nonneg.mpr hab))]

section Estimates

variable (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
  (hL : LipschitzWith L (gradient f)) (hg : ∀ i, IsProperFunction (g i))
  (hgc : ∀ i, Convex ℝ (realEpigraph (g i))) (hgl : ∀ i, LowerSemicontinuous (g i))
  (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)

include hc hd hL hg hgc hgl ht in
theorem cyclicSweep_subgradient :
    ∃ v ∈ convexSubdiff (compositeObjective f (separableSum g)) (cyclicSweep f g t σ x),
      ‖v‖ ≤ cyclicSweepConstant ι t L * Real.sqrt (cyclicSweepEnergy f g t σ x) := by
  let y := cyclicSweep f g t σ x
  let z : PiLp 2 E := WithLp.toLp 2 fun i => gradient f (cyclicPrefix f g t σ x (σ.symm i).val) i
  refine ⟨t⁻¹ • (x - y) + (gradient f y - z), ?_, ?_⟩
  · rw [mem_convexSubdiff_compositeObjective_iff hc hd (isProperFunction_separableSum hg)
      (convex_realEpigraph_separableSum hg hgc), add_sub_assoc, sub_right_comm (gradient f y),
      sub_self, zero_sub, ← sub_eq_add_neg, mem_convexSubdiff_separableSum_iff hg]
    intro i
    change t⁻¹ • (x i - y i) - z i ∈ convexSubdiff (g i) (y i)
    have h := prox_mem_convexSubdiff (hg i) (hgc i) (hgl i) ht (x i - t • z i)
    rw [sub_right_comm, smul_sub, inv_smul_smul₀ ht.ne'] at h
    unfold y
    rw [cyclicSweep_apply]
    exact h
  · have hz : ‖gradient f y - z‖ ≤ Real.sqrt (Fintype.card ι) * ((L : ℝ) * ‖y - x‖) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
      refine (Finset.sum_le_sum (s := Finset.univ)
        (g := fun _ : ι => ((L : ℝ) * ‖y - x‖) ^ 2) ?_).trans (by simp)
      intro i _
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (PiLp.norm_apply_le
        (gradient f y - gradient f (cyclicPrefix f g t σ x (σ.symm i).val)) i).trans
          ((hL.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left
            (norm_cyclicSweep_sub_prefix_le σ x _) L.coe_nonneg))
    rw [cyclicSweepEnergy_eq, Real.sqrt_sq (norm_nonneg _)]
    refine (norm_add_le _ _).trans ((add_le_add le_rfl hz).trans ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev x, cyclicSweepConstant,
      add_mul, mul_assoc]

include hg hgc hgl ht in
theorem cyclicPrefix_mem (hx : x ∈ effectiveDomain (separableSum g)) (k : ℕ) :
    cyclicPrefix f g t σ x k ∈ effectiveDomain (separableSum g) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [cyclicPrefix]
    split
    · exact blockCoordinateStep_mem hg hgc hgl ht ih _
    · exact ih

include hd hL hg hgc hgl ht hLt

theorem cyclicSweep_descent (hx : x ∈ effectiveDomain (separableSum g)) :
    cyclicSweepEnergy f g t σ x / (2 * t) ≤
      compositeValue f (separableSum g) x -
        compositeValue f (separableSum g) (cyclicSweep f g t σ x) := by
  let F := compositeValue f (separableSum g)
  rw [cyclicSweepEnergy, Finset.sum_div]
  refine (Finset.sum_le_sum (g := fun k =>
    F (cyclicPrefix f g t σ x k) - F (cyclicPrefix f g t σ x (k + 1))) ?_).trans ?_
  · intro k hk
    rw [cyclicPrefix_succ σ x (Finset.mem_range.mp hk)]
    exact blockCoordinateStep_descent hd hL hg hgc hgl ht hLt
      (cyclicPrefix_mem σ x hg hgc hgl ht hx k) _
  · rw [Finset.sum_range_sub' (fun k => F (cyclicPrefix f g t σ x k)), cyclicPrefix]
    exact le_rfl

theorem cyclicSweep_le (hx : x ∈ effectiveDomain (separableSum g)) :
    compositeValue f (separableSum g) (cyclicSweep f g t σ x) ≤
      compositeValue f (separableSum g) x := by
  apply sub_nonneg.mp
  refine le_trans ?_ (cyclicSweep_descent σ x hd hL hg hgc hgl ht hLt hx)
  rw [cyclicSweepEnergy_eq]
  positivity

variable {p : PiLp 2 E} {R c α : ℝ}

theorem cyclicCoordinate_mem_sublevel (hx : x ∈ compositeSublevel f (separableSum g) c)
    (k : ℕ) : cyclicCoordinate f g t σ x k ∈ compositeSublevel f (separableSum g) c := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [cyclicCoordinate]
    exact ⟨cyclicPrefix_mem σ _ hg hgc hgl ht ih.1 _,
      (cyclicSweep_le σ _ hd hL hg hgc hgl ht hLt ih.1).trans ih.2⟩

include hc

theorem cyclicSweep_gap_sq_le
    (hp : p ∈ minimizers (compositeValue f (separableSum g)) (effectiveDomain (separableSum g)))
    (hx : x ∈ effectiveDomain (separableSum g))
    (hR : infDist (cyclicSweep f g t σ x)
      (minimizers (compositeValue f (separableSum g)) (effectiveDomain (separableSum g))) ≤ R) :
    let F := compositeValue f (separableSum g)
    let y := cyclicSweep f g t σ x
    (F y - F p) ^ 2 ≤ 2 * t * cyclicSweepConstant ι t L ^ 2 * R ^ 2 * (F x - F y) := by
  intro F y
  have hy : y ∈ effectiveDomain (separableSum g) := cyclicPrefix_mem σ x hg hgc hgl ht hx _
  have hproper := isProperFunction_separableSum hg
  obtain ⟨z, hz, he⟩ := exists_nearest_composite_minimizer hd.continuous hproper
    (lowerSemicontinuous_separableSum hg hgl) ⟨p, hp⟩ y
  obtain ⟨v, hv, hvle⟩ := cyclicSweep_subgradient σ x hc hd hL hg hgc hgl ht
  have h := hv.2.2 z
  rw [compositeObjective_eq_coe_compositeValue hproper hy,
    compositeObjective_eq_coe_compositeValue hproper hz.1, ← EReal.coe_add,
    EReal.coe_le_coe_iff, eq_of_mem_minimizers hz hp, ← neg_sub y z, inner_neg_right] at h
  rw [he, dist_eq_norm] at hR
  have hgap : F y - F p ≤ cyclicSweepConstant ι t L *
      Real.sqrt (cyclicSweepEnergy f g t σ x) * R := by
    refine le_trans (b := ⟪v, y - z⟫) ?_ ((real_inner_le_norm _ _).trans
      (mul_le_mul hvle hR (norm_nonneg _) ((norm_nonneg _).trans hvle)))
    unfold F
    linarith only [h]
  have hD := (div_le_iff₀ (by positivity)).mp (cyclicSweep_descent σ x hd hL hg hgc hgl ht hLt hx)
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (hp.2 hy)) hgap 2).trans ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by rw [cyclicSweepEnergy_eq]; positivity)]
  calc
    _ ≤ cyclicSweepConstant ι t L ^ 2 * ((F x - F y) * (2 * t)) * R ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

theorem cyclicCoordinate_gap_le
    (hp : p ∈ minimizers (compositeValue f (separableSum g)) (effectiveDomain (separableSum g)))
    (hx : x ∈ effectiveDomain (separableSum g))
    (hR : ∀ z ∈ compositeSublevel f (separableSum g) (compositeValue f (separableSum g) x),
      infDist z (minimizers (compositeValue f (separableSum g)) (effectiveDomain (separableSum g))) ≤ R)
    (k : ℕ) :
    let F := compositeValue f (separableSum g)
    F (cyclicCoordinate f g t σ x k) - F p ≤
      max (F x - F p) (4 * t * cyclicSweepConstant ι t L ^ 2 * R ^ 2) / (k + 1) := by
  intro F
  induction k with
  | zero => simp [cyclicCoordinate]
  | succ k ih =>
    have hm := cyclicCoordinate_mem_sublevel (c := F x) σ x hd hL hg hgc hgl ht hLt ⟨hx, le_rfl⟩
    have h := cyclicSweep_gap_sq_le σ _ hc hd hL hg hgc hgl ht hLt hp (hm k).1
      (hR _ (hm (k + 1)))
    rw [Nat.cast_succ]
    apply reciprocal_step (K := 2 * t * cyclicSweepConstant ι t L ^ 2 * R ^ 2) k
      (by positivity) _ ih
    · rw [sub_sub_sub_cancel_right]
      exact h
    · exact le_max_of_le_right (by apply le_of_eq; ring)

theorem HasCompositeQuadraticGrowth.cyclicSweep_gap_le
    (hq : HasCompositeQuadraticGrowth f (separableSum g) p α c) (hα : 0 < α)
    (hx : x ∈ compositeSublevel f (separableSum g) c) :
    let F := compositeValue f (separableSum g)
    F (cyclicSweep f g t σ x) - F p ≤
      1 / (1 + α / (4 * t * cyclicSweepConstant ι t L ^ 2)) * (F x - F p) := by
  intro F
  have hdsc := cyclicSweep_le σ x hd hL hg hgc hgl ht hLt hx.1
  have hy := hq.2 (cyclicSweep f g t σ x)
    ⟨cyclicPrefix_mem σ x hg hgc hgl ht hx.1 _, hdsc.trans hx.2⟩
  apply geometric_step ht (by unfold cyclicSweepConstant; positivity) hα
    (sub_le_sub_right hdsc _) hy
  rw [sub_sub_sub_cancel_right]
  exact cyclicSweep_gap_sq_le σ x hc hd hL hg hgc hgl ht hLt hq.1 hx.1 le_rfl

theorem HasCompositeQuadraticGrowth.cyclicCoordinate_gap_le
    (hq : HasCompositeQuadraticGrowth f (separableSum g) p α c) (hα : 0 < α)
    (hx : x ∈ compositeSublevel f (separableSum g) c) (k : ℕ) :
    let F := compositeValue f (separableSum g)
    F (cyclicCoordinate f g t σ x k) - F p ≤
      (1 / (1 + α / (4 * t * cyclicSweepConstant ι t L ^ 2))) ^ k * (F x - F p) := by
  intro F
  induction k with
  | zero => rw [cyclicCoordinate, pow_zero, one_mul]
  | succ k ih =>
    rw [cyclicCoordinate, pow_succ', mul_assoc]
    exact (hq.cyclicSweep_gap_le σ _ hc hd hL hg hgc hgl ht hLt hα
      (cyclicCoordinate_mem_sublevel σ x hd hL hg hgc hgl ht hLt hx k)).trans
        (mul_le_mul_of_nonneg_left ih (by positivity))

end Estimates

end Optimlib
