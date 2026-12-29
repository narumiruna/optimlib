module

public import Optimlib.Algorithm.ProximalGradient
public import Optimlib.Convex.ConjugateCalculus
public import Optimlib.Convex.ConjugatePower
public import Optimlib.Convex.SeparableProx
public import Optimlib.Problem.Existence
public import Optimlib.Problem.QuadraticControl

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib

section Block

variable {H : Type*} [NormedAddCommGroup H] {r t : ℝ}

noncomputable def blockSoftThreshold [NormedSpace ℝ H] (θ : ℝ) (z : H) : H :=
  if ‖z‖ ≤ θ then 0 else (1 - θ / ‖z‖) • z

theorem blockSoftThreshold_real {θ : ℝ} (hθ : 0 ≤ θ) (z : ℝ) :
    blockSoftThreshold θ z = softThreshold θ z := by
  rw [blockSoftThreshold, Real.norm_eq_abs, softThreshold]
  by_cases h : |z| ≤ θ
  · obtain ⟨hn, hp⟩ := abs_le.mp h
    rw [ite_eq_left h, ite_eq_right (not_lt.mpr hn), ite_eq_right (not_lt.mpr hp)]
  rw [ite_eq_right h, smul_eq_mul, sub_mul, one_mul]
  rcases lt_or_ge z 0 with hz | hz
  · rw [abs_of_neg hz] at h ⊢
    rw [ite_eq_left (by linarith : z < -θ), div_neg, neg_mul, div_mul_cancel₀ _ hz.ne,
      sub_neg_eq_add]
  · rw [abs_of_nonneg hz] at h ⊢
    rw [ite_eq_right (by linarith : ¬z < -θ), ite_eq_left (not_le.mp h),
      div_mul_cancel₀ _ (hθ.trans_lt (not_le.mp h)).ne']

private theorem lowerSemicontinuous_mul_norm (r : ℝ) :
    LowerSemicontinuous (fun w : H => (↑(r * ‖w‖) : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_const.mul continuous_norm)).lowerSemicontinuous

private theorem convex_realEpigraph_mul_norm [InnerProductSpace ℝ H] (hr : 0 ≤ r) :
    Convex ℝ (realEpigraph (fun w : H => (↑(r * ‖w‖) : EReal))) :=
  convex_realEpigraph_coe_iff.mpr ((convexOn_norm convex_univ).smul hr)

variable [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem fenchelConjugate_mul_norm (hr : 0 < r) (u : H) :
    fenchelConjugate (fun w : H => (↑(r * ‖w‖) : EReal)) u =
      convexIndicator {v : H | ‖v‖ ≤ r} u := by
  have he : (fun w : H => (↑(r * ‖w‖) : EReal)) =
      fun w => (VectorNorm.euclidean H (r • w) : EReal) := by
    funext w
    change (↑(r * ‖w‖) : EReal) = ↑‖r • w‖
    rw [norm_smul, Real.norm_of_nonneg hr.le]
  rw [he, fenchelConjugate_comp_smul (fun w => (VectorNorm.euclidean H w : EReal)) hr.ne',
    fenchelConjugate_vectorNorm, dualNorm_euclidean]
  have h : VectorNorm.euclidean H (r⁻¹ • u) ≤ 1 ↔ ‖u‖ ≤ r := by
    change ‖r⁻¹ • u‖ ≤ 1 ↔ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one]
  by_cases hu : ‖u‖ ≤ r
  · rw [convexIndicator_of_mem (h.mpr hu), convexIndicator_of_mem hu]
  · rw [convexIndicator_of_notMem (mt h.mp hu), convexIndicator_of_notMem hu]

theorem mem_convexSubdiff_mul_norm_iff (hr : 0 < r) {w u : H} :
    u ∈ convexSubdiff (fun x : H => (↑(r * ‖x‖) : EReal)) w ↔
      ‖u‖ ≤ r ∧ ⟪u, w⟫ = r * ‖w‖ := by
  rw [← fenchelYoung_eq_iff (isProperFunction_coe _), fenchelConjugate_mul_norm hr]
  by_cases h : ‖u‖ ≤ r
  · rw [convexIndicator_of_mem h, add_zero, EReal.coe_eq_coe_iff, and_iff_right h]
  · rw [convexIndicator_of_notMem h, EReal.coe_add_top]
    exact iff_of_false (EReal.coe_ne_top _) fun hu => h hu.1

theorem prox_mul_norm (hr : 0 < r) (ht : 0 < t) (z : H) :
    prox (fun w : H => (↑(r * ‖w‖) : EReal)) t z = blockSoftThreshold (t * r) z := by
  rw [prox_eq_iff (isProperFunction_coe _) (convex_realEpigraph_mul_norm hr.le)
    (lowerSemicontinuous_mul_norm r) ht, mem_convexSubdiff_mul_norm_iff hr, blockSoftThreshold]
  split_ifs with h
  · rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_le_iff₀ ht]
    exact ⟨h, by simp⟩
  · have hz : 0 < ‖z‖ := (mul_pos ht hr).trans (not_le.mp h)
    have hc' : 0 ≤ 1 - t * r / ‖z‖ := sub_nonneg.mpr ((div_le_one hz).mpr (not_le.mp h).le)
    have he : t⁻¹ • (z - (1 - t * r / ‖z‖) • z) = (r / ‖z‖) • z := by
      rw [sub_smul, one_smul, sub_sub_cancel, smul_smul, ← mul_div_assoc,
        inv_mul_cancel_left₀ ht.ne']
    rw [he, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hz.le), div_mul_cancel₀ _ hz.ne',
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg hc']
    refine ⟨le_rfl, ?_⟩
    field_simp

end Block

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  {r : ι → ℝ} {t : ℝ}

noncomputable def groupLassoPenalty (r : ι → ℝ) : PiLp 2 E → EReal :=
  separableSum (fun i w => ↑(r i * ‖w‖))

theorem groupLassoPenalty_apply (r : ι → ℝ) (w : PiLp 2 E) :
    groupLassoPenalty r w = ↑(∑ i, r i * ‖w i‖) :=
  (map_sum Real.toERealAddHom (fun i => r i * ‖w i‖) Finset.univ).symm

variable (E) in
theorem isProperFunction_groupLassoPenalty (r : ι → ℝ) :
    IsProperFunction (groupLassoPenalty r : PiLp 2 E → EReal) :=
  isProperFunction_separableSum fun _ => isProperFunction_coe _

variable (E) in
theorem lowerSemicontinuous_groupLassoPenalty (r : ι → ℝ) :
    LowerSemicontinuous (groupLassoPenalty r : PiLp 2 E → EReal) :=
  lowerSemicontinuous_separableSum (fun _ => isProperFunction_coe _)
    (fun i => lowerSemicontinuous_mul_norm (r i))

variable [∀ i, InnerProductSpace ℝ (E i)]

variable (E) in
theorem convex_realEpigraph_groupLassoPenalty (hr : ∀ i, 0 ≤ r i) :
    Convex ℝ (realEpigraph (groupLassoPenalty r : PiLp 2 E → EReal)) :=
  convex_realEpigraph_separableSum (fun _ => isProperFunction_coe _)
    (fun i => convex_realEpigraph_mul_norm (hr i))

variable [∀ i, FiniteDimensional ℝ (E i)]

theorem mem_convexSubdiff_groupLassoPenalty_iff (hr : ∀ i, 0 < r i) {w u : PiLp 2 E} :
    u ∈ convexSubdiff (groupLassoPenalty r) w ↔
      ∀ i, ‖u i‖ ≤ r i ∧ ⟪u i, w i⟫ = r i * ‖w i‖ := by
  rw [groupLassoPenalty, mem_convexSubdiff_separableSum_iff (fun _ => isProperFunction_coe _)]
  exact forall_congr' fun i => mem_convexSubdiff_mul_norm_iff (hr i)

theorem fenchelConjugate_groupLassoPenalty (hr : ∀ i, 0 < r i) (u : PiLp 2 E) :
    fenchelConjugate (groupLassoPenalty r) u =
      convexIndicator {v : PiLp 2 E | ∀ i, ‖v i‖ ≤ r i} u := by
  refine (fenchelConjugate_separable_sum (fun i =>
    isProperFunction_coe (fun w : E i => r i * ‖w‖)) u).trans ?_
  by_cases h : ∀ i, ‖u i‖ ≤ r i
  · rw [convexIndicator_of_mem h]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [fenchelConjugate_mul_norm (hr i), convexIndicator_of_mem (h i)]
  · rw [convexIndicator_of_notMem h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    have hle (j : ι) (_ : j ∈ Finset.univ) :
        0 ≤ fenchelConjugate (fun w : E j => (↑(r j * ‖w‖) : EReal)) (u j) := by
      simpa using inner_sub_le_fenchelConjugate (fun w : E j => (↑(r j * ‖w‖) : EReal)) 0 (u j)
    have hu := Finset.single_le_sum hle (Finset.mem_univ i)
    rw [fenchelConjugate_mul_norm (hr i), convexIndicator_of_notMem hi] at hu
    exact top_unique hu

theorem prox_groupLassoPenalty_apply (hr : ∀ i, 0 < r i) (ht : 0 < t) (z : PiLp 2 E) (i : ι) :
    prox (groupLassoPenalty r) t z i = blockSoftThreshold (t * r i) (z i) := by
  rw [groupLassoPenalty, prox_separableSum_apply (fun _ => isProperFunction_coe _)
    (fun j => convex_realEpigraph_mul_norm (hr j).le)
    (fun j => lowerSemicontinuous_mul_norm (r j)) ht, prox_mul_norm (hr i) ht]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  (B : PiLp 2 E →L[ℝ] K) (b : K)

noncomputable def groupLassoObjective (r : ι → ℝ) (w : PiLp 2 E) : ℝ :=
  ‖B w - b‖ ^ 2 / 2 + ∑ i, r i * ‖w i‖

theorem exists_groupLasso_minimizer (hr : ∀ i, 0 < r i) :
    ∃ p, IsMinOn (groupLassoObjective B b r) univ p := by
  obtain ⟨c, hc, hmin⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ r i := by
    cases isEmpty_or_nonempty ι with
    | inl h => exact ⟨1, one_pos, isEmptyElim⟩
    | inr h =>
      obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
      exact ⟨r i, hr i, fun j => hi j (Finset.mem_univ j)⟩
  have hle (w : PiLp 2 E) : c * ‖w‖ ≤ groupLassoObjective B b r w := by
    have hw : ‖w‖ ≤ ∑ i, ‖w i‖ := by
      apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    refine le_add_of_nonneg_of_le (by positivity) ((mul_le_mul_of_nonneg_left hw hc.le).trans ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmin i) (norm_nonneg _)
  have hcont : Continuous (groupLassoObjective B b r) := by
    unfold groupLassoObjective
    fun_prop
  obtain ⟨p, hp⟩ := minimizers_nonempty_of_coercive isClosed_univ univ_nonempty
    hcont.continuousOn.lowerSemicontinuousOn
    (Filter.tendsto_atTop_mono hle ((tendsto_norm_cobounded_atTop.const_mul_atTop hc).mono_left
      inf_le_left))
  exact ⟨p, hp.2⟩

variable [CompleteSpace K]

theorem groupLasso_gap_le (hr : ∀ i, 0 < r i) (ht : 0 < t) (htB : t * ‖B‖ ^ 2 ≤ 1)
    {p : PiLp 2 E} (hp : IsMinOn (groupLassoObjective B b r) univ p) {x : ℕ → PiLp 2 E}
    (hstep : ∀ k i, x (k + 1) i = blockSoftThreshold (t * r i)
      (x k i - t • B.adjoint (B (x k) - b) i)) {k : ℕ} (hk : 0 < k) :
    groupLassoObjective B b r (x k) - groupLassoObjective B b r p ≤
      ‖x 0 - p‖ ^ 2 / (2 * t * k) := by
  have he : compositeValue (tikhonov B b 0) (groupLassoPenalty r) = groupLassoObjective B b r := by
    funext w
    simp [compositeValue, groupLassoPenalty_apply, groupLassoObjective, tikhonov, quadraticTracking,
      halfSquaredDist]
  rw [← he] at hp ⊢
  refine proximalGradient_gap_le (strongConvexOn_zero.mp (strongConvexOn_tikhonov B b 0))
    (fun w => (hasGradientAt_tikhonov B b 0 w).differentiableAt)
    (lipschitzWith_gradient_tikhonov B b le_rfl) (isProperFunction_groupLassoPenalty E r)
    (convex_realEpigraph_groupLassoPenalty E fun i => (hr i).le)
    (lowerSemicontinuous_groupLassoPenalty E r) ht ?_ ⟨?_, fun _ _ => hp (mem_univ _)⟩ ?_ hk
  · change (‖B‖ ^ 2 + 0) * t ≤ 1
    rwa [add_zero, mul_comm]
  · rw [mem_effectiveDomain, groupLassoPenalty_apply]
    exact EReal.coe_ne_top _
  · intro j
    apply PiLp.ext
    intro i
    rw [prox_groupLassoPenalty_apply hr ht, (hasGradientAt_tikhonov B b 0 _).gradient,
      zero_smul, add_zero, ← map_sub, PiLp.sub_apply, PiLp.smul_apply]
    exact hstep j i

end Optimlib
