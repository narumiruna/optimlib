module

public import Optimlib.Algorithm.PrimalDualSplitting
import Optimlib.Algorithm.DouglasRachford
import Optimlib.Convex.Smoothness

@[expose] public section

set_option autoImplicit false

open Filter
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {A : H →L[ℝ] K} {τ σ α : ℝ}

noncomputable def primalDualEnergy (A : H →L[ℝ] K) (τ σ : ℝ) (x : H) (y : K) : ℝ :=
  τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2 - 2 * ⟪A x, y⟫

theorem primalDualEnergy_le (A : H →L[ℝ] K) (τ σ : ℝ) (x : H) (y : K) :
    primalDualEnergy A τ σ x y ≤
      (τ⁻¹ + ‖A‖) * ‖x‖ ^ 2 + (σ⁻¹ + ‖A‖) * ‖y‖ ^ 2 := by
  have hi := (neg_le_abs ⟪A x, y⟫).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg y)))
  unfold primalDualEnergy
  linarith only [hi, mul_nonneg (norm_nonneg A) (sq_nonneg (‖x‖ - ‖y‖))]

theorem primalDualEnergy_lower_bound (hσ : 0 < σ) (hlt : α < τ⁻¹ - σ * ‖A‖ ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : H) (y : K),
      c * ‖(x, y)‖ ^ 2 + α * ‖x‖ ^ 2 ≤ primalDualEnergy A τ σ x y := by
  obtain ⟨r, hr, hr'⟩ := exists_between (show σ * ‖A‖ ^ 2 < τ⁻¹ - α by linarith)
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
  have hy : ‖A‖ ^ 2 / r < σ⁻¹ := by
    rw [div_lt_iff₀ hr0, ← div_eq_inv_mul, lt_div_iff₀' hσ]
    exact hr
  let c := min (τ⁻¹ - α - r) (σ⁻¹ - ‖A‖ ^ 2 / r)
  have hc : 0 < c := lt_min (sub_pos.mpr hr') (sub_pos.mpr hy)
  refine ⟨c, hc, fun x y => ?_⟩
  have hi := (real_inner_le_norm (A x) y).trans
    (mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg y))
  have hu : 2 * ⟪A x, y⟫ ≤ r * ‖x‖ ^ 2 + ‖A‖ ^ 2 / r * ‖y‖ ^ 2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hi hr0.le, sq_nonneg (r * ‖x‖ - ‖A‖ * ‖y‖)]
  have hm : ‖(x, y)‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [Prod.norm_def]
    rcases max_choice ‖x‖ ‖y‖ with he | he <;> rw [he] <;> linarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  unfold primalDualEnergy
  linarith only [hu, mul_le_mul_of_nonneg_left hm hc.le,
    mul_le_mul_of_nonneg_right (show c ≤ τ⁻¹ - α - r from min_le_left _ _) (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_right (show c ≤ σ⁻¹ - ‖A‖ ^ 2 / r from min_le_right _ _) (sq_nonneg ‖y‖)]

theorem primalDualEnergy_nonneg (hσ : 0 < σ) (hlt : 0 < τ⁻¹ - σ * ‖A‖ ^ 2) (x : H) (y : K) :
    0 ≤ primalDualEnergy A τ σ x y := by
  obtain ⟨c, hc, h⟩ := primalDualEnergy_lower_bound hσ hlt
  exact le_trans (by positivity) (h x y)

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]

structure IsPrimalDualProblem (f : H → EReal) (g : K → EReal) (h : H → ℝ) (L : ℝ≥0) : Prop where
  proper_f : IsProperFunction f
  convex_f : Convex ℝ (realEpigraph f)
  closed_f : LowerSemicontinuous f
  proper_g : IsProperFunction g
  convex_g : Convex ℝ (realEpigraph g)
  closed_g : LowerSemicontinuous g
  convex_h : ConvexOn ℝ Set.univ h
  differentiable_h : Differentiable ℝ h
  lipschitz_grad : LipschitzWith L (gradient h)

variable {f : H → EReal} {g : K → EReal} {h : H → ℝ} {L : ℝ≥0}
  {x p a : H} {y q b : K}

private theorem primalDualEnergy_identity (A : H →L[ℝ] K) (τ σ : ℝ) (x p a d : H) (y q b : K) :
    primalDualEnergy A τ σ (x - a) (y - b) - primalDualEnergy A τ σ (p - a) (q - b) -
      primalDualEnergy A τ σ (x - p) (y - q) =
    2 * (⟪τ⁻¹ • (x - p) - (d + A.adjoint y), p - a⟫ + ⟪d, p - a⟫ +
      ⟪σ⁻¹ • (y - q) + A ((2 : ℝ) • p - x), q - b⟫ + ⟪A p, b⟫ - ⟪A a, q⟫) := by
  unfold primalDualEnergy
  rw [← sub_add_sub_cancel x p a, ← sub_add_sub_cancel y q b, norm_add_sq_real, norm_add_sq_real,
    inner_sub_left _ (d + A.adjoint y), inner_add_left d,
    real_inner_comm _ (A.adjoint y), A.adjoint_inner_right]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_sub_left, inner_add_right,
    inner_sub_right, real_inner_smul_left]
  ring

theorem IsPrimalDualStep.mem (hs : IsPrimalDualStep f g h A τ σ x y p q)
    (hd : IsPrimalDualProblem f g h L) (hτ : 0 < τ) (hσ : 0 < σ) :
    p ∈ effectiveDomain f ∧ q ∈ effectiveDomain (fenchelConjugate g) := by
  have hh := (isPrimalDualStep_iff hd.proper_f hd.convex_f hd.closed_f hd.proper_g hd.convex_g
    hd.closed_g hτ hσ).mp hs
  exact ⟨hh.1.1, hh.2.1⟩

theorem IsPrimalDualStep.linearized_le (hs : IsPrimalDualStep f g h A τ σ x y p q)
    (hd : IsPrimalDualProblem f g h L) (hτ : 0 < τ) (hσ : 0 < σ)
    (ha : a ∈ effectiveDomain f) (hb : b ∈ effectiveDomain (fenchelConjugate g)) :
    2 * ((f p).toReal - (f a).toReal + ⟪gradient h x, p - a⟫ +
      ((fenchelConjugate g q).toReal - (fenchelConjugate g b).toReal) + ⟪A p, b⟫ - ⟪A a, q⟫) ≤
      primalDualEnergy A τ σ (x - a) (y - b) - primalDualEnergy A τ σ (p - a) (q - b) -
        primalDualEnergy A τ σ (x - p) (y - q) := by
  obtain ⟨hp, hq⟩ := (isPrimalDualStep_iff hd.proper_f hd.convex_f hd.closed_f hd.proper_g
    hd.convex_g hd.closed_g hτ hσ).mp hs
  have hu := (mem_convexSubdiff_iff_on_domain hd.proper_f hp.1).mp hp a ha
  have hv := (mem_convexSubdiff_iff_on_domain (hd.proper_g.fenchelConjugate hd.convex_g hd.closed_g)
    hq.1).mp hq b hb
  rw [← neg_sub p a, inner_neg_right] at hu
  rw [← neg_sub q b, inner_neg_right] at hv
  rw [primalDualEnergy_identity A τ σ x p a (gradient h x)]
  linarith only [hu, hv]

private theorem primalDual_gradient_lower (hc : ConvexOn ℝ Set.univ h)
    (hd : Differentiable ℝ h) (hl : LipschitzWith L (gradient h)) (x a p : H) :
    -((L : ℝ) / 2) * ‖x - p‖ ^ 2 ≤ 2 * ⟪gradient h x - gradient h a, p - a⟫ := by
  rcases eq_or_lt_of_le (show 0 ≤ L from zero_le) with he | hL
  · subst L
    rw [(LipschitzWith.zero_iff _).mp hl x a]
    simp
  have hL' := NNReal.coe_pos.mpr hL
  have hg := gradient_cocoercive_of_convexOn hc hd hL hl x a
  have hi := mul_le_mul_of_nonneg_left (real_inner_le_norm (gradient h x - gradient h a) (x - p))
    hL'.le
  rw [← sub_sub_sub_cancel_left a p x, inner_sub_right]
  apply le_of_mul_le_mul_left _ hL'
  linarith only [hg, hi, sq_nonneg (2 * ‖gradient h x - gradient h a‖ - L * ‖x - p‖)]

theorem IsPrimalDualStep.decrease (hs : IsPrimalDualStep f g h A τ σ x y p q)
    (hd : IsPrimalDualProblem f g h L) (hτ : 0 < τ) (hσ : 0 < σ) (hab : IsFenchelSaddle f g h A a b) :
    primalDualEnergy A τ σ (p - a) (q - b) + primalDualEnergy A τ σ (x - p) (y - q) -
      (L : ℝ) / 2 * ‖x - p‖ ^ 2 ≤ primalDualEnergy A τ σ (x - a) (y - b) := by
  have hstep := hs.linearized_le hd hτ hσ hab.1 hab.2.1
  obtain ⟨hp, hq⟩ := hs.mem hd hτ hσ
  obtain ⟨hu, hv⟩ := (isFenchelSaddle_iff hd.proper_f hd.convex_f hd.proper_g hd.convex_h
    hd.differentiable_h).mp hab
  have hf := (mem_convexSubdiff_iff_on_domain hd.proper_f hu.1).mp hu p hp
  have hg := (mem_convexSubdiff_iff_on_domain (hd.proper_g.fenchelConjugate hd.convex_g hd.closed_g)
    hv.1).mp hv q hq
  rw [inner_neg_left, inner_add_left, real_inner_comm _ (A.adjoint b),
    A.adjoint_inner_right, map_sub, inner_sub_left] at hf
  rw [inner_sub_right] at hg
  have hgrad := primalDual_gradient_lower hd.convex_h hd.differentiable_h hd.lipschitz_grad x a p
  rw [inner_sub_left] at hgrad
  linarith only [hstep, hf, hg, hgrad]

variable {u : ℕ → H} {v : ℕ → K}

theorem IsPrimalDualOrbit.energy_antitone (hs : IsPrimalDualOrbit f g h A τ σ u v)
    (hd : IsPrimalDualProblem f g h L) (hτ : 0 < τ) (hσ : 0 < σ)
    (hlt : (L : ℝ) / 2 < τ⁻¹ - σ * ‖A‖ ^ 2) (hab : IsFenchelSaddle f g h A a b) :
    Antitone fun n => primalDualEnergy A τ σ (u n - a) (v n - b) := by
  obtain ⟨c, hc, h⟩ := primalDualEnergy_lower_bound hσ hlt
  apply antitone_nat_of_succ_le
  intro n
  have hi := h (u n - u (n + 1)) (v n - v (n + 1))
  linarith only [(hs n).decrease hd hτ hσ hab, hi,
    mul_nonneg hc.le (sq_nonneg ‖(u n - u (n + 1), v n - v (n + 1))‖)]

theorem IsPrimalDualOrbit.tendsto_increment (hs : IsPrimalDualOrbit f g h A τ σ u v)
    (hd : IsPrimalDualProblem f g h L) (hτ : 0 < τ) (hσ : 0 < σ)
    (hlt : (L : ℝ) / 2 < τ⁻¹ - σ * ‖A‖ ^ 2) (hab : IsFenchelSaddle f g h A a b) :
    Tendsto (fun n => (u (n + 1), v (n + 1)) - (u n, v n)) atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := primalDualEnergy_lower_bound hσ hlt
  have hpos : 0 < τ⁻¹ - σ * ‖A‖ ^ 2 := lt_of_le_of_lt (by positivity) hlt
  have ht : Tendsto (fun n => c * ‖(u n, v n) - (u (n + 1), v (n + 1))‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_zero_of_telescope (v := fun n => primalDualEnergy A τ σ (u n - a) (v n - b))
      (fun n => primalDualEnergy_nonneg hσ hpos _ _) (fun _ => by positivity) (fun n => ?_)
    rw [Prod.mk_sub_mk]
    linarith only [(hs n).decrease hd hτ hσ hab, h (u n - u (n + 1)) (v n - v (n + 1))]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [mul_div_cancel_left₀ _ hc.ne', zero_div, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_zero, norm_sub_rev (u _, v _) (u (_ + 1), v (_ + 1))] using (ht.div_const c).sqrt

private theorem primalDual_subseq_saddle (hs : IsPrimalDualOrbit f g h A τ σ u v)
    (hd : IsPrimalDualProblem f g h L) (hτ : 0 < τ) (hσ : 0 < σ)
    (hi : Tendsto (fun n => (u (n + 1), v (n + 1)) - (u n, v n)) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hl : Tendsto (fun n => (u (φ n), v (φ n))) atTop (𝓝 (a, b))) :
    IsFenchelSaddle f g h A a b := by
  have hl' : Tendsto (fun n => (u (φ n + 1), v (φ n + 1))) atTop (𝓝 (a, b)) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      (hi.comp hφ.tendsto_atTop).add hl
  have hf := (isFirmlyNonexpansive_prox hd.proper_f hd.convex_f hd.closed_f hτ).lipschitz.continuous
  have hg := (isFirmlyNonexpansive_prox (hd.proper_g.fenchelConjugate hd.convex_g hd.closed_g)
    (convex_realEpigraph_fenchelConjugate g) (lowerSemicontinuous_fenchelConjugate g)
    hσ).lipschitz.continuous
  apply (isPrimalDualStep_self_iff hd.proper_f hd.convex_f hd.closed_f hd.proper_g hd.convex_g
    hd.closed_g hd.convex_h hd.differentiable_h hτ hσ).mp
  constructor
  · have hgrad := (hd.lipschitz_grad.continuous.tendsto _).comp hl.fst_nhds
    have hy := (A.adjoint.continuous.tendsto _).comp hl.snd_nhds
    have ht := (hf.tendsto _).comp (hl.fst_nhds.sub ((hgrad.add hy).const_smul τ))
    exact tendsto_nhds_unique hl'.fst_nhds (ht.congr' (.of_forall fun n => (hs (φ n)).1.symm))
  · have hx := (A.continuous.tendsto _).comp ((hl'.fst_nhds.const_smul (2 : ℝ)).sub hl.fst_nhds)
    have ht := (hg.tendsto _).comp (hl.snd_nhds.add (hx.const_smul σ))
    have he := tendsto_nhds_unique hl'.snd_nhds (ht.congr' (.of_forall fun n => (hs (φ n)).2.symm))
    simpa only [two_smul ℝ a, add_sub_cancel_right] using he

theorem IsPrimalDualOrbit.tendsto (hs : IsPrimalDualOrbit f g h A τ σ u v)
    (hd : IsPrimalDualProblem f g h L) (hτ : 0 < τ) (hσ : 0 < σ)
    (hlt : (L : ℝ) / 2 < τ⁻¹ - σ * ‖A‖ ^ 2) (hex : ∃ a b, IsFenchelSaddle f g h A a b) :
    ∃ p q, IsFenchelSaddle f g h A p q ∧
      Tendsto (fun n => (u n, v n)) atTop (𝓝 (p, q)) := by
  obtain ⟨a, b, hab⟩ := hex
  have hpos : 0 < τ⁻¹ - σ * ‖A‖ ^ 2 := lt_of_le_of_lt (by positivity) hlt
  obtain ⟨c, hc, h⟩ := primalDualEnergy_lower_bound hσ hpos
  have hb (n : ℕ) (r : H) (s : K) :
      dist (u n, v n) (r, s) ≤ √(primalDualEnergy A τ σ (u n - r) (v n - s) / c) := by
    rw [dist_eq_norm, Prod.mk_sub_mk]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀' hc]
    simpa only [zero_mul, add_zero] using h (u n - r) (v n - s)
  have hm (n : ℕ) : (u n, v n) ∈ Metric.closedBall (a, b)
      (√(primalDualEnergy A τ σ (u 0 - a) (v 0 - b) / c)) := by
    apply Metric.mem_closedBall.mpr
    exact (hb n a b).trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (hs.energy_antitone hd hτ hσ hlt hab (Nat.zero_le n)) hc.le))
  obtain ⟨⟨p, q⟩, _, φ, hφ, hpq⟩ := (isCompact_closedBall _ _).tendsto_subseq hm
  have hsad := primalDual_subseq_saddle hs hd hτ hσ (hs.tendsto_increment hd hτ hσ hlt hab) hφ hpq
  refine ⟨p, q, hsad, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hE : Tendsto (fun n => primalDualEnergy A τ σ (u n - p) (v n - q)) atTop (𝓝 0) := by
    rw [tendsto_iff_tendsto_subseq_of_antitone (hs.energy_antitone hd hτ hσ hlt hsad)
      hφ.tendsto_atTop]
    have he : Continuous (fun z : H × K => primalDualEnergy A τ σ (z.1 - p) (z.2 - q)) := by
      unfold primalDualEnergy
      fun_prop
    simpa [Function.comp_def, primalDualEnergy] using (he.tendsto (p, q)).comp hpq
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => hb n p q)
    (by simpa only [zero_div, Real.sqrt_zero] using (hE.div_const c).sqrt)

end Optimlib
