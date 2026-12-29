module

public import Optimlib.Algorithm.BlockCoordinate
public import Optimlib.Algorithm.BlockCoordinateModel
public import Optimlib.Algorithm.LassoConvergence

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators NNReal RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)] {N : ℕ}

section Orbit

variable (f : PiLp 2 E → ℝ) (g : ∀ i, E i → EReal) (t : ℝ) (x₀ : PiLp 2 E)

noncomputable def randomizedCoordinate (ω : Fin N → ι) : ℕ → PiLp 2 E
  | 0 => x₀
  | k + 1 => if hk : k < N then
      blockCoordinateStep f g t (randomizedCoordinate ω k) (ω ⟨k, hk⟩)
    else randomizedCoordinate ω k

@[simp] theorem randomizedCoordinate_zero (ω : Fin N → ι) :
    randomizedCoordinate f g t x₀ ω 0 = x₀ := rfl

theorem randomizedCoordinate_succ (ω : Fin N → ι) (i : Fin N) :
    randomizedCoordinate f g t x₀ ω (i.val + 1) =
      blockCoordinateStep f g t (randomizedCoordinate f g t x₀ ω i.val) (ω i) := by
  rw [randomizedCoordinate, dite_eq_left i.isLt]

theorem randomizedCoordinate_prefixAdapted (i : Fin N) :
    PrefixAdapted i.val (fun ω : Fin N → ι => randomizedCoordinate f g t x₀ ω i.val) := by
  suffices ∀ k ≤ N, PrefixAdapted k (fun ω : Fin N → ι => randomizedCoordinate f g t x₀ ω k) from
    this i.val i.isLt.le
  intro k hk
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    let j : Fin N := ⟨k, hk⟩
    have h : PrefixAdapted j.val (fun ω : Fin N → ι => randomizedCoordinate f g t x₀ ω j.val) :=
      ih (Nat.le_of_succ_le hk)
    simp only [show k = j.val from rfl, randomizedCoordinate_succ]
    exact h.sample fun a x => blockCoordinateStep f g t x a

theorem resampleMean_randomizedCoordinate (i : Fin N) (ω : Fin N → ι) (V : PiLp 2 E → ℝ) :
    resampleMean i (fun η => V (randomizedCoordinate f g t x₀ η (i.val + 1))) ω =
      𝔼 a, V (blockCoordinateStep f g t (randomizedCoordinate f g t x₀ ω i.val) a) := by
  simp only [randomizedCoordinate_succ]
  rw [(randomizedCoordinate_prefixAdapted f g t x₀ i).resampleMean_sample
    (fun a x => V (blockCoordinateStep f g t x a)), uniformMean_real]

end Orbit

section Rates

variable {f : PiLp 2 E → ℝ} {g : ∀ i, E i → EReal} {t c μ m : ℝ} {L : ℝ≥0}
  {x₀ p : PiLp 2 E}
  (hd : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f))
  (hg : ∀ i, IsProperFunction (g i)) (hgc : ∀ i, Convex ℝ (realEpigraph (g i)))
  (hgl : ∀ i, LowerSemicontinuous (g i)) (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)

include hg hgc hgl ht

theorem randomizedCoordinate_mem (f : PiLp 2 E → ℝ) (hx : x₀ ∈ effectiveDomain (separableSum g))
    (ω : Fin N → ι) (k : ℕ) :
    randomizedCoordinate f g t x₀ ω k ∈ effectiveDomain (separableSum g) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [randomizedCoordinate]
    split
    · exact blockCoordinateStep_mem hg hgc hgl ht ih _
    · exact ih

include hd hlip hLt

theorem randomizedCoordinate_antitone (hx : x₀ ∈ effectiveDomain (separableSum g))
    (ω : Fin N → ι) :
    Antitone fun k => compositeValue f (separableSum g) (randomizedCoordinate f g t x₀ ω k) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [randomizedCoordinate]
  split
  · have h := randomizedCoordinate_mem hg hgc hgl ht f hx ω k
    exact sub_nonneg.mp (le_trans (by positivity)
      (blockCoordinateStep_descent hd hlip hg hgc hgl ht hLt h _))
  · exact le_rfl

theorem randomizedCoordinate_mem_compositeSublevel
    (hx : x₀ ∈ compositeSublevel f (separableSum g) c) (ω : Fin N → ι) (k : ℕ) :
    randomizedCoordinate f g t x₀ ω k ∈ compositeSublevel f (separableSum g) c :=
  ⟨randomizedCoordinate_mem hg hgc hgl ht f hx.1 ω k,
    (randomizedCoordinate_antitone hd hlip hg hgc hgl ht hLt hx.1 ω (Nat.zero_le k)).trans hx.2⟩

variable [Nonempty ι]

theorem randomizedCoordinate_conditional_le (hc : ConvexOn ℝ Set.univ f)
    (hx : x₀ ∈ effectiveDomain (separableSum g)) (hp : p ∈ effectiveDomain (separableSum g))
    (i : Fin N) (ω : Fin N → ι) :
    let F := compositeValue f (separableSum g)
    let X := randomizedCoordinate f g t x₀ (N := N)
    resampleMean i (fun η => F (X η (i.val + 1)) - F p + ‖X η (i.val + 1) - p‖ ^ 2 / (2 * t)) ω ≤
      (1 - 1 / (Fintype.card ι : ℝ)) * (F (X ω i.val) - F p) + ‖X ω i.val - p‖ ^ 2 / (2 * t) := by
  let x := randomizedCoordinate f g t x₀ ω i.val
  let y := proximalGradientStep f (separableSum g) t x
  let F := compositeValue f (separableSum g)
  have hx' := randomizedCoordinate_mem hg hgc hgl ht f hx ω i.val
  have hy : y ∈ effectiveDomain (separableSum g) := proximalGradientStep_mem
    (isProperFunction_separableSum hg) (convex_realEpigraph_separableSum hg hgc)
    (lowerSemicontinuous_separableSum hg hgl) ht x
  have hm : proximalModel f (separableSum g) t x y + ‖y - p‖ ^ 2 / (2 * t) ≤
      F p + ‖x - p‖ ^ 2 / (2 * t) := by
    rw [norm_sub_rev y, norm_sub_rev x]
    refine (proximalModel_proximalGradientStep_le (f := f) (isProperFunction_separableSum hg)
      (convex_realEpigraph_separableSum hg hgc) (lowerSemicontinuous_separableSum hg hgl)
      ht x hp).trans ?_
    unfold proximalModel F compositeValue
    linarith only [add_inner_gradient_le_of_convexOn hc (Set.mem_univ x) (Set.mem_univ p) (hd x)]
  dsimp only
  rw [resampleMean_randomizedCoordinate f g t x₀ i ω (fun z => F z - F p + ‖z - p‖ ^ 2 / (2 * t))]
  simp only [blockCoordinateStep_eq_blockReplace hg hgc hgl ht, expect_add_distrib,
    expect_sub_distrib, Fintype.expect_const, ← expect_div, expect_norm_sub_sq_blockReplace]
  refine (add_le_add_left (sub_le_sub_right
    (expect_compositeValue_blockReplace_le hd hlip hg ht hLt hx' hy) _) _).trans ?_
  have h := div_le_div_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  simp only [F, x, y, div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem HasProximalPLOn.randomizedCoordinate_conditional_le
    (hpl : HasProximalPLOn f (separableSum g) t m μ (compositeSublevel f (separableSum g) c))
    (hx : x₀ ∈ compositeSublevel f (separableSum g) c) (i : Fin N) (ω : Fin N → ι) :
    let F := compositeValue f (separableSum g)
    let X := randomizedCoordinate f g t x₀ (N := N)
    resampleMean i (fun η => F (X η (i.val + 1)) - m) ω ≤
      (1 - t * μ / (Fintype.card ι : ℝ)) * (F (X ω i.val) - m) := by
  let x := randomizedCoordinate f g t x₀ ω i.val
  have hx' := randomizedCoordinate_mem_compositeSublevel hd hlip hg hgc hgl ht hLt hx ω i.val
  have hy := proximalGradientStep_mem (f := f) (isProperFunction_separableSum hg)
    (convex_realEpigraph_separableSum hg hgc) (lowerSemicontinuous_separableSum hg hgl) ht x
  dsimp only
  rw [resampleMean_randomizedCoordinate f g t x₀ i ω
    (fun z => compositeValue f (separableSum g) z - m)]
  simp only [blockCoordinateStep_eq_blockReplace hg hgc hgl ht, expect_sub_distrib,
    Fintype.expect_const]
  refine (sub_le_sub_right
    (expect_compositeValue_blockReplace_le hd hlip hg ht hLt hx'.1 hy) m).trans ?_
  have h := div_le_div_of_nonneg_right (hpl.step_le ht hx' hx'.1)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  simp only [x, div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem randomizedCoordinate_gap_le (hc : ConvexOn ℝ Set.univ f)
    (hx : x₀ ∈ effectiveDomain (separableSum g))
    (hp : p ∈ minimizers (compositeValue f (separableSum g)) (effectiveDomain (separableSum g)))
    (hN : 0 < N) :
    let F := compositeValue f (separableSum g)
    (𝔼 ω : Fin N → ι, (F (randomizedCoordinate f g t x₀ ω N) - F p)) ≤
      (Fintype.card ι : ℝ) * (F x₀ - F p + ‖x₀ - p‖ ^ 2 / (2 * t)) / N := by
  intro F
  let X := randomizedCoordinate f g t x₀ (N := N)
  let e (k : ℕ) := 𝔼 ω, (F (X ω k) - F p)
  let V (k : ℕ) := 𝔼 ω, (F (X ω k) - F p + ‖X ω k - p‖ ^ 2 / (2 * t))
  have hv : 0 ≤ V N := expect_nonneg fun ω _ => add_nonneg
    (sub_nonneg.mpr (hp.2 (randomizedCoordinate_mem hg hgc hgl ht f hx ω N))) (by positivity)
  have hcard : 0 < (Fintype.card ι : ℝ) := by positivity
  have hstep (k : ℕ) (hk : k < N) :
      e k ≤ (Fintype.card ι : ℝ) * V k - (Fintype.card ι : ℝ) * V (k + 1) := by
    let i : Fin N := ⟨k, hk⟩
    have h := expect_le_expect (s := univ) fun ω _ =>
      randomizedCoordinate_conditional_le hd hlip hg hgc hgl ht hLt hc hx hp.1 i ω
    have hh : V (k + 1) ≤ (1 - 1 / (Fintype.card ι : ℝ)) * e k + (V k - e k) := by
      simpa only [i, V, e, X, F, expect_resampleMean, expect_add_distrib, ← mul_expect,
        add_sub_cancel_left] using h
    rw [← mul_sub, ← div_le_iff₀' hcard]
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  obtain ⟨k, hk, h⟩ := exists_le_div_of_telescope (v := fun k => (Fintype.card ι : ℝ) * V k)
    hN (mul_nonneg hcard.le hv) hstep
  have hmono : e N ≤ e k := expect_le_expect fun ω _ => sub_le_sub_right
    (randomizedCoordinate_antitone hd hlip hg hgc hgl ht hLt hx ω hk.le) _
  simpa only [sub_zero, V, X, randomizedCoordinate_zero, Fintype.expect_const] using hmono.trans h

theorem HasProximalPLOn.randomizedCoordinate_gap_le
    (hpl : HasProximalPLOn f (separableSum g) t m μ (compositeSublevel f (separableSum g) c))
    (hμ : t * μ ∈ Set.Ioc (0 : ℝ) 1) (hx : x₀ ∈ compositeSublevel f (separableSum g) c) (N : ℕ) :
    let F := compositeValue f (separableSum g)
    (𝔼 ω : Fin N → ι, (F (randomizedCoordinate f g t x₀ ω N) - m)) ≤
      (1 - t * μ / (Fintype.card ι : ℝ)) ^ N * (F x₀ - m) := by
  intro F
  let e (k : ℕ) := 𝔼 ω : Fin N → ι, (F (randomizedCoordinate f g t x₀ ω k) - m)
  have hcard : 1 ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := ι))
  have hq : 0 ≤ 1 - t * μ / (Fintype.card ι : ℝ) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (hμ.2.trans hcard))
  have hzero : e 0 = F x₀ - m := by simp only [e, randomizedCoordinate_zero, Fintype.expect_const]
  rw [← hzero]
  refine le_geom (u := e) hq N ?_
  intro k hk
  have h := expect_le_expect (s := univ) fun ω _ => hpl.randomizedCoordinate_conditional_le
    hd hlip hg hgc hgl ht hLt hx ⟨k, hk⟩ ω
  simpa only [e, F, expect_resampleMean, ← mul_expect] using h

end Rates

theorem lasso_randomizedCoordinate_gap_le [Nonempty ι] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [FiniteDimensional ℝ K] (B : EuclideanSpace ℝ ι →L[ℝ] K) (b : K)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hLt : ‖B‖ ^ 2 * t ≤ 1) (x₀ : EuclideanSpace ℝ ι) :
    let F := lassoObjective B b r
    ∃ p, IsMinOn F Set.univ p ∧ ∃ α > 0, ∀ N : ℕ,
      (𝔼 ω : Fin N → ι, (F (randomizedCoordinate (lassoSmooth B b)
        (fun _ z => ↑(r * |z|)) t x₀ ω N) - F p)) ≤
        (1 - min 1 (α * t / 2) / (2 * (Fintype.card ι : ℝ))) ^ N * (F x₀ - F p) := by
  intro F
  obtain ⟨p, hp⟩ := exists_lasso_minimizer B b hr
  have hs : StrongConvexOn Set.univ 1 (halfSquaredDist b) :=
    isStronglyConvex_coe_iff.mp (isStronglyConvex_lassoLoss b)
  have hd : Differentiable ℝ (halfSquaredDist b) :=
    fun z => (hasGradientAt_halfSquaredDist b z).differentiableAt
  have hmin := (mem_minimizers_lassoSmooth_iff B b r p).mpr hp
  have hdom : effectiveDomain (lassoPenalty r : EuclideanSpace ℝ ι → EReal) = Set.univ :=
    effectiveDomain_coe _
  have hx : x₀ ∈ compositeSublevel (lassoSmooth B b) (lassoPenalty r) (F x₀) :=
    ⟨hdom.symm ▸ Set.mem_univ _, by rw [compositeValue_lassoSmooth]⟩
  obtain ⟨α, hα, hq⟩ := (isPolyhedralFunction_lassoPenalty ι hr.le).exists_compositeQuadraticGrowth
    (B := B) (isProperFunction_lassoPenalty ι r) zero_lt_one hs hd hmin ((hmin.2 hx.1).trans hx.2)
  rw [show halfSquaredDist b ∘ B = lassoSmooth B b from rfl] at hq
  have hpl := hq.proximalPLOn (convexOn_lassoSmooth B b) (differentiable_lassoSmooth B b)
    (isProperFunction_lassoPenalty ι r) (convex_realEpigraph_lassoPenalty ι hr.le)
    (lowerSemicontinuous_lassoPenalty ι r) ht hα
  rw [← separableSum_lassoPenalty ι r] at hx hpl
  have he : t * (min 1 (α * t / 2) / (2 * t)) = min 1 (α * t / 2) / 2 := by field_simp
  have hμ : t * (min 1 (α * t / 2) / (2 * t)) ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [he]
    exact ⟨by positivity, by linarith only [min_le_left 1 (α * t / 2)]⟩
  refine ⟨p, hp, α, hα, fun N => ?_⟩
  have h := hpl.randomizedCoordinate_gap_le (differentiable_lassoSmooth B b)
    (lipschitzWith_gradient_lassoSmooth B b) (fun _ => isProperFunction_mul_abs r)
    (fun _ => convex_realEpigraph_mul_abs hr.le) (fun _ => lowerSemicontinuous_mul_abs r)
    ht (by simpa using hLt) hμ hx N
  simpa only [separableSum_lassoPenalty, compositeValue_lassoSmooth, he, div_div, F] using h

end Optimlib
