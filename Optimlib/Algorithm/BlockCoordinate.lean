module

public import Optimlib.Algorithm.GroupLasso
public import Optimlib.Algorithm.IdentifiedConvergence

@[expose] public section

set_option autoImplicit false

open scoped NNReal RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

noncomputable def blockCoordinateStep (f : PiLp 2 E → ℝ) (g : ∀ i, E i → EReal)
    (t : ℝ) (x : PiLp 2 E) (i : ι) : PiLp 2 E :=
  blockReplace x i (prox (g i) t (x i - t • gradient f x i))

@[simp] theorem blockCoordinateStep_apply_same (f : PiLp 2 E → ℝ) (g : ∀ i, E i → EReal)
    (t : ℝ) (x : PiLp 2 E) (i : ι) :
    blockCoordinateStep f g t x i i = prox (g i) t (x i - t • gradient f x i) :=
  blockReplace_apply_same _ _ _

@[simp] theorem blockCoordinateStep_apply_of_ne (f : PiLp 2 E → ℝ) (g : ∀ i, E i → EReal)
    (t : ℝ) (x : PiLp 2 E) {i j : ι} (h : j ≠ i) :
    blockCoordinateStep f g t x i j = x j :=
  blockReplace_apply_of_ne _ _ h

variable {f : PiLp 2 E → ℝ} {g : ∀ i, E i → EReal} {t : ℝ} {x : PiLp 2 E}

theorem blockCoordinateStep_eq_blockReplace (hg : ∀ i, IsProperFunction (g i))
    (hgc : ∀ i, Convex ℝ (realEpigraph (g i))) (hgl : ∀ i, LowerSemicontinuous (g i))
    (ht : 0 < t) (x : PiLp 2 E) (i : ι) :
    blockCoordinateStep f g t x i =
      blockReplace x i (proximalGradientStep f (separableSum g) t x i) := by
  rw [proximalGradientStep, prox_separableSum_apply hg hgc hgl ht]
  rfl

theorem blockCoordinateStep_mem (hg : ∀ i, IsProperFunction (g i))
    (hgc : ∀ i, Convex ℝ (realEpigraph (g i))) (hgl : ∀ i, LowerSemicontinuous (g i))
    (ht : 0 < t) (hx : x ∈ effectiveDomain (separableSum g)) (i : ι) :
    blockCoordinateStep f g t x i ∈ effectiveDomain (separableSum g) :=
  blockReplace_mem_effectiveDomain hg hx
    (prox_mem_convexSubdiff (hg i) (hgc i) (hgl i) ht _).1

theorem blockCoordinateStep_subgradient (hg : ∀ i, IsProperFunction (g i))
    (hgc : ∀ i, Convex ℝ (realEpigraph (g i))) (hgl : ∀ i, LowerSemicontinuous (g i))
    (ht : 0 < t) (x : PiLp 2 E) (i : ι) :
    t⁻¹ • (x i - blockCoordinateStep f g t x i i) - gradient f x i ∈
      convexSubdiff (g i) (blockCoordinateStep f g t x i i) := by
  have h := prox_mem_convexSubdiff (hg i) (hgc i) (hgl i) ht (x i - t • gradient f x i)
  rw [sub_right_comm, smul_sub, inv_smul_smul₀ ht.ne'] at h
  rwa [blockCoordinateStep_apply_same]

theorem blockCoordinateStep_zero (f : PiLp 2 E → ℝ) (ht : 0 < t) (x : PiLp 2 E) (i : ι) :
    blockCoordinateStep f (fun _ _ => 0) t x i = blockReplace x i (x i - t • gradient f x i) := by
  rw [blockCoordinateStep, prox_zero ht]

theorem blockCoordinateStep_descent {L : ℝ≥0} (hd : Differentiable ℝ f)
    (hL : LipschitzWith L (gradient f)) (hg : ∀ i, IsProperFunction (g i))
    (hgc : ∀ i, Convex ℝ (realEpigraph (g i))) (hgl : ∀ i, LowerSemicontinuous (g i))
    (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1) (hx : x ∈ effectiveDomain (separableSum g)) (i : ι) :
    ‖blockCoordinateStep f g t x i - x‖ ^ 2 / (2 * t) ≤ compositeValue f (separableSum g) x -
      compositeValue f (separableSum g) (blockCoordinateStep f g t x i) := by
  let z := prox (g i) t (x i - t • gradient f x i)
  have hs := blockCoordinateStep_subgradient (f := f) hg hgc hgl ht x i
  rw [blockCoordinateStep_apply_same] at hs
  have h := (mem_convexSubdiff_iff_on_domain (hg i) hs.1).mp hs _
    ((mem_effectiveDomain_separableSum_iff hg).mp hx i)
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_sub_rev,
    ← neg_sub z (x i), inner_neg_right] at h
  have hu := descent_lemma (x := x) (y := blockReplace x i z) (fun y _ => hd y)
    hL.lipschitzOnWith
  rw [inner_blockReplace_sub, norm_blockReplace_sub] at hu
  have he := toReal_separableSum_blockReplace_sub (z := z) hg hx hs.1
  rw [blockCoordinateStep, norm_blockReplace_sub, div_le_iff₀ (by positivity)]
  unfold compositeValue
  field_simp at h
  linarith only [h, mul_le_mul_of_nonneg_left hu ht.le, congrArg (t * ·) he,
    mul_le_mul_of_nonneg_right hLt (sq_nonneg ‖z - x i‖)]

theorem blockCoordinateStep_eq_self_iff (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hg : ∀ i, IsProperFunction (g i)) (hgc : ∀ i, Convex ℝ (realEpigraph (g i)))
    (hgl : ∀ i, LowerSemicontinuous (g i)) (ht : 0 < t) (x : PiLp 2 E) :
    (∀ i, blockCoordinateStep f g t x i = x) ↔
      x ∈ minimizers (compositeValue f (separableSum g)) (effectiveDomain (separableSum g)) := by
  rw [← proximalGradientStep_eq_self_iff hc hd (isProperFunction_separableSum hg)
    (convex_realEpigraph_separableSum hg hgc) (lowerSemicontinuous_separableSum hg hgl) ht]
  simp only [blockCoordinateStep_eq_blockReplace hg hgc hgl ht]
  constructor
  · intro h
    apply PiLp.ext
    intro i
    simpa only [blockReplace_apply_same] using congrArg (fun y : PiLp 2 E => y i) (h i)
  · intro h i
    simp [h, blockReplace]

theorem blockCoordinateStep_of_subsingleton [Subsingleton ι]
    (hg : ∀ i, IsProperFunction (g i)) (hgc : ∀ i, Convex ℝ (realEpigraph (g i)))
    (hgl : ∀ i, LowerSemicontinuous (g i)) (ht : 0 < t) (x : PiLp 2 E) (i : ι) :
    blockCoordinateStep f g t x i = proximalGradientStep f (separableSum g) t x := by
  rw [blockCoordinateStep_eq_blockReplace hg hgc hgl ht]
  apply PiLp.ext
  intro j
  rw [Subsingleton.elim j i, blockReplace_apply_same]

theorem isProperFunction_mul_abs (r : ℝ) :
    IsProperFunction (fun z : ℝ => (↑(r * |z|) : EReal)) :=
  isProperFunction_coe _

theorem lowerSemicontinuous_mul_abs (r : ℝ) :
    LowerSemicontinuous (fun z : ℝ => (↑(r * |z|) : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_const.mul continuous_abs)).lowerSemicontinuous

theorem convex_realEpigraph_mul_abs {r : ℝ} (hr : 0 ≤ r) :
    Convex ℝ (realEpigraph (fun z : ℝ => (↑(r * |z|) : EReal))) :=
  convex_realEpigraph_coe_iff.mpr ((convexOn_norm convex_univ).smul hr)

theorem separableSum_lassoPenalty (ι : Type*) [Fintype ι] (r : ℝ) :
    separableSum (fun _ : ι => fun z : ℝ => (↑(r * |z|) : EReal)) = lassoPenalty r := by
  funext w
  change (∑ i, (↑(r * |w i|) : EReal)) = ↑(r * ∑ i, |w i|)
  rw [Finset.mul_sum]
  exact (map_sum Real.toERealAddHom _ _).symm

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

theorem blockCoordinateStep_lasso (B : EuclideanSpace ℝ ι →L[ℝ] K) (b : K)
    {r : ℝ} (hr : 0 < r) (ht : 0 < t) (w : EuclideanSpace ℝ ι) (i : ι) :
    blockCoordinateStep (lassoSmooth B b) (fun _ z => ↑(r * |z|)) t w i =
      blockReplace w i (softThreshold (t * r) (w i - t * B.adjoint (B w - b) i)) := by
  rw [blockCoordinateStep, (hasGradientAt_lassoSmooth B b w).gradient,
    ← blockSoftThreshold_real (mul_pos ht hr).le, ← prox_mul_norm hr ht]
  rfl

theorem blockCoordinateStep_groupLasso (B : PiLp 2 E →L[ℝ] K) (b : K) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (ht : 0 < t) (w : PiLp 2 E) (i : ι) :
    blockCoordinateStep (tikhonov B b 0) (fun j z => ↑(r j * ‖z‖)) t w i =
      blockReplace w i (blockSoftThreshold (t * r i) (w i - t • B.adjoint (B w - b) i)) := by
  rw [blockCoordinateStep, prox_mul_norm (hr i) ht, (hasGradientAt_tikhonov B b 0 w).gradient,
    zero_smul, add_zero, ← map_sub]

end Optimlib
