module

public import Optimlib.Algorithm.Subgradient
public import Optimlib.Convex.RelativeSmoothness
import Optimlib.Analysis.Descent

@[expose] public section

set_option autoImplicit false

open Finset
open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {C U : Set H} {f h : H → ℝ} {a b p : H} {x : ℕ → H} {N : ℕ}

section Nonsmooth

variable {g : H → H} {G σ t : ℝ}

private theorem mirrorDescent_step_le {w : H} (hb : IsBregmanOn C U h g σ)
    (ht : 0 < t) (ha : a ∈ U) (hp : p ∈ C) (hw : f a + ⟪w, p - a⟫ ≤ f p)
    (hG : ‖w‖ ≤ G) (hs : IsBregmanStep C U g a (t • w) b) :
    t * (f a - f p) - t ^ 2 * G ^ 2 / (2 * σ) ≤ bregman h g p a - bregman h g p b := by
  have herr : t * ⟪w, a - b⟫ ≤ bregman h g b a + t ^ 2 * G ^ 2 / (2 * σ) := by
    refine (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hG (norm_nonneg _))) ht.le).trans ?_
    rw [norm_sub_rev a b]
    refine le_trans ?_ (add_le_add (hb.support a ha b (hb.subset hs.1)) le_rfl)
    rw [← sub_le_iff_le_add', le_div_iff₀ (mul_pos zero_lt_two hb.pos)]
    linarith only [sq_nonneg (t * G - σ * ‖b - a‖)]
  have hthree := hs.three_point h hp
  rw [real_inner_smul_left] at hthree
  simp only [inner_sub_right] at hw herr hthree
  linarith only [mul_le_mul_of_nonneg_left hw ht.le, herr, hthree]

theorem mirrorDescent_average_le {P : H → H → H} {w : ℕ → H}
    (hb : IsBregmanOn C U h g σ) (hP : IsBregmanProx C U g P) (hf : ConvexOn ℝ C f)
    (ht : 0 < t) (hN : 0 < N) (hx : x 0 ∈ U) (hp : p ∈ C)
    (hw : ∀ i < N, ∀ y ∈ C, f (x i) + ⟪w i, y - x i⟫ ≤ f y)
    (hG : ∀ i < N, ‖w i‖ ≤ G) (hs : ∀ i < N, x (i + 1) = P (x i) (t • w i)) :
    iterateAverage x N ∈ C ∧ f (iterateAverage x N) - f p ≤
      bregman h g p (x 0) / (t * N) + t * G ^ 2 / (2 * σ) := by
  have hmem (i : ℕ) (hi : i ≤ N) : x i ∈ U := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [hs i hi]
      exact (hP _ (ih (Nat.le_of_succ_le hi)) _).1
  have hstep (i : ℕ) (hi : i < N) :
      t * (f (x i) - f p) - t ^ 2 * G ^ 2 / (2 * σ) ≤
        bregman h g p (x i) - bregman h g p (x (i + 1)) := by
    rw [hs i hi]
    exact mirrorDescent_step_le hb ht (hmem i hi.le) hp (hw i hi p hp) (hG i hi)
      (hP _ (hmem i hi.le) _)
  have hsum := (sum_range_le_of_telescope (v := fun i => bregman h g p (x i))
    (e := fun i => t * (f (x i) - f p) - t ^ 2 * G ^ 2 / (2 * σ)) hstep).trans
      (sub_le_self _ (hb.nonneg (hmem N le_rfl) hp))
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const, card_range,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hz (i : ℕ) (hi : i ∈ range N) := hb.subset (hmem i (mem_range.mp hi).le)
  have hweights : ∑ _i ∈ range N, (N : ℝ)⁻¹ = 1 := by simp [nsmul_eq_mul, hn.ne']
  constructor
  · rw [iterateAverage, Finset.smul_sum]
    exact hf.1.sum_mem (fun _ _ => by positivity) hweights hz
  have hj : N * f (iterateAverage x N) ≤ ∑ i ∈ range N, f (x i) := by
    rw [← le_inv_mul_iff₀ hn]
    simpa only [iterateAverage, ← Finset.smul_sum, smul_eq_mul, mul_sum] using
      hf.map_sum_le (fun _ _ => by positivity) hweights hz
  rw [← sub_le_iff_le_add, le_div_iff₀ (mul_pos ht hn)]
  simp only [div_eq_mul_inv] at hsum ⊢
  linarith only [hsum, mul_le_mul_of_nonneg_left hj ht.le]

end Nonsmooth

section Relative

variable [CompleteSpace H] {μ L : ℝ}

theorem relativeGradient_step_le (hr : HasRelativeBoundsOn C U f h μ L)
    (ha : a ∈ U) (hp : p ∈ C)
    (hs : IsBregmanStep C U (gradient h) a (L⁻¹ • gradient f a) b) :
    f b - f p ≤ (L - μ) * bregman h (gradient h) p a - L * bregman h (gradient h) p b := by
  have hthree := hs.three_point h hp
  rw [real_inner_smul_left, inv_mul_le_iff₀ hr.pos, ← sub_add_sub_cancel b a p,
    inner_add_right, ← neg_sub p a, inner_neg_right] at hthree
  have hu := hr.upper a ha b (hr.subset hs.1)
  have hl := hr.lower a ha p hp
  unfold bregman at hu hl hthree ⊢
  linarith only [hu, hl, hthree]

theorem relativeGradient_gap_le (hr : HasRelativeBoundsOn C U f h μ L) (hx : x 0 ∈ U)
    (hp : p ∈ C) (hs : ∀ i, IsBregmanStep C U (gradient h) (x i)
      (L⁻¹ • gradient f (x i)) (x (i + 1))) (hN : 0 < N) :
    f (x N) - f p ≤ L * bregman h (gradient h) p (x 0) / N := by
  have hmem : ∀ i, x i ∈ U
    | 0 => hx
    | i + 1 => (hs i).1
  have hnonneg (i : ℕ) (y : H) (hy : y ∈ C) : 0 ≤ bregman h (gradient h) y (x i) := by
    rw [bregman, sub_nonneg, le_sub_iff_add_le']
    exact add_inner_gradient_le_of_convexOn hr.convex (hr.subset (hmem i)) hy (hr.diff_h _ (hmem i))
  have hanti : Antitone fun i => f (x i) - f p := by
    apply antitone_nat_of_succ_le
    intro i
    have hstep := relativeGradient_step_le hr (hmem i) (hr.subset (hmem i)) (hs i)
    rw [show bregman h (gradient h) (x i) (x i) = 0 by simp [bregman]] at hstep
    linarith only [hstep, mul_nonneg hr.pos.le (hnonneg (i + 1) _ (hr.subset (hmem i)))]
  refine (le_div_of_telescope_of_antitone (v := fun i => L * bregman h (gradient h) p (x i))
    (b := 0) hN (mul_nonneg hr.pos.le (hnonneg N p hp)) hanti (fun i _ => ?_)).trans_eq
      (by rw [sub_zero])
  exact (relativeGradient_step_le hr (hmem i) hp (hs i)).trans
    (sub_le_sub_right (mul_le_mul_of_nonneg_right (sub_le_self L hr.nonneg) (hnonneg i p hp)) _)

theorem relativeGradient_bregman_le_geometric (hr : HasRelativeBoundsOn C U f h μ L)
    (hμ : 0 < μ) (hx : x 0 ∈ U) (hp : p ∈ minimizers f C)
    (hs : ∀ i, IsBregmanStep C U (gradient h) (x i) (L⁻¹ • gradient f (x i)) (x (i + 1))) :
    1 - μ / L ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ n : ℕ, bregman h (gradient h) p (x n) ≤
      (1 - μ / L) ^ n * bregman h (gradient h) p (x 0) := by
  have hq := sub_nonneg.mpr ((div_le_one hr.pos).mpr hr.le)
  refine ⟨⟨hq, sub_lt_self _ (div_pos hμ hr.pos)⟩, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : x n ∈ U := by cases n with
      | zero => exact hx
      | succ n => exact (hs n).1
    rw [pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hq)
    apply le_of_mul_le_mul_left _ hr.pos
    rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hr.pos.ne']
    linarith only [relativeGradient_step_le hr hn hp.1 (hs n),
      isMinOn_iff.mp hp.2 _ (hr.subset (hs n).1)]

end Relative

end Optimlib
