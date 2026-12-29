/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Optimlib.Algorithm.MirrorProx
public import Optimlib.Convex.LogSumExp
import Mathlib.Analysis.Calculus.FDeriv.WithLp

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

open Real

private theorem hasDerivAt_mul_log_sub_half_sq {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s => s * log s - s ^ 2 / 2) (log x + 1 - x) x := by
  have h : HasDerivAt (fun s => s ^ 2 / 2) x x := by
    simpa using ((hasDerivAt_id' x).fun_pow 2).div_const 2
  exact (hasDerivAt_mul_log hx.ne').fun_sub h

theorem convexOn_mul_log_sub_half_sq :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun s => s * log s - s ^ 2 / 2) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := fun s => log s + 1 - s) (f'' := fun s => s⁻¹ - 1)
    (continuous_mul_log.sub ((continuous_id.pow 2).div_const 2)).continuousOn ?_ ?_ ?_
  · rw [interior_Icc]
    exact fun _ hx => (hasDerivAt_mul_log_sub_half_sq hx.1).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun x hx => (((hasDerivAt_log hx.1.ne').add_const 1).fun_sub
      (hasDerivAt_id' x)).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun _ hx => sub_nonneg.mpr ((one_le_inv₀ hx.1).mpr hx.2.le)

private theorem mul_log_support {u x : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hpos : 0 < x) :
    (u - x) ^ 2 / 2 ≤ u * log u - x * log x - (log x + 1) * (u - x) := by
  have hd := hasDerivAt_mul_log_sub_half_sq hpos
  rcases lt_trichotomy u x with h | rfl | h
  · have hs := convexOn_mul_log_sub_half_sq.slope_le_of_hasDerivAt hu hx h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · simp
  · have hs := convexOn_mul_log_sub_half_sq.le_slope_of_hasDerivAt hx hu h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]

variable {ι : Type*} [Fintype ι] {u x : EuclideanSpace ℝ ι}

def positiveSimplex (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {x ∈ probabilitySimplex ι | ∀ i, 0 < x i}

noncomputable def negEntropyGrad (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => log (x i) + 1

theorem hasGradientAt_negEntropy (hx : x ∈ positiveSimplex ι) :
    HasGradientAt negEntropy (negEntropyGrad x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (hasDerivAt_mul_log (hx.2 i).ne').comp_hasFDerivAt x
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i))).congr_fderiv ?_
  ext d
  simp [sum_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, negEntropyGrad, mul_comm]

theorem bregman_negEntropy (hu : u ∈ probabilitySimplex ι) (hx : x ∈ positiveSimplex ι) :
    bregman negEntropy negEntropyGrad u x = relativeEntropy u x := by
  calc
    _ = ∑ i, (u i * log (u i / x i) - (u i - x i)) := by
      simp only [bregman, negEntropy, negEntropyGrad, PiLp.inner_apply, Real.inner_apply,
        PiLp.sub_apply, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : u i = 0
      · rw [hi]; ring
      · rw [log_div hi (hx.2 i).ne']; ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hu.2, hx.1.2, sub_self, sub_zero]
      rfl

private theorem simplex_coord (hu : u ∈ probabilitySimplex ι) (i : ι) : u i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hu.1 i, (Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)).trans_eq hu.2⟩

theorem half_norm_sub_sq_le_relativeEntropy (hu : u ∈ probabilitySimplex ι)
    (hx : x ∈ positiveSimplex ι) : ‖u - x‖ ^ 2 / 2 ≤ relativeEntropy u x := by
  rw [← bregman_negEntropy hu hx, PiLp.norm_sq_eq_of_L2, Finset.sum_div]
  simp only [bregman, negEntropy, negEntropyGrad, PiLp.inner_apply, Real.inner_apply,
    PiLp.sub_apply, Real.norm_eq_abs, sq_abs, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => mul_log_support (simplex_coord hu i)
    (simplex_coord hx.1 i) (hx.2 i)

theorem isBregmanOn_negEntropy (ι : Type*) [Fintype ι] :
    IsBregmanOn (probabilitySimplex ι) (positiveSimplex ι) negEntropy negEntropyGrad 1 := by
  refine ⟨fun _ hx => hx.1, zero_lt_one, fun x hx u hu => ?_⟩
  rw [one_mul, bregman_negEntropy hu hx]
  exact half_norm_sub_sq_le_relativeEntropy hu hx

noncomputable def entropyProx (x v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  softmax (WithLp.toLp 2 fun i => log (x i) - v i)

theorem softmax_mem_positiveSimplex [Nonempty ι] (v : EuclideanSpace ℝ ι) :
    softmax v ∈ positiveSimplex ι :=
  ⟨softmax_mem_probabilitySimplex v, softmax_pos v⟩

theorem isBregmanProx_entropyProx (ι : Type*) [Fintype ι] [Nonempty ι] :
    IsBregmanProx (probabilitySimplex ι) (positiveSimplex ι) negEntropyGrad entropyProx := by
  intro x _ v
  let w := WithLp.toLp 2 fun i => log (x i) - v i
  refine ⟨softmax_mem_positiveSimplex w, fun u hu => le_of_eq ?_⟩
  symm
  calc
    _ = ∑ i, -logSumExp w * (u i - softmax w i) := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.inner_apply]
      change (v i + (log (softmax w i) + 1) - (log (x i) + 1)) * _ = _
      rw [log_softmax]
      change (v i + (log (x i) - v i - logSumExp w + 1) - (log (x i) + 1)) *
        (u i - softmax w i) = _
      ring
    _ = 0 := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, hu.2, sum_softmax, sub_self, mul_zero]

theorem relativeEntropy_softmax_zero_le [Nonempty ι] (hu : u ∈ probabilitySimplex ι) :
    relativeEntropy u (softmax 0) ≤ log (Fintype.card ι) := by
  have h : negEntropy u ≤ 0 := Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (hu.1 i) (log_nonpos (hu.1 i) (simplex_coord hu i).2)
  rw [relativeEntropy_softmax _ hu, inner_zero_left, zero_sub, sub_neg_eq_add]
  simpa [logSumExp] using add_le_of_nonpos_right (a := log (Fintype.card ι)) h

section Pair

variable {κ : Type*} [Fintype κ]

local notation "Z" => WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)

def simplexPair (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Set (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :=
  {z | z.fst ∈ probabilitySimplex ι ∧ z.snd ∈ probabilitySimplex κ}

def positiveSimplexPair (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Set (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :=
  {z | z.fst ∈ positiveSimplex ι ∧ z.snd ∈ positiveSimplex κ}

theorem convex_simplexPair (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Convex ℝ (simplexPair ι κ) :=
  fun _ hx _ hy _ _ ha hb hab =>
    ⟨convex_probabilitySimplex ι hx.1 hy.1 ha hb hab,
      convex_probabilitySimplex κ hx.2 hy.2 ha hb hab⟩

noncomputable def pairNegEntropy (z : Z) : ℝ := negEntropy z.fst + negEntropy z.snd

noncomputable def pairNegEntropyGrad (z : Z) : Z :=
  WithLp.toLp 2 (negEntropyGrad z.fst, negEntropyGrad z.snd)

noncomputable def pairEntropyProx (z v : Z) : Z :=
  WithLp.toLp 2 (entropyProx z.fst v.fst, entropyProx z.snd v.snd)

variable {w z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}

theorem hasGradientAt_pairNegEntropy (hz : z ∈ positiveSimplexPair ι κ) :
    HasGradientAt pairNegEntropy (pairNegEntropyGrad z) z := by
  have h₁ := (hasGradientAt_negEntropy hz.1).hasFDerivAt.comp z
    (WithLp.fstL 2 ℝ _ _).hasFDerivAt
  have h₂ := (hasGradientAt_negEntropy hz.2).hasFDerivAt.comp z
    (WithLp.sndL 2 ℝ _ _).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h₁.fun_add h₂).congr_fderiv ?_
  ext d
  simp [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, pairNegEntropyGrad]

theorem bregman_pairNegEntropy (hw : w ∈ simplexPair ι κ) (hz : z ∈ positiveSimplexPair ι κ) :
    bregman pairNegEntropy pairNegEntropyGrad w z =
      relativeEntropy w.fst z.fst + relativeEntropy w.snd z.snd := by
  rw [← bregman_negEntropy hw.1 hz.1, ← bregman_negEntropy hw.2 hz.2]
  simp only [bregman, pairNegEntropy, pairNegEntropyGrad, WithLp.prod_inner_apply,
    WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd]
  ring

theorem isBregmanOn_pairNegEntropy (ι κ : Type*) [Fintype ι] [Fintype κ] :
    IsBregmanOn (simplexPair ι κ) (positiveSimplexPair ι κ) pairNegEntropy pairNegEntropyGrad 1 := by
  refine ⟨fun _ hz => ⟨hz.1.1, hz.2.1⟩, zero_lt_one, fun z hz w hw => ?_⟩
  rw [one_mul, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, add_div,
    bregman_pairNegEntropy hw hz]
  exact add_le_add (half_norm_sub_sq_le_relativeEntropy hw.1 hz.1)
    (half_norm_sub_sq_le_relativeEntropy hw.2 hz.2)

theorem isBregmanProx_pairEntropyProx (ι κ : Type*) [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] :
    IsBregmanProx (simplexPair ι κ) (positiveSimplexPair ι κ) pairNegEntropyGrad pairEntropyProx := by
  intro z hz v
  have h₁ := isBregmanProx_entropyProx ι z.fst hz.1 v.fst
  have h₂ := isBregmanProx_entropyProx κ z.snd hz.2 v.snd
  refine ⟨⟨h₁.1, h₂.1⟩, fun w hw => ?_⟩
  rw [WithLp.prod_inner_apply]
  exact add_nonneg (h₁.2 w.fst hw.1) (h₂.2 w.snd hw.2)

end Pair

end Optimlib
