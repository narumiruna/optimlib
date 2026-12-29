module

public import Optimlib.Algorithm.ProximalPL
public import Optimlib.Analysis.FiniteSampling
public import Optimlib.Convex.SeparableProx

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators NNReal RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)]

theorem expect_norm_sub_sq_blockReplace [Nonempty ι] (x y p : PiLp 2 E) :
    (𝔼 i, ‖blockReplace x i (y i) - p‖ ^ 2) =
      ‖x - p‖ ^ 2 + (‖y - p‖ ^ 2 - ‖x - p‖ ^ 2) / (Fintype.card ι : ℝ) := by
  rw [← sub_eq_iff_eq_add', ← Fintype.expect_const (ι := ι) (‖x - p‖ ^ 2),
    ← expect_sub_distrib, expect_eq_sum_div_card, card_univ, Fintype.expect_const]
  simp only [norm_sub_sq_blockReplace_sub, sum_sub_distrib]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  rfl

variable [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  {f : PiLp 2 E → ℝ} {g : ∀ i, E i → EReal}
  {x y : PiLp 2 E} {t : ℝ} {L : ℝ≥0}

theorem sum_proximalModel_blockReplace_sub (hg : ∀ i, IsProperFunction (g i))
    (hx : x ∈ effectiveDomain (separableSum g)) (hy : y ∈ effectiveDomain (separableSum g)) :
    ∑ i, (proximalModel f (separableSum g) t x (blockReplace x i (y i)) -
        compositeValue f (separableSum g) x) =
      proximalModel f (separableSum g) t x y - compositeValue f (separableSum g) x := by
  have hd (i : ι) : proximalModel f (separableSum g) t x (blockReplace x i (y i)) -
      compositeValue f (separableSum g) x = ⟪gradient f x i, y i - x i⟫ +
        ‖y i - x i‖ ^ 2 / (2 * t) + ((g i (y i)).toReal - (g i (x i)).toReal) := by
    rw [proximalModel, compositeValue, inner_blockReplace_sub, norm_blockReplace_sub,
      ← toReal_separableSum_blockReplace_sub hg hx
        ((mem_effectiveDomain_separableSum_iff hg).mp hy i)]
    ring
  simp only [hd, sum_add_distrib, sum_sub_distrib, ← sum_div]
  rw [proximalModel, compositeValue, toReal_separableSum hg hy, toReal_separableSum hg hx,
    PiLp.inner_apply, PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.sub_apply]
  ring

theorem expect_compositeValue_blockReplace_le [Nonempty ι] (hd : Differentiable ℝ f)
    (hlip : LipschitzWith L (gradient f)) (hg : ∀ i, IsProperFunction (g i))
    (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)
    (hx : x ∈ effectiveDomain (separableSum g)) (hy : y ∈ effectiveDomain (separableSum g)) :
    (𝔼 i, compositeValue f (separableSum g) (blockReplace x i (y i))) ≤
      compositeValue f (separableSum g) x +
        (proximalModel f (separableSum g) t x y - compositeValue f (separableSum g) x) /
          (Fintype.card ι : ℝ) := by
  rw [← sub_le_iff_le_add', ← Fintype.expect_const (ι := ι) (compositeValue f (separableSum g) x),
    ← expect_sub_distrib, expect_eq_sum_div_card, card_univ, Fintype.expect_const,
    ← sum_proximalModel_blockReplace_sub hg hx hy]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => sub_le_sub_right ?_ _) (by positivity)
  exact compositeValue_le_proximalModel hd hlip ht hLt x (blockReplace_mem_effectiveDomain hg hx
    ((mem_effectiveDomain_separableSum_iff hg).mp hy i))

end Optimlib
