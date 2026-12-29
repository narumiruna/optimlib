/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.EqualityConstrainedNewton
public import Optimlib.Analysis.SelfConcordance

/-!
# Newton decrement on an affine slice

The gradient acts on tangent directions only. The Taylor estimate therefore
controls its new dual norm without a bound on the equality multiplier.
-/

public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.HasLocalHessian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {D : Set E} {f : E → ℝ} {H : E → E →L[ℝ] E} {A : E →L[ℝ] F}
  {x d e : E} {w v : F} {r : ℝ} (hf : HasLocalHessian D f H)

include hf

/-- The decrement is the least nonnegative bound on the tangential gradient. -/
theorem decrement_le_iff (hx : x ∈ D)
    (hd : EqualityNewtonDirection A (H x) (gradient f x) d w) (hr : 0 ≤ r) :
    localNorm (H x) d ≤ r ↔
      ∀ z, A z = 0 → |⟪gradient f x, z⟫| ≤ r * localNorm (H x) z := by
  constructor
  · intro hl z hz
    rw [hd.inner_eq_of_tangent hz, abs_neg]
    exact (hf.dual_bound_iff hx hr).mpr hl z
  · intro hb
    rcases (localNorm_nonneg (H x) d).eq_or_lt with h | h
    · exact h.symm.le.trans hr
    have hbound := hb d hd.tangent
    rw [hd.inner_eq, abs_neg, abs_of_nonneg (hf.nonneg _ hx d), ← hf.localNorm_sq hx,
      sq] at hbound
    exact le_of_mul_le_mul_right hbound h

/-- A unit step stays in the domain and the new decrement is at most
`(λ / (1-λ))²`. The second direction may have a different multiplier. -/
theorem full_step (hm : MixedSelfConcordantOn D H) (hp : HessianPosOn D H)
    (hD : DikinOn D H) (hx : x ∈ D) (hd : EqualityNewtonDirection A (H x) (gradient f x) d w)
    (hr : localNorm (H x) d < 1)
    (he : EqualityNewtonDirection A (H (x + d)) (gradient f (x + d)) e v) :
    x + d ∈ D ∧ localNorm (H (x + d)) e ≤
      (localNorm (H x) d / (1 - localNorm (H x) d)) ^ 2 := by
  have hy := hD x hx d hr
  refine ⟨hy, (hf.decrement_le_iff hy he (sq_nonneg _)).mpr ?_⟩
  intro z hz
  have ht := hf.taylor hm hp hx hy hr z
  rw [inner_sub_left, inner_sub_left, hd.inner_eq_of_tangent hz, sub_neg_eq_add,
    add_sub_cancel_right] at ht
  refine ht.trans ?_
  have ht' := (hf.compare hm hp hx hy hr z).1
  have hpos := sub_pos.mpr hr
  calc
    _ = (localNorm (H x) d / (1 - localNorm (H x) d)) ^ 2 *
        ((1 - localNorm (H x) d) * localNorm (H x) z) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ht' (sq_nonneg _)

/-- The closed quarter neighborhood is invariant. In particular, the next
system is solvable, even when the current decrement is zero. -/
theorem exists_next_of_quarter (hm : MixedSelfConcordantOn D H) (hp : HessianPosOn D H)
    (hD : DikinOn D H) (hA : Function.Surjective A) (hx : x ∈ D)
    (hd : EqualityNewtonDirection A (H x) (gradient f x) d w) (hr : localNorm (H x) d ≤ 1 / 4) :
    x + d ∈ D ∧ ∃ z : E × F,
      EqualityNewtonDirection A (H (x + d)) (gradient f (x + d)) z.1 z.2 ∧
      localNorm (H (x + d)) z.1 ≤ 1 / 9 := by
  have hl : localNorm (H x) d < 1 := by linarith
  have hy := hD x hx d hl
  obtain ⟨z, hz, _⟩ := existsUnique_equalityNewtonDirection hA
    (fun u _ hu => hp _ hy u hu) (gradient f (x + d))
  refine ⟨hy, z, hz, (hf.full_step hm hp hD hx hd hl hz).2.trans ?_⟩
  have hpos := sub_pos.mpr hl
  have hdiv : localNorm (H x) d / (1 - localNorm (H x) d) ≤ 1 / 3 :=
    (div_le_iff₀ hpos).mpr (by linarith)
  exact (pow_le_pow_left₀ (div_nonneg (localNorm_nonneg _ _) hpos.le) hdiv 2).trans
    (by norm_num)

end Optimlib.HasLocalHessian
