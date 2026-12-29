import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples.Marginal

private abbrev Pair := WithLp 2 (ℝ × ℝ)

theorem empty_section :
    marginal (fun p : Pair => (p.ofLp.2 : EReal) +
      convexIndicator {q : ℝ × ℝ | 0 < q.1} p.ofLp) 0 = ⊤ := by
  rw [marginal_add_convexIndicator Prod.snd, partialValue_eq_top_iff]
  simp

theorem unbounded_section :
    IsProperFunction (fun p : Pair => (p.snd : EReal)) ∧
    marginal (fun p : Pair => (p.snd : EReal)) 0 = ⊥ ∧
    ¬ IsProperFunction (marginal (fun p : Pair => (p.snd : EReal))) := by
  have he : marginal (fun p : Pair => (p.snd : EReal)) 0 = ⊥ :=
    marginal_eq_bot_iff.mpr fun r => ⟨r - 1, EReal.coe_lt_coe_iff.mpr (sub_lt_self r one_pos)⟩
  exact ⟨isProperFunction_coe _, he, fun h => h.ne_bot 0 he⟩

private noncomputable def expBranch (p : Pair) : EReal := ↑(p.fst ^ 2 + Real.exp p.snd)

theorem exp_value (b : ℝ) : marginal expBranch b = ↑(b ^ 2) := by
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun r hr => ?_) (le_iInf fun x => ?_)
  · refine (marginal_le expBranch b (Real.log (r - b ^ 2))).trans ?_
    change (↑(b ^ 2 + Real.exp (Real.log (r - b ^ 2))) : EReal) ≤ ↑r
    rw [Real.exp_log (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr)), add_sub_cancel]
  · exact EReal.coe_le_coe (le_add_of_nonneg_right (Real.exp_pos x).le)

theorem exp_unattained (b : ℝ) :
    ¬ ∃ x : ℝ, expBranch (WithLp.toLp 2 (b, x)) = marginal expBranch b := by
  rw [exp_value]
  rintro ⟨x, hx⟩
  exact (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right (b ^ 2) (Real.exp_pos x))).ne hx.symm

theorem exp_approximate (b s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    WithLp.toLp 2 (2 * (b + s), (0 : ℝ)) ∈
      epsilonSubdiff expBranch (WithLp.toLp 2 (b, Real.log δ)) (s ^ 2 + δ) := by
  apply mem_epsilonSubdiff_of_mem_marginal
  · rw [exp_value, ← EReal.coe_add]
    exact EReal.coe_le_coe (add_le_add_right (Real.exp_log hδ).le _)
  · rw [show marginal expBranch = fun t : ℝ => (↑(t ^ 2) : EReal) from funext exp_value]
    apply mem_epsilonSubdiff_coe_iff.mpr
    intro c
    rw [Real.inner_apply]
    nlinarith [sq_nonneg (c - (b + s))]

private noncomputable def residual (p : Pair) : EReal := ↑((p.snd - p.fst) ^ 2)

theorem residual_envelope (b : ℝ) :
    HasGradientAt (fun c => (marginal residual c).toReal) 0 b ∧
    WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) ∈ convexSubdiff residual (WithLp.toLp 2 (b, b)) := by
  have he : marginal residual = fun _ => ((0 : ℝ) : EReal) := by
    funext c
    refine le_antisymm ((marginal_le residual c c).trans ?_)
      (le_iInf fun x => EReal.coe_le_coe (sq_nonneg (x - c)))
    simp [residual]
  have hx : residual (WithLp.toLp 2 (b, b)) = marginal residual b := by simp [he, residual]
  have hm : IsProperFunction (marginal residual) := by
    apply isProperFunction_marginal_iff.mpr
    exact ⟨⟨b, b, EReal.coe_ne_top _⟩, fun c => ⟨0, fun x => EReal.coe_le_coe (sq_nonneg (x - c))⟩⟩
  have hc : Convex ℝ (realEpigraph (marginal residual)) := by
    apply convex_realEpigraph_marginal
    apply convex_realEpigraph_coe_iff.mpr
    exact (even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap
      ((WithLp.sndL 2 ℝ ℝ ℝ - WithLp.fstL 2 ℝ ℝ ℝ).toLinearMap)
  have hb : b ∈ interior (effectiveDomain (marginal residual)) := by simp [he, effectiveDomain]
  have hd : HasGradientAt (fun c => (marginal residual c).toReal) 0 b := by
    apply hasGradientAt_marginal hm hc hb hx (Filter.Eventually.of_forall fun _ =>
      EReal.coe_ne_top _)
    simp only [residual, EReal.toReal_coe, WithLp.toLp_fst, WithLp.toLp_snd]
    simpa using (((hasDerivAt_id' b).const_sub b).fun_pow 2).hasGradientAt'
  refine ⟨hd, (mem_convexSubdiff_marginal_iff hx).mp ?_⟩
  rw [(hasGradientAt_iff_convexSubdiff_eq_singleton hm hc hb).mp hd]
  exact mem_singleton_self _

private noncomputable def tied (p : Pair) : EReal := ↑((p.snd * p.fst) ^ 2)

theorem tied_envelopes (x : ℝ) :
    tied (WithLp.toLp 2 ((0 : ℝ), x)) = marginal tied 0 ∧
    HasGradientAt (fun b => (tied (WithLp.toLp 2 (b, x))).toReal) 0 0 ∧
    HasGradientAt (fun b => (marginal tied b).toReal) 0 0 := by
  have he : marginal tied = fun _ => ((0 : ℝ) : EReal) := by
    funext b
    refine le_antisymm ((marginal_le tied b 0).trans ?_)
      (le_iInf fun z => EReal.coe_le_coe (sq_nonneg (z * b)))
    simp [tied]
  have hx : tied (WithLp.toLp 2 ((0 : ℝ), x)) = marginal tied 0 := by simp [he, tied]
  have hd : HasGradientAt (fun b => (tied (WithLp.toLp 2 (b, x))).toReal) 0 0 := by
    simp only [tied, EReal.toReal_coe, WithLp.toLp_fst, WithLp.toLp_snd]
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul x).fun_pow 2).hasGradientAt'
  refine ⟨hx, hd, hasGradientAt_marginal ?_ ?_ (by simp [he, effectiveDomain]) hx
    (Filter.Eventually.of_forall fun _ => EReal.coe_ne_top _) hd⟩
  · rw [he]; exact isProperFunction_coe _
  · rw [he]; exact convex_realEpigraph_coe_iff.mpr (convexOn_const _ convex_univ)

theorem nonsmooth_branch :
    let F := fun p : Pair => (↑|p.fst| : EReal)
    F (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) = marginal F 0 ∧
    ¬ DifferentiableAt ℝ (fun b => (marginal F b).toReal) 0 := by
  simp [marginal]
  intro hd
  have hc : ConvexOn ℝ univ (fun x : ℝ => |x|) := convexOn_norm convex_univ
  have he := (hasGradientAt_iff_convexSubdiff_coe_eq_singleton hc).mp hd.hasGradientAt
  have h₀ : (0 : ℝ) ∈ convexSubdiff (fun x : ℝ => ↑|x|) 0 := by
    simp [mem_convexSubdiff_coe_iff, abs_nonneg]
  have h₁ : (1 : ℝ) ∈ convexSubdiff (fun x : ℝ => ↑|x|) 0 := by
    simp [mem_convexSubdiff_coe_iff, le_abs_self]
  rw [he, mem_singleton_iff] at h₀ h₁
  exact zero_ne_one (h₀.trans h₁.symm)

#print axioms Optimlib.marginal
#print axioms Optimlib.marginal_le
#print axioms Optimlib.marginal_add_convexIndicator
#print axioms Optimlib.marginal_eq_top_iff
#print axioms Optimlib.marginal_eq_bot_iff
#print axioms Optimlib.isProperFunction_marginal_iff
#print axioms Optimlib.convex_realEpigraph_marginal
#print axioms Optimlib.fenchelConjugate_marginal
#print axioms Optimlib.mem_convexSubdiff_marginal_iff
#print axioms Optimlib.mem_epsilonSubdiff_of_mem_marginal
#print axioms Optimlib.hasGradientAt_marginal
#print axioms empty_section
#print axioms unbounded_section
#print axioms exp_value
#print axioms exp_unattained
#print axioms exp_approximate
#print axioms residual_envelope
#print axioms tied_envelopes
#print axioms nonsmooth_branch

end Optimlib.Examples.Marginal
