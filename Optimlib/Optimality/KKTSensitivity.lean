module

public import Optimlib.Algorithm.SequentialQuadratic
public import Optimlib.Optimality.LinearizedKKT
public import Optimlib.Variational.LipschitzLocalization
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {A : E →L[ℝ] F} {H : E →L[ℝ] E} {C : Set F} {p : E × F} {f : E → ℝ} {h : E → F}

theorem contDiffAt_sqpResidual (hf : ContDiffAt ℝ 2 f p.1) (hh : ContDiffAt ℝ 2 h p.1) :
    ContDiffAt ℝ 1 (sqpResidual f h) p := by
  let R : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hG : ContDiffAt ℝ 1 (gradient f) p.1 :=
    R.contDiff.contDiffAt.comp p.1 (hf.fderiv_right le_rfl)
  have hT := T.contDiff.contDiffAt.comp p.1 (hh.fderiv_right (m := 1) le_rfl)
  exact ((hG.comp p contDiffAt_fst).add ((hT.comp p contDiffAt_fst).clm_apply
    contDiffAt_snd)).prodMk ((hh.of_le (by norm_num)).comp p contDiffAt_fst)

theorem exists_contDiff_kkt_response (hf : ContDiffAt ℝ 2 f p.1) (hh : ContDiffAt ℝ 2 h p.1)
    (hp : sqpResidual f h p = 0) (hs : Function.Surjective (fderiv ℝ h p.1))
    (hpos : ∀ d, fderiv ℝ h p.1 d = 0 → d ≠ 0 → 0 < ⟪sqpHessian f h p d, d⟫) :
    ∃ S : E × F → E × F, S 0 = p ∧ ContDiffAt ℝ 1 S 0 ∧
      HasStrictFDerivAt S (kktBlock (fderiv ℝ h p.1) (sqpHessian f h p)).inverse 0 ∧
      ∃ V ∈ 𝓝 p, ∀ᶠ r in 𝓝 0, ∀ z, z ∈ V ∧ sqpResidual f h z = r ↔ z = S r := by
  obtain ⟨e, he⟩ := isInvertible_kktBlock hs hpos
  have hc := contDiffAt_sqpResidual hf hh
  have hd := hasFDerivAt_sqpResidual hf hh
  rw [← he] at hd
  have ht := hc.hasStrictFDerivAt hd one_ne_zero
  let S := ht.localInverse _ _ _
  rw [← he, ContinuousLinearMap.inverse_equiv, ← hp]
  refine ⟨S, ht.localInverse_apply_image, hc.to_localInverse hd one_ne_zero, ht.to_localInverse,
    {z | S (sqpResidual f h z) = z}, ht.eventually_left_inverse, ?_⟩
  filter_upwards [ht.eventually_right_inverse,
    ht.localInverse_tendsto.eventually ht.eventually_left_inverse] with r hr hz
  refine fun z => ⟨?_, fun h => h.symm ▸ And.intro hz hr⟩
  rintro ⟨h, rfl⟩
  exact h.symm

def ConeKKT (G : E × F → E × F) (C : Set F) (p r z : E × F) : Prop :=
  (G z).1 = r.1 ∧ z.2 - p.2 ∈ regularNormalConeAt C ((G z).2 - r.2)

theorem lipschitzLocalization_coneKKT {G : E × F → E × F} (hg : G p = 0)
    (hd : HasStrictFDerivAt G (kktBlock A H) p) (hs : Function.Surjective A)
    (hc : Convex ℝ C) (hcl : IsClosed C) (h0 : (0 : F) ∈ C)
    {L : Submodule ℝ F} (hL : C ⊆ (L : Set F))
    (hp : ∀ d, A d ∈ L → d ≠ 0 → 0 < ⟪H d, d⟫) :
    HasLipschitzLocalization (ConeKKT G C p) 0 p := by
  obtain ⟨S, K, hl, he⟩ := exists_lipschitz_linearizedKKT hs hc hcl h0 hL hp
  have hs0 : S 0 = 0 := by
    apply Eq.symm
    rw [← he, LinearizedKKT, mem_regularNormalConeAt_iff_of_convex hc]
    simp [h0]
  let J := kktBlock A H
  let R := fun z => G z - J (z - p)
  have hr : HasStrictFDerivAt R (0 : (E × F) →L[ℝ] (E × F)) p := by
    have hj : HasStrictFDerivAt (fun z => J (z - p)) J p := by
      simp_rw [map_sub]
      exact J.hasStrictFDerivAt.sub_const _
    simpa only [J, sub_self] using hd.fun_sub hj
  have hb : S (0 - R p) + p = p := by simp [R, hg, hs0]
  refine (lipschitzLocalization_of_strict_remainder (hl.add (LipschitzWith.const p)) hr
    (a := 0) hb).congr (.of_forall fun ⟨r, z⟩ => ?_)
  change z = S (r - R z) + p ↔ ConeKKT G C p r z
  rw [← sub_eq_iff_eq_add, ← he, LinearizedKKT, ConeKKT]
  change (J (z - p)).1 = r.1 - ((G z).1 - (J (z - p)).1) ∧
    z.2 - p.2 ∈ regularNormalConeAt C ((J (z - p)).2 - (r.2 - ((G z).2 - (J (z - p)).2))) ↔ _
  rw [show (J (z - p)).2 - (r.2 - ((G z).2 - (J (z - p)).2)) = (G z).2 - r.2 by abel,
    eq_sub_iff_add_eq, add_sub_cancel]

theorem lipschitzLocalization_sqpKKT (hf : ContDiffAt ℝ 2 f p.1) (hh : ContDiffAt ℝ 2 h p.1)
    (hz : sqpResidual f h p = 0) (hs : Function.Surjective (fderiv ℝ h p.1))
    (hc : Convex ℝ C) (hcl : IsClosed C) (h0 : (0 : F) ∈ C)
    {L : Submodule ℝ F} (hL : C ⊆ (L : Set F))
    (hp : ∀ d, fderiv ℝ h p.1 d ∈ L → d ≠ 0 → 0 < ⟪sqpHessian f h p d, d⟫) :
    HasLipschitzLocalization (ConeKKT (sqpResidual f h) C p) 0 p :=
  lipschitzLocalization_coneKKT hz ((contDiffAt_sqpResidual hf hh).hasStrictFDerivAt
    (hasFDerivAt_sqpResidual hf hh) one_ne_zero) hs hc hcl h0 hL hp

end Optimlib
