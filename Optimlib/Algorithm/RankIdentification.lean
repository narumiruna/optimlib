module

public import Optimlib.Algorithm.ProximalIdentification
public import Optimlib.Variational.NuclearSmoothness

@[expose] public section

set_option autoImplicit false

open Filter
open scoped NNReal Topology

namespace Optimlib

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r t : ℝ} {L : ℝ≥0}
  {f : EuclideanSpace ℝ (ι × κ) → ℝ} {X : ℕ → EuclideanSpace ℝ (ι × κ)}
  {P : EuclideanSpace ℝ (ι × κ)}

theorem proximalGradient_identifies_rank (hr : 0 < r) (hlip : LipschitzWith L (gradient f))
    (ht : 0 < t) (hs : ∀ k, X (k + 1) = proximalGradientStep f (nuclearPenalty r) t (X k))
    (hx : Tendsto X atTop (𝓝 P))
    {W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hu : frobeniusEquiv ι κ (-gradient f P) = r • operatorPolar (frobeniusEquiv ι κ P) + W)
    (hk : LinearMap.range (frobeniusEquiv ι κ P).adjoint.toLinearMap ≤ LinearMap.ker W.toLinearMap)
    (hw : LinearMap.range W.toLinearMap ≤ (LinearMap.range (frobeniusEquiv ι κ P).toLinearMap)ᗮ)
    (hn : ‖W‖ < r) : ∀ᶠ k in atTop, matrixRank (X k) = matrixRank P := by
  have h : IsPartlySmoothAt (nuclearPenalty r) (fixedRank P) P :=
    (isPartlySmoothAt_nuclearNorm P).const_mul hr
  apply h.identifies_proximalGradient hlip (isProperFunction_coe _) _ _ ht hs hx
  · exact (mem_intrinsicInterior_convexSubdiff_nuclearPenalty_iff hr).mpr ⟨W, hu, hk, hw, hn⟩
  · exact convex_realEpigraph_coe_iff.mpr (convexOn_nuclearNorm.smul hr.le)
  · exact (continuous_coe_real_ereal.comp (continuous_const.mul continuous_nuclearNorm)).lowerSemicontinuous

end Optimlib
