/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.SecondSupport
public import Optimlib.Optimality.Preimage

/-!
# Second-order necessary conditions for SOC complementarity constraints

Chen, Ye, Zhang and Zhou (2019), Theorem 5.4. The nondegeneracy condition
uses the translation subspace, not the linear span of the tangent cone.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "W" => WithLp 2 (V × V)
local notation "Ω" => socComplementarityPairs E

theorem isClosed_socComplementarityPairs [CompleteSpace E] : IsClosed (socComplementarityPairs E) := by
  let P := coneProjection (secondOrderCone E)
  have hP : Continuous P := (lipschitzWith_coneProjection _).continuous
  have he : socComplementarityPairs E = {z : W | P (z.fst - z.snd) = z.fst} := by
    ext z
    exact mem_socComplementaritySet_iff z.fst z.snd
  have hf := (WithLp.prod_continuous_ofLp 2 V V).fst
  have hs := (WithLp.prod_continuous_ofLp 2 V V).snd
  rw [he]
  exact isClosed_eq (hP.comp (hf.sub hs)) hf

/-- Equation (32): the linearized range plus the lineality space fills the codomain. -/
def socNondegenerate (F : X → W) (x : X) : Prop :=
  ∀ z : W, ∃ d : X, ∃ l : W, l.ofLp ∈ socTangentLineality (F x).fst (F x).snd ∧
    z = fderiv ℝ F x d + l

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
  {f : X → ℝ} {F : X → WithLp 2 (WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E))} {x : X}

/-- All three multiplier sets are the same singleton. For every critical direction,
the Lagrangian Hessian bounds the support of the second-order tangent set. -/
theorem socMPCC_secondOrder (hx : F x ∈ Ω) (hf : ContDiffAt ℝ 2 f x)
    (hF : ContDiffAt ℝ 2 F x) (hmin : IsLocalMinOn f (F ⁻¹' Ω) x)
    (hnd : socNondegenerate F x) :
    ∃ w : W, normalMultiplierSet f (fderiv ℝ F x) x (regularNormalConeAt Ω (F x)) = {w} ∧
      normalMultiplierSet f (fderiv ℝ F x) x (limitingNormalConeAt Ω (F x)) = {w} ∧
      normalMultiplierSet f (fderiv ℝ F x) x (clarkeNormalConeAt Ω (F x)) = {w} ∧
      ∀ d ∈ preimageCriticalCone f F Ω x,
        supportFunction (secondOrderTangentSet Ω (F x) (fderiv ℝ F x d)) w ≤
          (directionalSecond (preimageLagrangian f F w) x d : EReal) := by
  have hxy : ((F x).fst, (F x).snd) ∈ socComplementaritySet E := hx
  let L := (socTangentLinealitySubmodule hxy).comap
    (WithLp.prodContinuousLinearEquiv 2 ℝ V V).toLinearEquiv.toLinearMap
  refine secondOrder_preimage (isClosed_socComplementarityPairs (E := E)) hx hf hF hmin L ?_ hnd ?_
  · ext z
    exact ((mem_clarkeTangentConeAt_socComplementarityPairs_iff
      (F x).fst (F x).snd z.fst z.snd).trans
      (Set.ext_iff.mp (clarkeTangentConeAt_socComplementaritySet hxy) z.ofLp)).symm
  · intro d hd a ha l hl
    have ht := (mem_posTangentConeAt_socComplementarityPairs_iff hxy d.fst d.snd).mp hd
    have hb := (mem_secondOrderTangentSet_socComplementarityPairs_iff
      (F x).fst (F x).snd d.fst d.snd a.fst a.snd).mp ha
    exact (mem_secondOrderTangentSet_socComplementarityPairs_iff (F x).fst (F x).snd
      d.fst d.snd (a + l).fst (a + l).snd).mpr
        (add_mem_secondOrderTangentSet_socComplementaritySet hxy ht hb (b := l.ofLp) hl)

end Optimlib
