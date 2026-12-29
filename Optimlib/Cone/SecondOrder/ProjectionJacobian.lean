/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.ProjectionJacobianDeriv

/-!
# Bouligand and Clarke Jacobians of the second-order cone projection

Close the graph of ordinary derivatives in the three open regions. The
mixed graph has a compact set of direction and weight parameters. Conversely,
vary the radius and weight independently to reach every boundary parameter,
even at the vertex. Convexification takes place only after taking these limits.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open NormedSpace Set

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "Op" => V →L[ℝ] V
local notation "IdOp" => ContinuousLinearMap.id ℝ V

/-- Closed extensions of the three ordinary Jacobian formulas. In the mixed
region `x = r • (2t - 1, w)` fixes the direction and weight when `r > 0`.
At the vertex every unit `w` and every `t ∈ [0,1]` are admissible. -/
def socProjectionJacobianCases (x : V) : Set (Op) :=
  {A | (‖x.snd‖ ≤ x.fst ∧ A = IdOp) ∨ (x.fst ≤ -‖x.snd‖ ∧ A = 0) ∨
    (-‖x.snd‖ ≤ x.fst ∧ x.fst ≤ ‖x.snd‖ ∧
      ∃ w : E, ‖w‖ = 1 ∧ ∃ t ∈ Icc (0 : ℝ) 1,
        x = ‖x.snd‖ • WithLp.toLp 2 (2 * t - 1, w) ∧ A = socProjectionMixedCLM w t)}

variable [FiniteDimensional ℝ E] {x : WithLp 2 (ℝ × E)}

local notation "P" => coneProjection (secondOrderCone E)

/-- Compactness prevents loss of a common direction or weight when the
operators converge. This also works when the unit sphere is empty. -/
private theorem isClosed_cases :
    IsClosed {p : V × (Op) | p.2 ∈ socProjectionJacobianCases p.1} := by
  simp only [socProjectionJacobianCases, mem_ofPred_eq]
  simp only [ofPred_or, ofPred_and]
  refine IsClosed.union (IsClosed.inter ?_ ?_) (IsClosed.union (IsClosed.inter ?_ ?_)
    (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_eq continuous_snd continuous_const
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_eq continuous_snd continuous_const
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  let W := Metric.sphere (0 : E) 1
  let T := Icc (0 : ℝ) 1
  let S := {p : (V × (Op)) × (↥W × ↥T) |
    p.1.1 = ‖p.1.1.snd‖ • WithLp.toLp 2 (2 * p.2.2.val - 1, p.2.1.val) ∧
    p.1.2 = socProjectionMixedCLM p.2.1.val p.2.2.val}
  have hs : IsClosed S := by
    unfold S
    rw [ofPred_and]
    refine IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) (isClosed_eq (by fun_prop) ?_)
    exact continuous_socProjectionMixedCLM.comp'
      (show Continuous (fun p : (V × (Op)) × (↥W × ↥T) => (p.2.1.val, p.2.2.val)) by fun_prop)
  have he : {p : V × (Op) | ∃ w : E, ‖w‖ = 1 ∧ ∃ t ∈ Icc (0 : ℝ) 1,
      p.1 = ‖p.1.snd‖ • WithLp.toLp 2 (2 * t - 1, w) ∧ p.2 = socProjectionMixedCLM w t} =
      Prod.fst '' S := by
    ext p
    constructor
    · rintro ⟨w, hw, t, ht, hx, hA⟩
      exact ⟨(p, ⟨w, by simpa [W, Metric.mem_sphere] using hw⟩, ⟨t, ht⟩), ⟨hx, hA⟩, rfl⟩
    · rintro ⟨⟨p, w, t⟩, ⟨hx, hA⟩, rfl⟩
      exact ⟨w, by simp [W], t, t.property, hx, hA⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hs

omit [FiniteDimensional ℝ E] in
/-- Away from the axis the mixed parameters are unique. -/
private theorem mixed_iff (hl : -‖x.snd‖ ≤ x.fst) (hu : x.fst ≤ ‖x.snd‖)
    (hr : 0 < ‖x.snd‖) (A : Op) :
    (∃ w : E, ‖w‖ = 1 ∧ ∃ t ∈ Icc (0 : ℝ) 1,
      x = ‖x.snd‖ • WithLp.toLp 2 (2 * t - 1, w) ∧ A = socProjectionMixedCLM w t) ↔
    A = socProjectionMixedCLM (normalize x.snd) ((x.fst + ‖x.snd‖) / (2 * ‖x.snd‖)) := by
  have hd := mul_pos zero_lt_two hr
  constructor
  · rintro ⟨w, hw, t, _, hx, rfl⟩
    have hs : x.snd = ‖x.snd‖ • w := congrArg WithLp.snd hx
    have hf : x.fst = ‖x.snd‖ * (2 * t - 1) := congrArg WithLp.fst hx
    have hn : normalize x.snd = w := by
      rw [hs, normalize_smul_of_pos hr, normalize_eq_self_of_norm_eq_one hw]
    rw [hn, hf, show (‖x.snd‖ * (2 * t - 1) + ‖x.snd‖) / (2 * ‖x.snd‖) = t by
      rw [div_eq_iff hd.ne']; ring]
  · intro h
    refine ⟨normalize x.snd, norm_normalize (norm_pos_iff.mp hr), _, ⟨?_, ?_⟩, ?_, h⟩
    · exact div_nonneg (by linarith) hd.le
    · rw [div_le_iff₀ hd]
      linarith
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ (norm_smul_normalize x.snd).symm
    change x.fst = ‖x.snd‖ * (2 * ((x.fst + ‖x.snd‖) / (2 * ‖x.snd‖)) - 1)
    field_simp
    ring

private theorem cases_of_derivative {A : Op} (h : HasFDerivAt P A x) :
    A ∈ socProjectionJacobianCases x := by
  obtain ⟨hp, hn⟩ := differentiableAt_socProjection_iff.mp h.differentiableAt
  rcases hp.lt_or_gt with hu | hu
  · rcases hn.lt_or_gt with hl | hl
    · exact .inr (.inl ⟨hl.le, h.unique (hasFDerivAt_socProjection_neg_interior hl)⟩)
    · refine .inr (.inr ⟨hl.le, hu.le, ?_⟩)
      exact (mixed_iff hl.le hu.le (by linarith) A).mpr
        (h.unique (hasFDerivAt_socProjection_middle hl hu))
  · exact .inl ⟨hu.le, h.unique (hasFDerivAt_socProjection_interior hu)⟩

private theorem mixed_derivative {w : E} (hw : ‖w‖ = 1) {t r : ℝ}
    (hr : 0 < r) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasFDerivAt P (socProjectionMixedCLM w t) (r • WithLp.toLp 2 (2 * t - 1, w)) := by
  let y : V := r • WithLp.toLp 2 (2 * t - 1, w)
  have hf : y.fst = r * (2 * t - 1) := rfl
  have hs : ‖y.snd‖ = r := by
    change ‖r • w‖ = r
    rw [norm_smul, Real.norm_of_nonneg hr.le, hw, mul_one]
  have hl : -‖y.snd‖ < y.fst := by rw [hf, hs]; nlinarith [mul_pos hr ht.1]
  have hu : y.fst < ‖y.snd‖ := by rw [hf, hs]; nlinarith [mul_lt_mul_of_pos_left ht.2 hr]
  have he := (mixed_iff hl.le hu.le (hs.symm ▸ hr) (socProjectionMixedCLM w t)).mp
    ⟨w, hw, t, Ioo_subset_Icc_self ht, by rw [hs], rfl⟩
  rw [he]
  exact hasFDerivAt_socProjection_middle hl hu

/-- Independent limits in `r > 0` and `0 < t < 1` recover the endpoints and the vertex. -/
private theorem mixed_mem_bJacobian {w : E} (hw : ‖w‖ = 1) {t r : ℝ}
    (hr : 0 ≤ r) (ht : t ∈ Icc (0 : ℝ) 1) :
    socProjectionMixedCLM w t ∈ bJacobian P (r • WithLp.toLp 2 (2 * t - 1, w)) := by
  let g (p : ℝ × ℝ) : V × (Op) :=
    (p.1 • WithLp.toLp 2 (2 * p.2 - 1, w), socProjectionMixedCLM w p.2)
  have hc : Continuous g := by
    refine Continuous.prodMk (by fun_prop) ?_
    exact continuous_socProjectionMixedCLM.comp' (continuous_const.prodMk continuous_snd)
  have hm : MapsTo g (Ioi 0 ×ˢ Ioo 0 1) {p | HasFDerivAt P p.2 p.1} :=
    fun _ hp => mixed_derivative hw hp.1 hp.2
  have hrt : (r, t) ∈ closure (Ioi 0 ×ˢ Ioo 0 1) := by
    rw [closure_prod_eq, closure_Ioi, closure_Ioo zero_ne_one]
    exact ⟨hr, ht⟩
  exact hm.closure hc hrt

/-- The Bouligand Jacobian consists exactly of the closed extensions of the
three open-region derivatives, without any convex combinations. -/
theorem bJacobian_socProjection (x : V) : bJacobian P x = socProjectionJacobianCases x := by
  apply Set.Subset.antisymm
  · intro A hA
    have hs : {p : V × (Op) | HasFDerivAt P p.2 p.1} ⊆
        {p | p.2 ∈ socProjectionJacobianCases p.1} := fun _ h => cases_of_derivative h
    exact closure_minimal hs isClosed_cases hA
  · rintro A (⟨hp, rfl⟩ | ⟨hn, rfl⟩ | ⟨_, _, w, hw, t, ht, hx, rfl⟩)
    · have hm : MapsTo (fun s : ℝ => (WithLp.toLp 2 (s, x.snd), IdOp)) (Ioi ‖x.snd‖)
          {p | HasFDerivAt P p.2 p.1} := fun _ hs => hasFDerivAt_socProjection_interior hs
      exact hm.closure (by fun_prop) (show x.fst ∈ closure (Ioi ‖x.snd‖) by rwa [closure_Ioi])
    · have hm : MapsTo (fun s : ℝ => (WithLp.toLp 2 (s, x.snd), (0 : Op))) (Iio (-‖x.snd‖))
          {p | HasFDerivAt P p.2 p.1} := fun _ hs => hasFDerivAt_socProjection_neg_interior hs
      exact hm.closure (by fun_prop) (show x.fst ∈ closure (Iio (-‖x.snd‖)) by rwa [closure_Iio])
    · rw [hx]
      exact mixed_mem_bJacobian hw (norm_nonneg _) ht

/-- The Clarke Jacobian convexifies the reachable operators at this input. -/
theorem clarkeJacobian_socProjection (x : V) :
    clarkeJacobian P x = convexHull ℝ (socProjectionJacobianCases x) := by
  rw [clarkeJacobian, bJacobian_socProjection]

/-- Only the identity is reachable in the open cone. -/
theorem bJacobian_socProjection_interior (hx : ‖x.snd‖ < x.fst) :
    bJacobian P x = {IdOp} := by
  have hn : ¬x.fst ≤ -‖x.snd‖ := by linarith [norm_nonneg x.snd]
  ext A
  simp [bJacobian_socProjection, socProjectionJacobianCases, hx.le, hx.not_ge, hn]

/-- Only the zero operator is reachable in the open negative cone. -/
theorem bJacobian_socProjection_neg_interior (hx : x.fst < -‖x.snd‖) :
    bJacobian P x = {0} := by
  have hp : ¬‖x.snd‖ ≤ x.fst := by linarith [norm_nonneg x.snd]
  ext A
  simp [bJacobian_socProjection, socProjectionJacobianCases, hx.le, hx.not_ge, hp]

/-- The mixed region has a unique operator determined by the spatial direction and weight. -/
theorem bJacobian_socProjection_middle (hl : -‖x.snd‖ < x.fst) (hu : x.fst < ‖x.snd‖) :
    bJacobian P x = {(socProjectionMixedCLM (normalize x.snd)
      ((x.fst + ‖x.snd‖) / (2 * ‖x.snd‖)))} := by
  ext A
  simp only [bJacobian_socProjection, socProjectionJacobianCases, mem_ofPred_eq,
    hl.not_ge, hu.not_ge, hl.le, hu.le, false_and, false_or, true_and, mem_singleton_iff]
  exact mixed_iff hl.le hu.le (by linarith) A

/-- A nonzero point of the positive boundary admits the identity and weight one. -/
theorem bJacobian_socProjection_boundary (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst) :
    bJacobian P x = {IdOp, socProjectionMixedCLM (normalize x.snd) 1} := by
  have hr : 0 < ‖x.snd‖ := hx ▸ hp
  have hl : -‖x.snd‖ < x.fst := by linarith
  ext A
  simp only [bJacobian_socProjection, socProjectionJacobianCases, mem_ofPred_eq,
    hx.ge, hl.not_ge, hl.le, hx.le, true_and, false_and, false_or, mem_insert_iff,
    mem_singleton_iff, mixed_iff hl.le hx.le hr A]
  rw [hx, ← two_mul, div_self (mul_pos zero_lt_two hr).ne']

/-- A nonzero point of the negative boundary admits zero and weight zero. -/
theorem bJacobian_socProjection_neg_boundary (hx : x.fst = -‖x.snd‖) (hn : x.fst < 0) :
    bJacobian P x = {0, socProjectionMixedCLM (normalize x.snd) 0} := by
  have hr : 0 < ‖x.snd‖ := by linarith
  have hu : x.fst < ‖x.snd‖ := by linarith
  ext A
  simp only [bJacobian_socProjection, socProjectionJacobianCases, mem_ofPred_eq,
    hu.not_ge, hx.le, hx.ge, hu.le, true_and, false_and, false_or, mem_insert_iff,
    mem_singleton_iff, mixed_iff hx.ge hu.le hr A]
  rw [hx, neg_add_cancel, zero_div]

/-- At the vertex the sphere contributes no cases in spatial dimension zero. -/
theorem mem_bJacobian_socProjection_zero (A : Op) :
    A ∈ bJacobian P 0 ↔ A = IdOp ∨ A = 0 ∨
      ∃ w : E, ‖w‖ = 1 ∧ ∃ t ∈ Icc (0 : ℝ) 1, A = socProjectionMixedCLM w t := by
  simp [bJacobian_socProjection, socProjectionJacobianCases]

end Optimlib
