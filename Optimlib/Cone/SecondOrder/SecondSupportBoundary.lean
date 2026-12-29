/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.SecondSupport

/-!
# Second-order support at a single nonzero SOC boundary point

Chen, Ye, Zhang and Zhou (2019), Proposition 5.5, cases (ii) and (iii).
When the partner starts moving, its acceleration contributes two mixed terms.
When it stays still, the curvature bound is attained with zero partner acceleration.
-/

@[expose] public section

set_option autoImplicit false

open NormedSpace
open scoped RealInnerProductSpace

namespace Optimlib

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "Ω" => socComplementaritySet E
local notation "Ω₂" => socComplementarityPairs E
local notation "pair" => (WithLp.toLp 2 : V × V → WithLp 2 (V × V))

private theorem support_swap_le (x y d w u v : V) :
    socSecondSupport y x w d v u ≤ socSecondSupport x y d w u v := by
  unfold socSecondSupport supportFunction
  refine iSup_le fun z => iSup_le fun hz => ?_
  obtain ⟨⟨q, p⟩⟩ := z
  have hpq := (mem_secondOrderTangentSet_socComplementaritySet_swap x y d w p q).mp
    ((mem_secondOrderTangentSet_socComplementarityPairs_iff y x w d q p).mp hz)
  refine le_iSup_of_le (pair (p, q)) (le_iSup_of_le
    ((mem_secondOrderTangentSet_socComplementarityPairs_iff x y d w p q).mpr hpq) ?_)
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply (pair (u, v)), add_comm]

/-- Simultaneously exchanging both components preserves the support, even at infinity. -/
theorem socSecondSupport_swap (x y d w u v : V) :
    socSecondSupport y x w d v u = socSecondSupport x y d w u v :=
  le_antisymm (support_swap_le x y d w u v) (support_swap_le y x w d v u)

variable {x y d w u v : WithLp 2 (ℝ × E)}

private theorem boundary_pair (hx : x.fst = ‖x.snd‖) : (x, 0) ∈ Ω :=
  ⟨(mem_secondOrderCone _).mpr hx.ge, (secondOrderCone E).zero_mem, inner_zero_right _⟩

/-- The free scalar acceleration cancels because the partner normal annihilates the ray. -/
private theorem moving_partner_inner (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst)
    (hd : ⟪socReflect x, d⟫ = 0) (hw : ∃ c : ℝ, 0 < c ∧ w = c • socReflect x)
    (hv : ⟪v, w⟫ = 0) {q : V}
    (hq : q.snd = (-q.fst) • normalize x.snd - (2 * w.fst) • unitFirst x.snd d.snd) :
    ⟪v, q⟫ = -(2 * w.fst * ⟪d.snd, v.snd⟫ / ‖x.snd‖) -
      2 * d.fst * ⟪w.snd, v.snd⟫ / ‖x.snd‖ := by
  obtain ⟨c, hc, hw⟩ := hw
  have hw₂ : w.snd = (-w.fst) • normalize x.snd := by
    rw [hw]
    simp [socReflect, hx, mul_smul, norm_smul_normalize]
  rw [hw, real_inner_smul_right, mul_eq_zero_iff_left hc.ne', real_inner_comm,
    socReflect_inner_radial hx, mul_eq_zero_iff_left hp.ne', sub_eq_zero, radialFirst] at hv
  rw [socReflect_inner_radial hx, mul_eq_zero_iff_left hp.ne', sub_eq_zero] at hd
  rw [real_inner_comm, WithLp.prod_inner_apply, Real.inner_apply]
  change q.fst * v.fst + ⟪q.snd, v.snd⟫ = _
  simp only [hq, hw₂, unitFirst, ← hd, hv, inner_sub_left, real_inner_smul_left]
  ring

variable [FiniteDimensional ℝ E]

/-- A strictly inward velocity forces zero partner velocity and zero support. -/
theorem socSecondSupport_left_inward (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst)
    (hd : 0 < ⟪socReflect x, d⟫) (hdw : (d, w) ∈ posTangentConeAt Ω (x, 0))
    (hn : pair (u, v) ∈ regularNormalConeAt Ω₂ (pair (x, 0))) (ho : ⟪u, d⟫ + ⟪v, w⟫ = 0) :
    socSecondSupport x 0 d w u v = 0 := by
  have hw := ((mem_posTangentConeAt_socComplementaritySet_left hx hp d w).mp hdw).resolve_right
    (fun h => hd.ne' h.1)
  obtain ⟨_, rfl⟩ := hw
  obtain ⟨⟨τ, _, rfl⟩, _⟩ := (mem_regularNormalConeAt_socComplementarityPairs_left hx hp u v).mp hn
  rw [inner_zero_right, add_zero, real_inner_smul_left, mul_eq_zero_iff_right hd.ne'] at ho
  rw [ho, zero_smul, ← EReal.coe_zero]
  apply socSecondSupport_eq_of_max
  · intro p q h
    rw [(mem_secondOrderTangentSet_socComplementaritySet_left_interior hx hp hd p q).mp h]
    simp
  · exact ⟨0, 0, (mem_secondOrderTangentSet_socComplementaritySet_left_interior hx hp hd 0 0).mpr
      rfl, by simp⟩

/-- With zero partner velocity, the second branch cannot improve on the curvature bound. -/
private theorem support_left_zero (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst)
    (hd : ⟪socReflect x, d⟫ = 0) {τ : ℝ} (hτ : 0 ≤ τ) (hv : ⟪v, socReflect x⟫ ≤ 0) :
    socSecondSupport x 0 d 0 (-τ • socReflect x) v =
      ↑(-τ * (‖d.snd‖ ^ 2 - d.fst ^ 2) : ℝ) := by
  apply socSecondSupport_eq_of_max
  · intro p q h
    rw [real_inner_smul_left]
    rcases (mem_secondOrderTangentSet_socComplementaritySet_left_zero hx hp hd p q).mp h with
      ⟨hm, rfl⟩ | ⟨hm, c, hc, rfl⟩
    · rw [inner_zero_right, add_zero]
      exact mul_le_mul_of_nonpos_left ((mem_secondOrderTangentSet_soc_boundary hx hp hd p).mp hm)
        (neg_nonpos.mpr hτ)
    · rw [(mem_frontier_secondOrderTangentSet_soc_boundary hx hp hd p).mp hm,
        real_inner_smul_right, add_le_iff_nonpos_right]
      exact mul_nonpos_of_nonneg_of_nonpos hc hv
  · let p : V := WithLp.toLp 2 ((‖d.snd‖ ^ 2 - d.fst ^ 2) / x.fst, (0 : E))
    have he : ⟪socReflect x, p⟫ = ‖d.snd‖ ^ 2 - d.fst ^ 2 := by
      rw [socReflect_inner]
      simp [p, mul_div_cancel₀ _ hp.ne']
    refine ⟨p, 0, (mem_secondOrderTangentSet_socComplementaritySet_left_zero hx hp hd p 0).mpr
      (.inl ⟨(mem_secondOrderTangentSet_soc_boundary hx hp hd p).mpr he.ge, rfl⟩), ?_⟩
    rw [real_inner_smul_left, he, inner_zero_right, add_zero]

/-- Support at `(x,0)` for a velocity tangent to the nonzero boundary at `x`. -/
theorem socSecondSupport_left (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst)
    (hd : ⟪socReflect x, d⟫ = 0) (hdw : (d, w) ∈ posTangentConeAt Ω (x, 0))
    (hn : pair (u, v) ∈ regularNormalConeAt Ω₂ (pair (x, 0))) (ho : ⟪u, d⟫ + ⟪v, w⟫ = 0) :
    socSecondSupport x 0 d w u v =
      ↑((u.fst / x.fst) * (‖d.snd‖ ^ 2 - d.fst ^ 2) - 2 * w.fst * ⟪d.snd, v.snd⟫ / ‖x.snd‖ -
        2 * d.fst * ⟪w.snd, v.snd⟫ / ‖x.snd‖ : ℝ) := by
  obtain ⟨⟨τ, hτ, rfl⟩, hv⟩ := (mem_regularNormalConeAt_socComplementarityPairs_left hx hp u v).mp hn
  have hcoef : (-τ • socReflect x).fst / x.fst = -τ := mul_div_cancel_right₀ _ hp.ne'
  rw [hcoef]
  by_cases hw : w = 0
  · subst w
    simpa using support_left_zero hx hp hd hτ hv
  have hpos : ∃ c : ℝ, 0 < c ∧ w = c • socReflect x := by
    obtain ⟨_, c, hc, he⟩ := ((mem_posTangentConeAt_socComplementaritySet_left hx hp d w).mp
      hdw).resolve_left (fun h => hw h.2)
    exact ⟨c, hc.lt_of_ne (by rintro rfl; simp [he] at hw), he⟩
  rw [real_inner_smul_left, hd, mul_zero, zero_add] at ho
  have he (p q : V) (h : (p, q) ∈ secondOrderTangentSet Ω (x, 0) (d, w)) :
      ⟪-τ • socReflect x, p⟫ + ⟪v, q⟫ =
        -τ * (‖d.snd‖ ^ 2 - d.fst ^ 2) - 2 * w.fst * ⟪d.snd, v.snd⟫ / ‖x.snd‖ -
          2 * d.fst * ⟪w.snd, v.snd⟫ / ‖x.snd‖ := by
    obtain ⟨hm, hq⟩ :=
      (mem_secondOrderTangentSet_socComplementaritySet_left_pos hx hp hd hpos p q).mp h
    rw [real_inner_smul_left, (mem_frontier_secondOrderTangentSet_soc_boundary hx hp hd p).mp hm,
      moving_partner_inner hx hp hd hpos ho hq, ← add_sub_assoc, ← sub_eq_add_neg]
  obtain ⟨p, q, hm⟩ := exists_mem_secondOrderTangentSet_socComplementaritySet (boundary_pair hx) hdw
  exact socSecondSupport_eq_of_max (fun a b h => (he a b h).le) ⟨p, q, hm, he p q hm⟩

/-- Inward velocity at the nonzero right component. -/
theorem socSecondSupport_right_inward (hy : y.fst = ‖y.snd‖) (hp : 0 < y.fst)
    (hw : 0 < ⟪socReflect y, w⟫) (hdw : (d, w) ∈ posTangentConeAt Ω (0, y))
    (hn : pair (u, v) ∈ regularNormalConeAt Ω₂ (pair (0, y))) (ho : ⟪u, d⟫ + ⟪v, w⟫ = 0) :
    socSecondSupport 0 y d w u v = 0 := by
  rw [socSecondSupport_swap y 0 w d v u]
  exact socSecondSupport_left_inward hy hp hw
    ((mem_posTangentConeAt_socComplementaritySet_swap y 0 w d).mp hdw)
    ((mem_regularNormalConeAt_socComplementarityPairs_swap (boundary_pair hy) v u).mp hn)
    ((add_comm _ _).trans ho)

/-- Tangential velocity at the nonzero right component. -/
theorem socSecondSupport_right (hy : y.fst = ‖y.snd‖) (hp : 0 < y.fst)
    (hw : ⟪socReflect y, w⟫ = 0) (hdw : (d, w) ∈ posTangentConeAt Ω (0, y))
    (hn : pair (u, v) ∈ regularNormalConeAt Ω₂ (pair (0, y))) (ho : ⟪u, d⟫ + ⟪v, w⟫ = 0) :
    socSecondSupport 0 y d w u v =
      ↑((v.fst / y.fst) * (‖w.snd‖ ^ 2 - w.fst ^ 2) - 2 * d.fst * ⟪w.snd, u.snd⟫ / ‖y.snd‖ -
        2 * w.fst * ⟪d.snd, u.snd⟫ / ‖y.snd‖ : ℝ) := by
  rw [socSecondSupport_swap y 0 w d v u]
  exact socSecondSupport_left hy hp hw
    ((mem_posTangentConeAt_socComplementaritySet_swap y 0 w d).mp hdw)
    ((mem_regularNormalConeAt_socComplementarityPairs_swap (boundary_pair hy) v u).mp hn)
    ((add_comm _ _).trans ho)

end

end Optimlib
