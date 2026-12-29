/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.SecondSupport

/-!
# Second-order support at two nonzero complementary points

The tangent cone here is a subspace. Testing the regular normal on coupled
velocities eliminates the free part of each acceleration, leaving the curvature
of the first cone and the angular term from the coupling equation.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "Ω" => socComplementaritySet E
local notation "Ω₂" => socComplementarityPairs E
local notation "pair" => WithLp.toLp 2

variable {x y d w u v : WithLp 2 (ℝ × E)}

private theorem soc_inner (a b : V) : ⟪a, b⟫ = a.fst * b.fst + ⟪a.snd, b.snd⟫ := by
  rw [WithLp.prod_inner_apply, Real.inner_apply]
  rfl

private theorem reflect_smul_reflect (t : ℝ) (a : V) :
    socReflect (t • socReflect a) = t • a := by
  simp [socReflect, WithLp.ext_iff, Prod.ext_iff]

private theorem reflect_adjoint (a b : V) : ⟪a, socReflect b⟫ = ⟪socReflect a, b⟫ := by
  rw [real_inner_comm, socReflect_inner, socReflect_inner, real_inner_comm b.snd, mul_comm]

variable [FiniteDimensional ℝ E]

/-- Remove the scalar curvature component of `r` before testing the normal
on the resulting velocity and its scaled reflection. -/
private theorem coupled_normal_identity (hxy : (x, y) ∈ Ω) (hx : 0 < x.fst) (hy : 0 < y.fst)
    (hn : pair (u, v) ∈ regularNormalConeAt Ω₂ (pair (x, y))) (r : V) :
    x.fst * ⟪u, r⟫ + y.fst * ⟪socReflect v, r⟫ =
      (x.fst * u.fst + y.fst * v.fst) * (⟪socReflect x, r⟫ / x.fst) := by
  let t := ⟪socReflect x, r⟫ / x.fst
  let a := r - t • socUnit E
  have he (z : V) : ⟪z, socUnit E⟫ = z.fst := by simp [socUnit, WithLp.prod_inner_apply]
  have ha : ⟪socReflect x, a⟫ = 0 := by
    unfold a
    rw [inner_sub_right, real_inner_smul_right, he]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hx.ne').symm
  have h := (mem_regularNormalConeAt_socComplementarityPairs_both hxy hx hy u v).mp hn
  have hz := h (x.fst • a) (y.fst • socReflect a)
    (by rw [real_inner_smul_left, real_inner_comm, (socComplementarity_boundary hxy hx hy).2.2,
      real_inner_smul_left, ha, mul_zero, mul_zero])
    (by rw [real_inner_smul_left, real_inner_comm, reflect_adjoint, ha, mul_zero])
    ⟨0, by rw [reflect_smul_reflect, smul_comm, sub_self, zero_smul]⟩
  simp only [a, t, real_inner_smul_right, reflect_adjoint, inner_sub_right, he,
    show (socReflect v).fst = v.fst from rfl] at hz
  linarith only [hz]

/-- The second normal component is perpendicular to its base ray. -/
private theorem coupled_normal_ray (hxy : (x, y) ∈ Ω) (hx : 0 < x.fst) (hy : 0 < y.fst)
    (hn : pair (u, v) ∈ regularNormalConeAt Ω₂ (pair (x, y))) :
    ⟪v.snd, x.snd⟫ = x.fst * v.fst ∧ ⟪v.snd, y.snd⟫ = -(y.fst * v.fst) := by
  have h := (mem_regularNormalConeAt_socComplementarityPairs_both hxy hx hy u v).mp hn
  have he := (socComplementarity_boundary hxy hx hy).2.2
  have hr := (congrArg socReflect he).trans (reflect_smul_reflect _ _)
  have hv := h 0 y (inner_zero_left _) ((real_inner_comm _ _).trans hxy.2.2)
    ⟨y.fst, by rw [smul_zero, sub_zero, hr, smul_smul, mul_div_cancel₀ _ hx.ne']⟩
  rw [inner_zero_right, zero_add] at hv
  constructor
  · rw [he, real_inner_smul_right, mul_eq_zero_iff_left (div_pos hy hx).ne',
      reflect_adjoint, socReflect_inner, sub_eq_zero, mul_comm] at hv
    exact hv.symm
  · rw [soc_inner] at hv
    linarith only [hv]

/-- Equation (38) of Chen, Ye, Zhang and Zhou (2019), before multiplication
by `x.fst * w.fst - y.fst * d.fst`. -/
private theorem coupled_angular_inner (hxy : (x, y) ∈ Ω) (hx : 0 < x.fst) (hy : 0 < y.fst)
    (hn : pair (u, v) ∈ regularNormalConeAt Ω₂ (pair (x, y)))
    (hd : ⟪socReflect x, d⟫ = 0) (hw : ⟪socReflect y, w⟫ = 0) :
    ⟪v.snd, unitFirst y.snd w.snd - unitFirst x.snd d.snd⟫ = (⟪w, v⟫ - ⟪d, u⟫) / y.fst := by
  obtain ⟨hxb, hyb, _⟩ := socComplementarity_boundary hxy hx hy
  obtain ⟨hvx, hvy⟩ := coupled_normal_ray hxy hx hy hn
  have hu := coupled_normal_identity hxy hx hy hn d
  rw [hd, zero_div, mul_zero, socReflect_inner, real_inner_comm d u] at hu
  rw [socReflect_inner_radial hxb, mul_eq_zero_iff_left hx.ne', sub_eq_zero] at hd
  rw [socReflect_inner_radial hyb, mul_eq_zero_iff_left hy.ne', sub_eq_zero] at hw
  simp only [unitFirst, ← hd, ← hw, NormedSpace.normalize, inner_sub_right,
    real_inner_smul_right, ← hxb, ← hyb, hvx, hvy, mul_neg,
    inv_mul_cancel_left₀ hx.ne', inv_mul_cancel_left₀ hy.ne']
  rw [real_inner_comm v w, soc_inner v w]
  field_simp
  linarith only [hu]

/-- Every acceleration gives the same pairing: the regular normal annihilates
the homogeneous part of the second-order coupling equation. -/
private theorem coupled_acceleration_inner (hxy : (x, y) ∈ Ω) (hx : 0 < x.fst) (hy : 0 < y.fst)
    (hdw : (d, w) ∈ posTangentConeAt Ω (x, y))
    (hn : pair (u, v) ∈ regularNormalConeAt Ω₂ (pair (x, y))) (p q : V)
    (hpq : (p, q) ∈ secondOrderTangentSet Ω (x, y) (d, w)) :
    ⟪u, p⟫ + ⟪v, q⟫ = (x.fst * u.fst + y.fst * v.fst) / x.fst ^ 2 *
      (‖d.snd‖ ^ 2 - d.fst ^ 2) + (x.fst * w.fst - y.fst * d.fst) / (x.fst * y.fst) *
      (⟪w, v⟫ - ⟪d, u⟫) := by
  obtain ⟨hd, hw, _⟩ := (mem_posTangentConeAt_socComplementaritySet_both hxy hx hy d w).mp hdw
  obtain ⟨hxb, _, he⟩ := socComplementarity_boundary hxy hx hy
  rw [real_inner_comm, he, real_inner_smul_left, mul_eq_zero_iff_left (div_pos hy hx).ne'] at hd
  have hw' : ⟪socReflect y, w⟫ = 0 := by
    rw [(congrArg socReflect he).trans (reflect_smul_reflect _ _), real_inner_smul_left,
      real_inner_comm, hw, mul_zero]
  obtain ⟨hp, _, hc⟩ :=
    (mem_secondOrderTangentSet_socComplementaritySet_both hxy hx hy hdw p q).mp hpq
  rw [mem_frontier_secondOrderTangentSet_soc_boundary hxb hx hd] at hp
  have hu := coupled_normal_identity hxy hx hy hn p
  rw [← hp, socReflect_inner] at hu
  obtain ⟨hvx, hvy⟩ := coupled_normal_ray hxy hx hy hn
  have h := congrArg (fun z => ⟪v.snd, z⟫) hc
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hvx, hvy,
    coupled_angular_inner hxy hx hy hn hd hw'] at h
  rw [soc_inner v q]
  apply mul_left_cancel₀ hx.ne'
  trans (x.fst * u.fst + y.fst * v.fst) * ((‖d.snd‖ ^ 2 - d.fst ^ 2) / x.fst) +
    (x.fst * w.fst - y.fst * d.fst) * ((⟪w, v⟫ - ⟪d, u⟫) / y.fst)
  · linarith only [hu, h]
  · field_simp

/-- Chen, Ye, Zhang and Zhou (2019), Proposition 5.5, both points nonzero.
Orthogonality to the velocity follows from regular normality in this case. -/
theorem socSecondSupport_both (hxy : (x, y) ∈ Ω) (hx : 0 < x.fst) (hy : 0 < y.fst)
    (hdw : (d, w) ∈ posTangentConeAt Ω (x, y))
    (hn : pair (u, v) ∈ regularNormalConeAt Ω₂ (pair (x, y))) :
    socSecondSupport x y d w u v =
      (↑((x.fst * u.fst + y.fst * v.fst) / x.fst ^ 2 * (‖d.snd‖ ^ 2 - d.fst ^ 2) +
        (x.fst * w.fst - y.fst * d.fst) / (x.fst * y.fst) * (⟪w, v⟫ - ⟪d, u⟫) : ℝ) : EReal) := by
  have h := coupled_acceleration_inner hxy hx hy hdw hn
  obtain ⟨p, q, hpq⟩ := exists_mem_secondOrderTangentSet_socComplementaritySet hxy hdw
  exact socSecondSupport_eq_of_max (fun a b hab => (h a b hab).le) ⟨p, q, hpq, h p q hpq⟩

end Optimlib
