/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.ComplementarityNormal
public import Optimlib.Cone.SecondOrder.LimitingCoderivative
public import Optimlib.Cone.SecondOrder.VertexCoderivative

/-!
# Limiting normals to the SOC complementarity set

Pull back the projection coderivative through `(x,y) ↦ (x-y,x)`. At a single
nonzero boundary point the two smooth limits supplement the regular normals.
At the vertex the union also includes every mixed weight in `[0,1]`. No convex
hull is taken. The formulas include zero spatial dimension: then there is no
unit spatial direction and only the open axes and the vertex occur.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open NormedSpace
open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "Ω" => socComplementaritySet E
local notation "Ω₂" => socComplementarityPairs E
local notation "pair" => (WithLp.toLp 2 : V × V → WithLp 2 (V × V))

/-- The two axes, the negative product cone, and the mixed and two boundary
families from Outrata and Sun (2008), equation (2.10), in normal coordinates. -/
def socComplementarityVertexNormal (a b : V) : Prop :=
  a = 0 ∨ b = 0 ∨ (-a ∈ secondOrderCone E ∧ -b ∈ secondOrderCone E) ∨
    ∃ w : E, ‖w‖ = 1 ∧
      ((∃ t ∈ Set.Icc (0 : ℝ) 1, -b = socProjectionMixedDeriv w t (-b - a)) ∨
       ((∃ τ : ℝ, 0 ≤ τ ∧ -a = τ • socFrameMin w) ∧ ⟪b, socFrameMin w⟫ ≤ 0) ∨
       ((∃ τ : ℝ, 0 ≤ τ ∧ -b = τ • socFrameMax w) ∧ ⟪a, socFrameMax w⟫ ≤ 0))

private theorem complementary_zero {x : V} (hx : ‖x.snd‖ ≤ x.fst) : (x, 0) ∈ Ω :=
  ⟨(mem_secondOrderCone _).mpr hx, (secondOrderCone E).zero_mem, inner_zero_right _⟩

/-- The weight-one derivative removes exactly the component on the minimum frame. -/
private theorem mixed_one_iff {w : E} (hw : ‖w‖ = 1) (a b : V) :
    -b = socProjectionMixedDeriv w 1 (-b - a) ↔
      ⟪b, socFrameMin w⟫ = 0 ∧ ∃ τ : ℝ, a = τ • socFrameMin w := by
  have hc := norm_socFrameMin_sq hw
  rw [socProjectionMixedDeriv_one, sub_sub, eq_comm, sub_eq_self, add_eq_zero_iff_eq_neg,
    ← neg_smul, inner_sub_left, inner_neg_left]
  constructor
  · intro h
    refine ⟨?_, _, h⟩
    have he := congrArg (fun z : V => ⟪z, socFrameMin w⟫) h
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hc] at he
    linarith
  · rintro ⟨hb, τ, rfl⟩
    rw [hb, real_inner_smul_left, real_inner_self_eq_norm_sq, hc]
    congr 1
    ring

private theorem mixed_one_reflect_iff {x : V} (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst)
    (a b : V) :
    -b = socProjectionMixedDeriv (normalize x.snd) 1 (-b - a) ↔
      ⟪b, socReflect x⟫ = 0 ∧ ∃ τ : ℝ, a = τ • socReflect x := by
  have hn : ‖normalize x.snd‖ = 1 := norm_normalize (norm_ne_zero_iff.mp (hx ▸ hp.ne'))
  have he : socReflect x = (2 * x.fst) • socFrameMin (normalize x.snd) := by
    rw [socFrameMin, smul_smul, mul_one_div, mul_div_cancel_left₀ _ two_ne_zero]
    apply WithLp.ofLp_injective 2
    simp [socReflect, hx, norm_smul_normalize]
  have ht := (mul_pos zero_lt_two hp).ne'
  rw [mixed_one_iff hn, he, real_inner_smul_right, mul_eq_zero_iff_left ht]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨τ / (2 * x.fst), by rw [smul_smul, div_mul_cancel₀ _ ht]⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨_, smul_smul _ _ _⟩

variable [FiniteDimensional ℝ E]

/-- A normal `(a,b)` corresponds to coderivative input `-b-a` and output `-b`. -/
theorem mem_limitingNormalConeAt_socComplementarityPairs_iff_coderivative {x y : V}
    (hxy : (x, y) ∈ Ω) (a b : V) :
    pair (a, b) ∈ limitingNormalConeAt Ω₂ (pair (x, y)) ↔
      -b ∈ socProjectionLimitingCoderivative (x - y) (-b - a) := by
  rw [mem_socProjectionLimitingCoderivative_iff_normal hxy, sub_sub_cancel, neg_neg]

private theorem swap_limiting {x y a b : V} (hyx : (y, x) ∈ Ω)
    (h : pair (a, b) ∈ limitingNormalConeAt Ω₂ (pair (x, y))) :
    pair (b, a) ∈ limitingNormalConeAt Ω₂ (pair (y, x)) := by
  let f (z : WithLp 2 (V × V)) := pair (z.snd, z.fst)
  have hf : Continuous f := (WithLp.prod_continuous_toLp 2 V V).comp
    (continuous_swap.comp (WithLp.prod_continuous_ofLp 2 V V))
  obtain ⟨-, z, u, hz, hu, hn⟩ := h
  refine ⟨hyx, f ∘ z, f ∘ u,
    (hf.tendsto _).comp hz, (hf.tendsto _).comp hu, fun n => ?_⟩
  exact (mem_regularNormalConeAt_socComplementarityPairs_swap (x := (z n).fst) (y := (z n).snd)
    (hn n).1 (u n).fst (u n).snd).mpr (hn n)

theorem mem_limitingNormalConeAt_socComplementarityPairs_swap {x y : V} (hxy : (x, y) ∈ Ω)
    (a b : V) :
    pair (b, a) ∈ limitingNormalConeAt Ω₂ (pair (y, x)) ↔
      pair (a, b) ∈ limitingNormalConeAt Ω₂ (pair (x, y)) := by
  exact ⟨swap_limiting hxy, swap_limiting ((mem_socComplementaritySet_swap x y).mpr hxy)⟩

theorem mem_limitingNormalConeAt_socComplementarityPairs_interior_left {x : V}
    (hx : ‖x.snd‖ < x.fst) (a b : V) :
    pair (a, b) ∈ limitingNormalConeAt Ω₂ (pair (x, 0)) ↔ a = 0 := by
  rw [mem_limitingNormalConeAt_socComplementarityPairs_iff_coderivative
    (complementary_zero hx.le), sub_zero, mem_socProjectionLimitingCoderivative_interior hx,
    eq_comm, sub_eq_self]

theorem mem_limitingNormalConeAt_socComplementarityPairs_interior_right {y : V}
    (hy : ‖y.snd‖ < y.fst) (a b : V) :
    pair (a, b) ∈ limitingNormalConeAt Ω₂ (pair (0, y)) ↔ b = 0 := by
  rw [mem_limitingNormalConeAt_socComplementarityPairs_swap (complementary_zero hy.le),
    mem_limitingNormalConeAt_socComplementarityPairs_interior_left hy]

/-- The difference lies in the smooth mixed region. The derivative is self-adjoint. -/
theorem mem_limitingNormalConeAt_socComplementarityPairs_both {x y : V} (hxy : (x, y) ∈ Ω)
    (hx : 0 < x.fst) (hy : 0 < y.fst) (a b : V) :
    pair (a, b) ∈ limitingNormalConeAt Ω₂ (pair (x, y)) ↔
      -b = socProjectionMixedDeriv (normalize x.snd) (x.fst / (x.fst + y.fst)) (-b - a) := by
  obtain ⟨hr, hu⟩ := socComplementarity_sub_frame hxy hx hy
  have hl : -‖(x - y).snd‖ < (x - y).fst := by rw [hr, WithLp.sub_fst]; linarith
  have hh : (x - y).fst < ‖(x - y).snd‖ := by rw [hr, WithLp.sub_fst]; linarith
  rw [mem_limitingNormalConeAt_socComplementarityPairs_iff_coderivative hxy,
    mem_socProjectionLimitingCoderivative_middle hl hh, hr, hu, WithLp.sub_fst,
    show x.fst - y.fst + (x.fst + y.fst) = 2 * x.fst by ring,
    mul_div_mul_left _ _ two_ne_zero]

/-- The interior limit, the mixed limit and the regular normals, respectively. -/
theorem mem_limitingNormalConeAt_socComplementarityPairs_left {x : V}
    (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst) (a b : V) :
    pair (a, b) ∈ limitingNormalConeAt Ω₂ (pair (x, 0)) ↔
      a = 0 ∨ (⟪b, socReflect x⟫ = 0 ∧ ∃ τ : ℝ, a = τ • socReflect x) ∨
        ((∃ τ : ℝ, 0 ≤ τ ∧ a = -τ • socReflect x) ∧ ⟪b, socReflect x⟫ ≤ 0) := by
  have h := complementary_zero hx.ge
  rw [mem_limitingNormalConeAt_socComplementarityPairs_iff_coderivative h,
    ← mem_regularNormalConeAt_socComplementarityPairs_left hx hp,
    mem_regularNormalConeAt_socComplementarityPairs_iff_coderivative h, sub_zero,
    mem_socProjectionLimitingCoderivative_boundary hx hp, mixed_one_reflect_iff hx hp,
    eq_comm (a := -b) (b := -b - a), sub_eq_self]

theorem mem_limitingNormalConeAt_socComplementarityPairs_right {y : V}
    (hy : y.fst = ‖y.snd‖) (hp : 0 < y.fst) (a b : V) :
    pair (a, b) ∈ limitingNormalConeAt Ω₂ (pair (0, y)) ↔
      b = 0 ∨ (⟪a, socReflect y⟫ = 0 ∧ ∃ τ : ℝ, b = τ • socReflect y) ∨
        ((∃ τ : ℝ, 0 ≤ τ ∧ b = -τ • socReflect y) ∧ ⟪a, socReflect y⟫ ≤ 0) := by
  rw [mem_limitingNormalConeAt_socComplementarityPairs_swap (complementary_zero hy.ge),
    mem_limitingNormalConeAt_socComplementarityPairs_left hy hp]

/-- At the vertex the projection input and output give the exact union, not its hull. -/
theorem mem_limitingNormalConeAt_socComplementarityPairs_zero (a b : V) :
    pair (a, b) ∈ limitingNormalConeAt Ω₂ (pair (0, 0)) ↔ socComplementarityVertexNormal a b := by
  rw [mem_limitingNormalConeAt_socComplementarityPairs_iff_coderivative
    (complementary_zero (by simp)), sub_zero, mem_socProjectionLimitingCoderivative_zero,
    eq_comm (a := -b) (b := -b - a), sub_eq_self, neg_eq_zero, sub_sub_cancel_left,
    and_comm (a := -b ∈ secondOrderCone E)]
  simp only [socComplementarityVertexNormal, inner_neg_left, neg_nonneg]

end Optimlib
