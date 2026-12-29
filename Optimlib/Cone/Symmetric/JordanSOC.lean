/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.Trace
public import Optimlib.Cone.SecondOrder.FischerBurmeister
public import Optimlib.Cone.SecondOrder.JordanStructure
public import Optimlib.Cone.Symmetric.Projection
import Mathlib.Tactic.Module

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open NormedSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => WithLp 2 (ℝ × E)
local notation "J" => socJordanProduct_isJordanProduct E

theorem socFrameMax_primitive {w : E} (hw : ‖w‖ = 1) :
    (J).Primitive (socFrameMax w) := by
  refine (J).primitive_of_peirce_one_le ?_ (socSquare_socFrameMax hw) ?_
  · norm_num [socFrameMax, WithLp.ext_iff, Prod.ext_iff]
  intro x hx
  have he := congrArg (fun z : V => z.snd) ((J).mem_peirce_one.mp hx)
  change ((1 / 2 : ℝ) * 1) • x.snd + x.fst • ((1 / 2 : ℝ) • w) = x.snd at he
  refine Submodule.mem_span_singleton.mpr ⟨2 * x.fst, ?_⟩
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change 2 * x.fst * (1 / 2 * 1) = x.fst
    ring
  · change (2 * x.fst) • ((1 / 2 : ℝ) • w) = x.snd
    linear_combination (norm := module) (2 : ℝ) • he

theorem socFrameMin_primitive {w : E} (hw : ‖w‖ = 1) :
    (J).Primitive (socFrameMin w) :=
  socFrameMax_primitive ((norm_neg w).trans hw)

theorem soc_jordanFrame {w : E} (hw : ‖w‖ = 1) :
    (J).JordanFrame (fun i : Bool => if i then socFrameMin w else socFrameMax w) := by
  have hp (i : Bool) : (J).Primitive (if i then socFrameMin w else socFrameMax w) := by
    cases i
    · exact socFrameMax_primitive hw
    · exact socFrameMin_primitive hw
  refine ⟨⟨fun i => (hp i).ne_zero, fun i => (hp i).idem, ?_, ?_⟩, hp⟩
  · rintro (_ | _) (_ | _) hij
    · exact (hij rfl).elim
    · rw [socJordanProduct_comm]
      exact socJordanProduct_socFrameMin_socFrameMax hw
    · exact socJordanProduct_socFrameMin_socFrameMax hw
    · exact (hij rfl).elim
  · rw [Fintype.sum_bool]
    exact socFrameMin_add_socFrameMax w

section Scalar

variable [Subsingleton E]

theorem socUnit_primitive : (J).Primitive (socUnit E) := by
  refine (J).primitive_of_peirce_one_le ?_ (socJordanProduct_socUnit_left _) ?_
  · simp [socUnit, WithLp.ext_iff, Prod.ext_iff]
  intro x _
  refine Submodule.mem_span_singleton.mpr ⟨x.fst, ?_⟩
  apply WithLp.ofLp_injective 2
  exact Prod.ext (by simp [socUnit]) (Subsingleton.elim _ _)

theorem soc_primitive_iff_eq_socUnit (x : V) : (J).Primitive x ↔ x = socUnit E := by
  refine ⟨fun hx => socUnit_primitive.eq_of_peirce_one hx.idem hx.ne_zero ?_, ?_⟩
  · exact (J).mem_peirce_one.mpr (socJordanProduct_socUnit_left x)
  · rintro rfl
    exact socUnit_primitive

theorem soc_jordanFrame_scalar : (J).JordanFrame (fun _ : Unit => socUnit E) := by
  have hp := socUnit_primitive (E := E)
  exact ⟨⟨fun _ => hp.ne_zero, fun _ => hp.idem,
    fun hij => (hij (Subsingleton.elim _ _)).elim, Fintype.sum_unique _⟩, fun _ => hp⟩

private theorem soc_scalar_decomposition (x : V) :
    x = ∑ _ : Unit, x.fst • socUnit E := by
  rw [Fintype.sum_unique]
  apply WithLp.ofLp_injective 2
  exact Prod.ext (by simp [socUnit]) (Subsingleton.elim _ _)

variable [FiniteDimensional ℝ E]

theorem soc_jordanRank_scalar : (J).jordanRank = 1 := by
  rw [(soc_jordanFrame_scalar (E := E)).jordanRank_eq, Fintype.card_unit]

theorem soc_jordanTrace_scalar (x : V) : (J).jordanTrace x = x.fst := by
  rw [soc_jordanFrame_scalar.jordanTrace_eq_sum (soc_scalar_decomposition x), Fintype.sum_unique]

theorem soc_jordanTrace_prod_scalar (x y : V) :
    (J).jordanTrace (socJordanProduct x y) = ⟪x, y⟫ := by
  rw [soc_jordanTrace_scalar, socJordanProduct_fst]

theorem soc_jordanDet_scalar (x : V) : (J).jordanDet x = x.fst := by
  rw [soc_jordanFrame_scalar.jordanDet_eq_prod (soc_scalar_decomposition x), Fintype.prod_unique]

end Scalar

section Nontrivial

variable [Nontrivial E]

private theorem soc_unit_frame_decomposition (x : V) :
    ∃ w : E, ‖w‖ = 1 ∧ x = ∑ i : Bool,
      (if i then socLambdaMin x else socLambdaMax x) •
        (if i then socFrameMin w else socFrameMax w) := by
  by_cases hx : x.snd = 0
  · obtain ⟨w, hw⟩ := exists_norm_eq E zero_le_one
    refine ⟨w, hw, ?_⟩
    simp [socLambdaMin, socLambdaMax, hx, socFrame_eq_weights, WithLp.ext_iff, Prod.ext_iff]
  · refine ⟨normalize x.snd, norm_normalize hx, ?_⟩
    rw [Fintype.sum_bool]
    exact soc_spectral_decomposition x

variable [FiniteDimensional ℝ E]

theorem soc_jordanRank : (J).jordanRank = 2 := by
  obtain ⟨w, hw⟩ := exists_norm_eq E zero_le_one
  exact (soc_jordanFrame hw).jordanRank_eq.trans Fintype.card_bool

theorem soc_jordanTrace (x : V) : (J).jordanTrace x = 2 * x.fst := by
  obtain ⟨w, hw, hx⟩ := soc_unit_frame_decomposition x
  rw [(soc_jordanFrame hw).jordanTrace_eq_sum hx, Fintype.sum_bool]
  change x.fst - ‖x.snd‖ + (x.fst + ‖x.snd‖) = _
  ring

theorem soc_jordanTrace_prod (x y : V) :
    (J).jordanTrace (socJordanProduct x y) = 2 * ⟪x, y⟫ := by
  rw [soc_jordanTrace, socJordanProduct_fst]

theorem soc_jordanDet (x : V) : (J).jordanDet x = socLambdaMin x * socLambdaMax x := by
  obtain ⟨w, hw, hx⟩ := soc_unit_frame_decomposition x
  rw [(soc_jordanFrame hw).jordanDet_eq_prod hx, Fintype.prod_bool]
  rfl

end Nontrivial

variable [FiniteDimensional ℝ E]

theorem soc_spectralMap_eq (f : ℝ → ℝ) (x : V) :
    (J).spectralMap f x = socSpectralMap f x := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [(J).spectralMap_eq_sum f soc_jordanFrame_scalar.toSpectralIdempotents
      (soc_scalar_decomposition x), Fintype.sum_unique,
      socSpectralMap_of_snd_eq_zero f x (Subsingleton.elim _ _)]
    simp [socUnit, WithLp.ext_iff]
  · obtain ⟨w, hw, hx⟩ := soc_unit_frame_decomposition x
    rw [(J).spectralMap_eq_sum f (soc_jordanFrame hw).toSpectralIdempotents hx, Fintype.sum_bool]
    rw [Fintype.sum_bool] at hx
    exact ((congrArg (socSpectralMap f) hx).trans (socSpectralMap_frame f hw _ _)).symm

theorem soc_squareCone : (J).squareCone = secondOrderCone E := by
  apply ProperCone.ext
  intro x
  rw [(J).mem_squareCone]
  constructor
  · rintro ⟨u, rfl⟩
    exact socSquare_mem u
  · exact fun hx => ⟨socJordanSqrt x, socSquare_socJordanSqrt hx⟩

theorem soc_coneProjection_squareCone (x : V) :
    coneProjection (J).squareCone x = socPosPart x := by
  rw [(J).coneProjection_squareCone, soc_spectralMap_eq, socPosPart]

theorem soc_mem_complementarity_iff (x y : V) :
    (x, y) ∈ socComplementaritySet E ↔
      x ∈ (J).squareCone ∧ y ∈ (J).squareCone ∧ socJordanProduct x y = 0 := by
  rw [← (J).coneProjection_squareCone_sub_eq_iff, soc_squareCone, mem_socComplementaritySet_iff]

theorem socJordanProduct_eq_zero_iff_mem_socComplementaritySet {x y : V}
    (hx : x ∈ secondOrderCone E) (hy : y ∈ secondOrderCone E) :
    socJordanProduct x y = 0 ↔ (x, y) ∈ socComplementaritySet E := by
  rw [soc_mem_complementarity_iff, soc_squareCone, and_iff_right hx, and_iff_right hy]

end Optimlib
