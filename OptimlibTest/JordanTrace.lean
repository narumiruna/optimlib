/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Empty frames, scaled rays and spectral multiplicity
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.JordanTrace

section Empty

local notation "Z" => EuclideanSpace ℝ (Fin 0)

theorem zero_product : IsJordanProduct (fun _ _ : Z => (0 : Z)) 0 := by
  constructor <;> intros <;> first | exact Subsingleton.elim _ _ | simp

/-- In dimension zero the empty product is one, not zero. -/
theorem empty_frame :
    zero_product.jordanRank = 0 ∧ zero_product.jordanSpectrum 0 = 0 ∧
    zero_product.jordanTrace 0 = 0 ∧ zero_product.jordanDet 0 = 1 := by
  have hc : zero_product.JordanFrame (fun _ : Fin 0 => (0 : Z)) :=
    ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun {i} => Fin.elim0 i, by simp⟩,
      fun i => Fin.elim0 i⟩
  have hx : (0 : Z) = ∑ _ : Fin 0, (0 : ℝ) • (0 : Z) := by simp
  rw [hc.jordanRank_eq, hc.jordanSpectrum_eq hx, hc.jordanTrace_eq_sum hx, hc.jordanDet_eq_prod hx]
  simp

end Empty

section Ray

/-- A ray whose multiplicative unit has ambient norm `r` for `r > 0`. -/
theorem ray {r : ℝ} (hr : r ≠ 0) : IsJordanProduct (fun x y : ℝ => x * y / r) r where
  add_left _ _ _ := by ring
  smul_left _ _ _ := by simp only [smul_eq_mul]; ring
  comm _ _ := by ring
  unit_right _ := mul_div_cancel_right₀ _ hr
  jordan_identity _ _ := by ring
  inner _ _ _ := by simp only [Real.inner_apply]; ring

theorem ray_frame {r : ℝ} (hr : r ≠ 0) : (ray hr).JordanFrame (fun _ : Unit => r) := by
  refine ⟨⟨fun _ => hr, fun _ => (ray hr).unit_right r,
    fun hij => (hij (Subsingleton.elim _ _)).elim, by simp⟩, fun _ => ?_⟩
  refine ⟨hr, (ray hr).unit_right r, fun u v _ _ huv _ => ?_⟩
  exact mul_eq_zero.mp ((div_eq_zero_iff.mp huv).resolve_right hr)

/-- On a ray the determinant and trace are both the single coefficient. -/
theorem ray_values {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    (ray hr).jordanRank = 1 ∧ (ray hr).jordanTrace s = s / r ∧ (ray hr).jordanDet s = s / r := by
  have hs : s = ∑ _ : Unit, (s / r) • r := by simp [smul_eq_mul, div_mul_cancel₀ _ hr]
  rw [(ray_frame hr).jordanRank_eq, (ray_frame hr).jordanTrace_eq_sum hs,
    (ray_frame hr).jordanDet_eq_prod hs]
  simp

/-- Pairing with the unit without dividing by its squared norm gives the wrong trace. -/
theorem trace_ne_pairing :
    (ray (by norm_num : (2 : ℝ) ≠ 0)).jordanTrace 2 ≠ ⟪(2 : ℝ), 2⟫ := by
  rw [(ray_values (by norm_num : (2 : ℝ) ≠ 0) 2).2.1]
  norm_num [Real.inner_apply]

end Ray

section Plane

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "e" => (WithLp.toLp 2 ((1 : ℝ), (2 : ℝ)))

/-- Two rays with different scales in the same algebra. -/
theorem plane : IsJordanProduct
    (fun x y : V => WithLp.toLp 2 (x.fst * y.fst, x.snd * y.snd / 2)) e := by
  constructor
  all_goals intros
  · apply WithLp.ofLp_injective 2
    ext <;> simp <;> ring
  · apply WithLp.ofLp_injective 2
    ext <;> simp [smul_eq_mul] <;> ring
  · apply WithLp.ofLp_injective 2
    ext <;> simp [mul_comm]
  · apply WithLp.ofLp_injective 2
    ext <;> simp
  · apply WithLp.ofLp_injective 2
    ext <;> simp <;> ring
  · simp [WithLp.prod_inner_apply]
    ring

noncomputable def axis (i : Bool) : V :=
  if i then WithLp.toLp 2 (1, 0) else WithLp.toLp 2 (0, 2)

theorem axis_primitive (i : Bool) : plane.Primitive (axis i) := by
  refine plane.primitive_of_peirce_one_le ?_ ?_ ?_
  · intro h
    have he := congrArg WithLp.ofLp h
    cases i <;> norm_num [axis] at he
  · apply WithLp.ofLp_injective 2
    cases i <;> norm_num [axis]
  · intro x hx
    refine Submodule.mem_span_singleton.mpr
      ⟨if i then x.fst else x.snd / 2, Eq.trans ?_ (plane.mem_peirce_one.mp hx)⟩
    apply WithLp.ofLp_injective 2
    cases i <;> ext <;> simp [axis, smul_eq_mul]

theorem axis_frame : plane.JordanFrame axis := by
  refine ⟨⟨fun i => (axis_primitive i).ne_zero, fun i => (axis_primitive i).idem, ?_, ?_⟩,
    axis_primitive⟩
  · intro i j hij
    apply WithLp.ofLp_injective 2
    cases i <;> cases j <;> first | exact (hij rfl).elim | norm_num [axis]
  · apply WithLp.ofLp_injective 2
    norm_num [Fintype.sum_bool, axis]

/-- Nonzero overlap is essential in the primitive norm comparison. -/
theorem orthogonal_unequal_norm :
    ⟪axis true, axis false⟫ = 0 ∧ ‖axis true‖ ≠ ‖axis false‖ := by
  refine ⟨by norm_num [axis, WithLp.prod_inner_apply, Real.inner_apply], fun h => ?_⟩
  have he := congrArg (fun r : ℝ => r ^ 2) h
  norm_num [axis, WithLp.prod_norm_sq_eq_of_L2] at he

/-- The normalized trace reads the two coordinates in their respective scales. -/
theorem plane_values (x y : ℝ) :
    plane.jordanTrace (WithLp.toLp 2 (x, y)) = x + y / 2 ∧
    plane.jordanDet (WithLp.toLp 2 (x, y)) = x * (y / 2) := by
  have hx : WithLp.toLp 2 (x, y) = ∑ i, (if i then x else y / 2) • axis i := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [axis, smul_eq_mul]
  rw [axis_frame.jordanTrace_eq_sum_inner, axis_frame.jordanDet_eq_prod hx]
  norm_num [Fintype.sum_bool, Fintype.prod_bool, axis, WithLp.prod_inner_apply, Real.inner_apply,
    WithLp.prod_norm_sq_eq_of_L2]
  ring

/-- Even the zero eigenvalue occurs twice when the coefficient is zero. -/
theorem repeated_spectrum (t : ℝ) : plane.jordanSpectrum (t • e) = Multiset.replicate 2 t := by
  have ht : t • e = ∑ i, t • axis i := by rw [← Finset.smul_sum, axis_frame.sum_eq]
  rw [axis_frame.jordanSpectrum_eq (a := Function.const Bool t) ht, Multiset.map_const]
  simp

/-- A one-member complete system loses multiplicity if primitivity is omitted. -/
theorem coarse_system : plane.SpectralIdempotents (fun _ : Unit => e) ∧
    ¬ plane.JordanFrame (fun _ : Unit => e) ∧ plane.jordanTrace e ≠ ∑ _ : Unit, (1 : ℝ) := by
  refine ⟨⟨fun _ => ?_, fun _ => plane.unit_right _, fun hij => (hij (Subsingleton.elim _ _)).elim,
    by simp⟩, fun hf => ?_, ?_⟩
  · intro h
    have he := congrArg WithLp.ofLp h
    norm_num at he
  · have := plane.frame_card_eq hf axis_frame
    norm_num at this
  · rw [(plane_values 1 2).1]
    norm_num

end Plane

end Optimlib.Examples.JordanTrace

#print axioms Optimlib.IsJordanProduct.inner_quadraticRepresentation_comm
#print axioms Optimlib.IsJordanProduct.Primitive.norm_eq_of_inner_ne_zero
#print axioms Optimlib.IsJordanProduct.JordanFrame.sum_inner_div_norm_sq
#print axioms Optimlib.IsJordanProduct.JordanFrame.spectrum_eq
#print axioms Optimlib.IsJordanProduct.jordanSpectrum
#print axioms Optimlib.IsJordanProduct.jordanRank
#print axioms Optimlib.IsJordanProduct.jordanTrace
#print axioms Optimlib.IsJordanProduct.jordanDet
#print axioms Optimlib.IsJordanProduct.JordanFrame.jordanSpectrum_eq
#print axioms Optimlib.IsJordanProduct.JordanFrame.jordanRank_eq
#print axioms Optimlib.IsJordanProduct.frame_card_eq
#print axioms Optimlib.IsJordanProduct.JordanFrame.jordanTrace_eq_sum
#print axioms Optimlib.IsJordanProduct.JordanFrame.jordanDet_eq_prod
#print axioms Optimlib.IsJordanProduct.JordanFrame.jordanTrace_eq_sum_inner
#print axioms Optimlib.Examples.JordanTrace.zero_product
#print axioms Optimlib.Examples.JordanTrace.empty_frame
#print axioms Optimlib.Examples.JordanTrace.ray
#print axioms Optimlib.Examples.JordanTrace.ray_frame
#print axioms Optimlib.Examples.JordanTrace.ray_values
#print axioms Optimlib.Examples.JordanTrace.trace_ne_pairing
#print axioms Optimlib.Examples.JordanTrace.plane
#print axioms Optimlib.Examples.JordanTrace.axis
#print axioms Optimlib.Examples.JordanTrace.axis_primitive
#print axioms Optimlib.Examples.JordanTrace.axis_frame
#print axioms Optimlib.Examples.JordanTrace.orthogonal_unequal_norm
#print axioms Optimlib.Examples.JordanTrace.plane_values
#print axioms Optimlib.Examples.JordanTrace.repeated_spectrum
#print axioms Optimlib.Examples.JordanTrace.coarse_system
