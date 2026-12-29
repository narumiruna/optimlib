/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.Frame
import Mathlib.Tactic.Module

/-!
# Jordan quadratic representation and its polarization
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.IsJordanProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {prod : E → E → E} {e : E} (h : IsJordanProduct prod e)

/-- Symmetric polarization of the quadratic representation. -/
noncomputable def polarQuadratic (x y : E) : Module.End ℝ E :=
  h.leftMul x * h.leftMul y + h.leftMul y * h.leftMul x - h.leftMul (prod x y)

/-- The quadratic representation `P(x) = 2 L(x)² - L(x²)`. -/
noncomputable def quadraticRepresentation (x : E) : Module.End ℝ E := h.polarQuadratic x x

theorem quadraticRepresentation_eq (x : E) :
    h.quadraticRepresentation x =
      (2 : ℝ) • (h.leftMul x * h.leftMul x) - h.leftMul (prod x x) := by
  rw [two_smul]
  rfl

theorem quadraticRepresentation_unit :
    h.quadraticRepresentation e = 1 := by
  simp [h.quadraticRepresentation_eq, h.unit_left, h.leftMul_unit, two_smul]

theorem quadraticRepresentation_apply_unit (x : E) :
    h.quadraticRepresentation x e = prod x x := by
  simp [h.quadraticRepresentation_eq, mul_apply_eq_comp, h.unit_right, two_smul]

theorem quadraticRepresentation_smul (a : ℝ) (x : E) :
    h.quadraticRepresentation (a • x) = a ^ 2 • h.quadraticRepresentation x := by
  simp only [quadraticRepresentation_eq, h.smul_left, h.smul_right, map_smul,
    smul_mul_assoc, mul_smul_comm]
  module

theorem quadraticRepresentation_isSymmetric (x : E) :
    (h.quadraticRepresentation x).IsSymmetric := by
  intro u v
  simp only [quadraticRepresentation_eq, LinearMap.sub_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [h.leftMul_isSymmetric x, h.leftMul_isSymmetric x, h.leftMul_isSymmetric]

theorem quadraticRepresentation_idempotent {c : E} (hi : prod c c = c) :
    h.quadraticRepresentation c = h.peirceOne c := by
  rw [quadraticRepresentation_eq, hi, peirceOne]

theorem polarQuadratic_comm (u v : E) : h.polarQuadratic u v = h.polarQuadratic v u := by
  rw [polarQuadratic, polarQuadratic, add_comm, h.comm u v]

theorem polarQuadratic_add (u v w : E) :
    h.polarQuadratic (u + v) w = h.polarQuadratic u w + h.polarQuadratic v w := by
  simp only [polarQuadratic, map_add, h.add_left, add_mul, mul_add]
  abel

theorem polarQuadratic_smul (a : ℝ) (u v : E) :
    h.polarQuadratic (a • u) v = a • h.polarQuadratic u v := by
  simp only [polarQuadratic, map_smul, h.smul_left, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]

include h in
private theorem cyclic_apply (b u v w : E) :
    prod b (prod (prod u v) w) - prod (prod u v) (prod b w) +
    (prod u (prod (prod v b) w) - prod (prod v b) (prod u w)) +
    (prod v (prod (prod b u) w) - prod (prod b u) (prod v w)) = 0 := by
  have he := LinearMap.congr_fun (h.cyclic_commutator b u v) w
  simpa only [Ring.lie_def, LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    leftMul_apply, LinearMap.zero_apply] using he

/-- The linearized quadratic identity, polarized in both arguments. -/
theorem polarQuadratic_identity (b u v w : E) :
    prod b (h.polarQuadratic u v w) + h.polarQuadratic u v (prod b w) =
      h.polarQuadratic (prod b u) v w + h.polarQuadratic u (prod b v) w := by
  have h₁ := h.cyclic_apply b u w v
  have h₂ := h.cyclic_apply b v w u
  have h₃ := h.cyclic_apply b u v w
  have hs (a b c : E) : prod a (b - c) = prod a b - prod a c := map_sub (h.leftMul a) b c
  simp only [polarQuadratic, LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    leftMul_apply, hs, h.add_right]
  simp only [h.comm] at h₁ h₂ h₃ ⊢
  linear_combination (norm := module) h₁ + h₂ - h₃

theorem quadraticRepresentation_identity (b x : E) :
    (2 : ℝ) • h.polarQuadratic x (prod b x) =
      h.leftMul b * h.quadraticRepresentation x + h.quadraticRepresentation x * h.leftMul b := by
  rw [two_smul]
  ext w
  have he := h.polarQuadratic_identity b x x w
  rw [h.polarQuadratic_comm (prod b x) x] at he
  exact he.symm

theorem polarQuadratic_weight {u v w c : E} {a b d : ℝ} (hu : u ∈ h.peirce c a)
    (hv : v ∈ h.peirce c b) (hw : w ∈ h.peirce c d) :
    h.polarQuadratic u v w ∈ h.peirce c (a + b - d) := by
  have he := h.polarQuadratic_identity c u v w
  rw [h.mem_peirce.mp hu, h.mem_peirce.mp hv, h.mem_peirce.mp hw, map_smul,
    h.polarQuadratic_smul, h.polarQuadratic_comm u (b • v), h.polarQuadratic_smul,
    h.polarQuadratic_comm v u, LinearMap.smul_apply, LinearMap.smul_apply] at he
  rw [mem_peirce, sub_smul, add_smul, eq_sub_iff_add_eq]
  exact he

/-- On a primitive support the quadratic representation is a rank-one projection.
No normalization of the primitive idempotent is assumed. -/
theorem Primitive.quadraticRepresentation_apply [FiniteDimensional ℝ E]
    {h : IsJordanProduct prod e} {c : E} (hc : h.Primitive c) (x : E) :
    h.quadraticRepresentation c x = (⟪x, c⟫ / ‖c‖ ^ 2) • c := by
  have hm : h.quadraticRepresentation c x ∈ Submodule.span ℝ {c} := by
    rw [← hc.peirce_one_eq, h.quadraticRepresentation_idempotent hc.idem]
    exact h.peirceOne_mem hc.idem x
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  have hi : h.quadraticRepresentation c c = c := by
    simp only [h.quadraticRepresentation_idempotent hc.idem, peirceOne, LinearMap.sub_apply,
      LinearMap.add_apply, mul_apply_eq_comp, leftMul_apply, hc.idem, two_smul, add_sub_cancel_right]
  have he := h.quadraticRepresentation_isSymmetric c x c
  rw [hi, ← ha, real_inner_smul_left, real_inner_self_eq_norm_sq] at he
  exact (ha.symm.trans (congrArg (fun a : ℝ => a • c)
    ((eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc.ne_zero))).mpr he)))

theorem SpectralIdempotents.quadraticRepresentation_sum {h : IsJordanProduct prod e}
    {ι : Type*} [Fintype ι] {u : ι → E} (hu : h.SpectralIdempotents u) (a b : ι → ℝ) :
    h.quadraticRepresentation (∑ i, a i • u i) (∑ i, b i • u i) =
      ∑ i, (a i ^ 2 * b i) • u i := by
  simp only [quadraticRepresentation_eq, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    leftMul_apply, hu.prod_sum_sum, Finset.smul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  module

end Optimlib.IsJordanProduct
