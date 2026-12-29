/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.Quadratic
public import Optimlib.Analysis.Jordan.JointPeirce
import Mathlib.Tactic.Module

/-!
# The fundamental formula for a Euclidean Jordan algebra

A Peirce component has two indices counted with multiplicity. In a nonzero
matrix coefficient of the polarized representation, the two input index
pairs and the two output pairs have the same multiplicities. Consequently
the products agree even if some spectral values vanish or are negative.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.IsJordanProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {prod : E → E → E} {e : E} (h : IsJordanProduct prod e)

  {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ι → E}

theorem polarQuadratic_add_right (u v w : E) :
    h.polarQuadratic u (v + w) = h.polarQuadratic u v + h.polarQuadratic u w := by
  rw [h.polarQuadratic_comm, h.polarQuadratic_add, h.polarQuadratic_comm v, h.polarQuadratic_comm w]

theorem polarQuadratic_zero (u : E) : h.polarQuadratic 0 u = 0 := by
  simp [polarQuadratic, h.zero_left]

theorem polarQuadratic_zero_right (u : E) : h.polarQuadratic u 0 = 0 := by
  rw [h.polarQuadratic_comm, h.polarQuadratic_zero]

variable {h}

theorem SpectralIdempotents.quadraticRepresentation_jointPeirce (hc : h.SpectralIdempotents c)
    {i j : ι} {u : E} (a : ι → ℝ) (hu : u ∈ h.jointPeirce c i j) :
    h.quadraticRepresentation (∑ k, a k • c k) u = (a i * a j) • u := by
  simp only [h.quadraticRepresentation_eq, LinearMap.smul_apply, LinearMap.sub_apply,
    mul_apply_eq_comp, leftMul_apply, hc.prod_sum_sum, h.prod_sum_jointPeirce _ hu,
    h.smul_right]
  module

/-- The inverse relation on a complete system only needs nonzero spectral values. -/
theorem SpectralIdempotents.quadraticRepresentation_mul (hc : h.SpectralIdempotents c)
    {a b : ι → ℝ} (hab : ∀ i, a i * b i = 1) :
    h.quadraticRepresentation (∑ i, a i • c i) *
      h.quadraticRepresentation (∑ i, b i • c i) = 1 := by
  ext u
  induction u using hc.jointPeirce_induction with
  | hz => simp
  | ha x y hx hy => rw [map_add, hx, hy, map_add]
  | hj i j x hx =>
    rw [mul_apply_eq_comp, hc.quadraticRepresentation_jointPeirce b hx,
      map_smul, hc.quadraticRepresentation_jointPeirce a hx, smul_smul,
      show b i * b j * (a i * a j) = a i * b i * (a j * b j) by ring, hab, hab]
    simp

/-- The spectral reciprocal gives a two-sided inverse. -/
theorem quadraticRepresentation_inverse [FiniteDimensional ℝ E]
    (hc : h.SpectralIdempotents c) {a : ι → ℝ} {x : E}
    (hx : x = ∑ i, a i • c i) (ha : ∀ i, a i ≠ 0) :
    h.quadraticRepresentation (h.spectralMap (·⁻¹) x) * h.quadraticRepresentation x = 1 ∧
      h.quadraticRepresentation x * h.quadraticRepresentation (h.spectralMap (·⁻¹) x) = 1 := by
  rw [h.spectralMap_eq_sum _ hc hx, hx]
  exact ⟨hc.quadraticRepresentation_mul (fun i => inv_mul_cancel₀ (ha i)),
    hc.quadraticRepresentation_mul (fun i => mul_inv_cancel₀ (ha i))⟩

private def multiplicity (i j k : ι) : ℕ :=
  (if k = i then 1 else 0) + (if k = j then 1 else 0)

private theorem prod_pow_weight (a : ι → ℝ) (i j : ι) :
    ∏ k, a k ^ multiplicity i j k = a i * a j := by
  simp only [multiplicity, pow_add, Finset.prod_mul_distrib]
  simp

omit [Fintype ι] in
private theorem weight_eq (i j k : ι) :
    peirceWeight i j k = (multiplicity i j k : ℝ) / 2 := by
  simp [peirceWeight, multiplicity, add_div, apply_ite Nat.cast]

private theorem coeff_eq {i j p q r s l m : ι} {u v w z : E} (a : ι → ℝ)
    (hu : u ∈ h.jointPeirce c i j) (hv : v ∈ h.jointPeirce c p q)
    (hw : w ∈ h.jointPeirce c r s) (hz : z ∈ h.jointPeirce c l m)
    (hne : ⟪h.polarQuadratic u v w, z⟫ ≠ 0) :
    a i * a j * (a p * a q) = a r * a s * (a l * a m) := by
  rw [← prod_pow_weight a i j, ← prod_pow_weight a p q,
    ← prod_pow_weight a r s, ← prod_pow_weight a l m]
  simp only [← Finset.prod_mul_distrib, ← pow_add]
  refine Finset.prod_congr rfl fun k _ => ?_
  have he : peirceWeight i j k + peirceWeight p q k - peirceWeight r s k =
      peirceWeight l m k := by
    by_contra hn
    exact hne (h.peirce_orthogonal hn
      (h.polarQuadratic_weight (h.mem_peirce.mpr (h.mem_jointPeirce.mp hu k))
        (h.mem_peirce.mpr (h.mem_jointPeirce.mp hv k))
        (h.mem_peirce.mpr (h.mem_jointPeirce.mp hw k)))
      (h.mem_peirce.mpr (h.mem_jointPeirce.mp hz k)))
  simp only [weight_eq] at he
  have hm : (multiplicity i j k : ℝ) + multiplicity p q k =
      multiplicity r s k + multiplicity l m k := by linarith
  congr 1
  exact_mod_cast hm

private theorem polar_transport (hc : h.SpectralIdempotents c) (a : ι → ℝ)
    (u v w z : E) :
    let A := h.quadraticRepresentation (∑ i, a i • c i)
    ⟪h.polarQuadratic (A u) (A v) w, z⟫ = ⟪h.polarQuadratic u v (A w), A z⟫ := by
  let A := h.quadraticRepresentation (∑ i, a i • c i)
  change ⟪h.polarQuadratic (A u) (A v) w, z⟫ = ⟪h.polarQuadratic u v (A w), A z⟫
  induction u using hc.jointPeirce_induction with
  | hz => simp [h.polarQuadratic_zero]
  | ha u u' hu hu' => simp only [map_add, h.polarQuadratic_add, LinearMap.add_apply,
      inner_add_left, hu, hu']
  | hj i j u hu =>
    induction v using hc.jointPeirce_induction with
    | hz => simp [h.polarQuadratic_zero_right]
    | ha v v' hv hv' => simp only [map_add, h.polarQuadratic_add_right, LinearMap.add_apply,
        inner_add_left, hv, hv']
    | hj p q v hv =>
      induction w using hc.jointPeirce_induction with
      | hz => simp
      | ha w w' hw hw' => simp only [map_add, inner_add_left, hw, hw']
      | hj r s w hw =>
        induction z using hc.jointPeirce_induction with
        | hz => simp
        | ha z z' hz hz' => simp only [map_add, inner_add_right, hz, hz']
        | hj l m z hz =>
          dsimp only [A]
          rw [hc.quadraticRepresentation_jointPeirce _ hu,
            hc.quadraticRepresentation_jointPeirce _ hv,
            hc.quadraticRepresentation_jointPeirce _ hw,
            hc.quadraticRepresentation_jointPeirce _ hz,
            h.polarQuadratic_smul, h.polarQuadratic_comm u, h.polarQuadratic_smul,
            h.polarQuadratic_comm v u, LinearMap.smul_apply, LinearMap.smul_apply,
            map_smul, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_smul_right, ← mul_assoc (a i * a j), ← mul_assoc (a r * a s)]
          by_cases hn : ⟪h.polarQuadratic u v w, z⟫ = 0
          · simp [hn]
          rw [coeff_eq a hu hv hw hz hn]

/-- Fundamental formula, including singular and indefinite arguments. -/
theorem fundamental_formula [FiniteDimensional ℝ E] (h : IsJordanProduct prod e) (x y : E) :
    h.quadraticRepresentation (h.quadraticRepresentation x y) =
      h.quadraticRepresentation x * h.quadraticRepresentation y * h.quadraticRepresentation x := by
  obtain ⟨n, c, a, hc, rfl⟩ := h.exists_spectralIdempotents x
  ext w
  apply ext_inner_right ℝ
  intro z
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h.quadraticRepresentation_isSymmetric (∑ i, a i • c i)]
  exact polar_transport hc a y y w z

end Optimlib.IsJordanProduct
