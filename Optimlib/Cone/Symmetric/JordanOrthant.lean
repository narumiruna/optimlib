/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.Trace
public import Optimlib.Cone.Symmetric.Projection

/-!
# The nonnegative orthant as a Euclidean Jordan algebra

Coordinate multiplication makes the standard basis a Jordan frame, including
the empty basis in dimension zero. The spectral coefficients are the coordinates.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*}
local notation "V" => EuclideanSpace ℝ ι

/-- The Jordan product for the orthant multiplies corresponding coordinates. -/
noncomputable def orthantJordanProduct (x y : V) : V :=
  WithLp.toLp 2 fun i => x i * y i

/-- The all-ones vector is the unit for coordinate multiplication. -/
noncomputable def orthantUnit (ι : Type*) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun _ => 1

@[simp] theorem orthantJordanProduct_apply (x y : V) (i : ι) :
    orthantJordanProduct x y i = x i * y i := rfl

@[simp] theorem orthantUnit_apply (i : ι) : orthantUnit ι i = 1 := rfl

/-- Vanishing of the Jordan product tests every coordinate, without cancellation. -/
theorem orthantJordanProduct_eq_zero_iff (x y : V) :
    orthantJordanProduct x y = 0 ↔ ∀ i, x i * y i = 0 := PiLp.ext_iff

variable [Fintype ι]

variable (ι) in
/-- Coordinate multiplication is a unital Jordan product for the Euclidean pairing. -/
theorem orthantJordanProduct_isJordanProduct :
    IsJordanProduct orthantJordanProduct (orthantUnit ι) where
  add_left x y z := PiLp.ext fun i => add_mul (x i) (y i) (z i)
  smul_left a x y := PiLp.ext fun i => mul_assoc a (x i) (y i)
  comm x y := PiLp.ext fun i => mul_comm (x i) (y i)
  unit_right x := PiLp.ext fun i => mul_one (x i)
  jordan_identity x y := PiLp.ext fun i => mul_assoc (x i) (y i) (x i * x i)
  inner x y z := by
    simp only [PiLp.inner_apply, Real.inner_apply, orthantJordanProduct_apply, mul_assoc]

local notation "J" => orthantJordanProduct_isJordanProduct ι
local notation "b" => EuclideanSpace.basisFun ι ℝ

private theorem basisFun_mul (i : ι) (x : V) :
    orthantJordanProduct (b i) x = x i • b i := by
  classical
  refine PiLp.ext fun j => ?_
  by_cases h : j = i <;>
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, h]

/-- The Peirce one-space at each coordinate vector lies on that coordinate line. -/
theorem orthant_basisFun_primitive (i : ι) : (J).Primitive (b i) := by
  classical
  refine (J).primitive_of_peirce_one_le ((b).orthonormal.ne_zero i) ?_ ?_
  · rw [basisFun_mul]
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  · intro x hx
    exact Submodule.mem_span_singleton.mpr
      ⟨x i, (basisFun_mul i x).symm.trans ((J).mem_peirce_one.mp hx)⟩

variable (ι) in
/-- The standard coordinate basis forms a Jordan frame even for an empty index type. -/
theorem orthant_jordanFrame : (J).JordanFrame b := by
  classical
  refine ⟨⟨fun i => (orthant_basisFun_primitive i).ne_zero,
    fun i => (orthant_basisFun_primitive i).idem, ?_, ?_⟩, orthant_basisFun_primitive⟩
  · intro i j hij
    rw [basisFun_mul]
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, hij]
  · simpa only [EuclideanSpace.basisFun_repr, orthantUnit_apply, one_smul] using
      (b).sum_repr (orthantUnit ι)

private theorem orthant_decomposition (x : V) : x = ∑ i, x i • b i :=
  ((b).sum_repr x).symm

/-- Arbitrary Jordan spectral functions act coordinate by coordinate. -/
theorem orthant_spectralMap_apply (f : ℝ → ℝ) (x : V) (i : ι) :
    (J).spectralMap f x i = f (x i) := by
  rw [(J).spectralMap_eq_sum f (orthant_jordanFrame ι).toSpectralIdempotents
    (orthant_decomposition x)]
  exact congrArg (fun z : V => z i)
    ((b).sum_repr (WithLp.toLp 2 fun j => f (x j)))

/-- The quadratic representation is diagonal with entries `x i ^ 2`. -/
theorem orthant_quadraticRepresentation_apply (x y : V) (i : ι) :
    (J).quadraticRepresentation x y i = x i ^ 2 * y i := by
  change x i * (x i * y i) + x i * (x i * y i) - x i * x i * y i = _
  rw [sq, mul_assoc, add_sub_cancel_right]

variable (ι) in
/-- There is one primitive idempotent in the coordinate frame per index. -/
theorem orthant_jordanRank : (J).jordanRank = Fintype.card ι :=
  (orthant_jordanFrame ι).jordanRank_eq

/-- The canonical spectrum contains each coordinate with its multiplicity. -/
theorem orthant_jordanSpectrum (x : V) :
    (J).jordanSpectrum x = Finset.univ.val.map x.ofLp :=
  (orthant_jordanFrame ι).jordanSpectrum_eq (orthant_decomposition x)

/-- The canonical trace is the coordinate sum. -/
theorem orthant_jordanTrace (x : V) : (J).jordanTrace x = ∑ i, x i :=
  (orthant_jordanFrame ι).jordanTrace_eq_sum (orthant_decomposition x)

/-- The trace pairing has the Euclidean normalization, with no scale factor. -/
theorem orthant_jordanTrace_prod (x y : V) :
    (J).jordanTrace (orthantJordanProduct x y) = ⟪x, y⟫ := by
  simp only [orthant_jordanTrace, orthantJordanProduct_apply, PiLp.inner_apply, Real.inner_apply]

/-- The canonical determinant is the coordinate product. -/
theorem orthant_jordanDet (x : V) : (J).jordanDet x = ∏ i, x i :=
  (orthant_jordanFrame ι).jordanDet_eq_prod (orthant_decomposition x)

variable (ι) in
/-- The orthant consists exactly of the Jordan squares, by coordinate square roots. -/
theorem orthant_squareCone : (J).squareCone = nonnegOrthant ι := by
  apply ProperCone.ext
  intro x
  rw [(J).mem_squareCone, mem_nonnegOrthant]
  constructor
  · rintro ⟨u, rfl⟩ i
    exact mul_self_nonneg (u i)
  · intro hx
    refine ⟨(J).spectralMap Real.sqrt x, PiLp.ext fun i => ?_⟩
    rw [orthantJordanProduct_apply, orthant_spectralMap_apply, Real.mul_self_sqrt (hx i)]

/-- Positive spectral truncation is the ordinary positive part of a vector. -/
theorem orthant_coneProjection_squareCone (x : V) :
    coneProjection (J).squareCone x = x⁺ := by
  rw [(J).coneProjection_squareCone]
  exact PiLp.ext fun i => orthant_spectralMap_apply (fun t => max t 0) x i

/-- Feasible factors are orthogonal exactly when each coordinate product vanishes. -/
theorem orthant_inner_eq_zero_iff {x y : V}
    (hx : x ∈ nonnegOrthant ι) (hy : y ∈ nonnegOrthant ι) :
    ⟪x, y⟫ = 0 ↔ ∀ i, x i * y i = 0 := by
  rw [← orthant_squareCone] at hx hy
  rw [(J).inner_eq_zero_iff_prod_eq_zero hx hy, orthantJordanProduct_eq_zero_iff]

/-- For feasible factors, the projection equation tests coordinate complementarity. -/
theorem orthant_coneProjection_squareCone_sub_eq_iff {x y : V}
    (hx : x ∈ nonnegOrthant ι) (hy : y ∈ nonnegOrthant ι) :
    coneProjection (J).squareCone (x - y) = x ↔ ∀ i, x i * y i = 0 := by
  rw [(J).coneProjection_squareCone_sub_eq_iff, orthant_squareCone, and_iff_right hx,
    and_iff_right hy, orthantJordanProduct_eq_zero_iff]

end Optimlib
