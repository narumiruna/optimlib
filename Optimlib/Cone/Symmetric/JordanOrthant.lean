/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.Trace
public import Optimlib.Cone.Symmetric.Projection

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*}
local notation "V" => EuclideanSpace ℝ ι

noncomputable def orthantJordanProduct (x y : V) : V :=
  WithLp.toLp 2 fun i => x i * y i

noncomputable def orthantUnit (ι : Type*) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun _ => 1

@[simp] theorem orthantJordanProduct_apply (x y : V) (i : ι) :
    orthantJordanProduct x y i = x i * y i := rfl

@[simp] theorem orthantUnit_apply (i : ι) : orthantUnit ι i = 1 := rfl

theorem orthantJordanProduct_eq_zero_iff (x y : V) :
    orthantJordanProduct x y = 0 ↔ ∀ i, x i * y i = 0 := PiLp.ext_iff

variable [Fintype ι]

variable (ι) in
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

theorem orthant_basisFun_primitive (i : ι) : (J).Primitive (b i) := by
  classical
  refine (J).primitive_of_peirce_one_le ((b).orthonormal.ne_zero i) ?_ ?_
  · rw [basisFun_mul]
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  · intro x hx
    exact Submodule.mem_span_singleton.mpr
      ⟨x i, (basisFun_mul i x).symm.trans ((J).mem_peirce_one.mp hx)⟩

variable (ι) in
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

theorem orthant_spectralMap_apply (f : ℝ → ℝ) (x : V) (i : ι) :
    (J).spectralMap f x i = f (x i) := by
  rw [(J).spectralMap_eq_sum f (orthant_jordanFrame ι).toSpectralIdempotents
    (orthant_decomposition x)]
  exact congrArg (fun z : V => z i)
    ((b).sum_repr (WithLp.toLp 2 fun j => f (x j)))

theorem orthant_quadraticRepresentation_apply (x y : V) (i : ι) :
    (J).quadraticRepresentation x y i = x i ^ 2 * y i := by
  change x i * (x i * y i) + x i * (x i * y i) - x i * x i * y i = _
  rw [sq, mul_assoc, add_sub_cancel_right]

variable (ι) in
theorem orthant_jordanRank : (J).jordanRank = Fintype.card ι :=
  (orthant_jordanFrame ι).jordanRank_eq

theorem orthant_jordanSpectrum (x : V) :
    (J).jordanSpectrum x = Finset.univ.val.map x.ofLp :=
  (orthant_jordanFrame ι).jordanSpectrum_eq (orthant_decomposition x)

theorem orthant_jordanTrace (x : V) : (J).jordanTrace x = ∑ i, x i :=
  (orthant_jordanFrame ι).jordanTrace_eq_sum (orthant_decomposition x)

theorem orthant_jordanTrace_prod (x y : V) :
    (J).jordanTrace (orthantJordanProduct x y) = ⟪x, y⟫ := by
  simp only [orthant_jordanTrace, orthantJordanProduct_apply, PiLp.inner_apply, Real.inner_apply]

theorem orthant_jordanDet (x : V) : (J).jordanDet x = ∏ i, x i :=
  (orthant_jordanFrame ι).jordanDet_eq_prod (orthant_decomposition x)

variable (ι) in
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

theorem orthant_coneProjection_squareCone (x : V) :
    coneProjection (J).squareCone x = x⁺ := by
  rw [(J).coneProjection_squareCone]
  exact PiLp.ext fun i => orthant_spectralMap_apply (fun t => max t 0) x i

theorem orthant_inner_eq_zero_iff {x y : V}
    (hx : x ∈ nonnegOrthant ι) (hy : y ∈ nonnegOrthant ι) :
    ⟪x, y⟫ = 0 ↔ ∀ i, x i * y i = 0 := by
  rw [← orthant_squareCone] at hx hy
  rw [(J).inner_eq_zero_iff_prod_eq_zero hx hy, orthantJordanProduct_eq_zero_iff]

theorem orthant_coneProjection_squareCone_sub_eq_iff {x y : V}
    (hx : x ∈ nonnegOrthant ι) (hy : y ∈ nonnegOrthant ι) :
    coneProjection (J).squareCone (x - y) = x ↔ ∀ i, x i * y i = 0 := by
  rw [(J).coneProjection_squareCone_sub_eq_iff, orthant_squareCone, and_iff_right hx,
    and_iff_right hy, orthantJordanProduct_eq_zero_iff]

end Optimlib
