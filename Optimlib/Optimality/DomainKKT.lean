/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Descent
public import Optimlib.Duality.AffineSlater
public import Optimlib.Optimality.ConstraintQualification
public import Optimlib.Variational.ConvexNormal
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# KKT conditions on a common domain

The certificate minimizes the Lagrangian on the domain, not on the affine
feasible set. At a differentiability point the negative gradient is an
outward domain normal. It must vanish at an interior point.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {D : Set X} {f : X → ℝ} {x : X}

/-- First-order optimality uses only an ambient derivative at the candidate. -/
theorem isMinOn_iff_neg_gradient_mem_regularNormalConeAt [CompleteSpace X]
    (hf : ConvexOn ℝ D f) (hx : x ∈ D) (hd : DifferentiableAt ℝ f x) :
    IsMinOn f D x ↔ -gradient f x ∈ regularNormalConeAt D x := by
  rw [mem_regularNormalConeAt_iff_of_convex hf.1, and_iff_right hx]
  simp only [inner_neg_left, neg_nonpos]
  constructor
  · intro hm y hy
    rw [inner_gradient_left]
    exact hm.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (hf.1.segment_subset hx hy))
  · exact fun h _ hy => (le_add_of_nonneg_right (h _ hy)).trans
      (add_inner_gradient_le_of_convexOn hf hx hy hd)

/-- At an interior point, in particular on an open domain, the domain normal is zero. -/
theorem isMinOn_iff_gradient_eq_zero_of_mem_interior [CompleteSpace X]
    (hf : ConvexOn ℝ D f) (hx : x ∈ interior D) (hd : DifferentiableAt ℝ f x) :
    IsMinOn f D x ↔ gradient f x = 0 := by
  rw [isMinOn_iff_neg_gradient_mem_regularNormalConeAt hf (interior_subset hx) hd,
    regularNormalConeAt_of_mem_interior hx, Set.mem_singleton_iff, neg_eq_zero]

namespace Mixed

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

/-- Domain KKT conditions with separate nonlinear and affine inequality blocks. -/
structure KKT (D : Set X) (f : X → ℝ) (g : ι → X → ℝ)
    (B : X →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
    (A : X →L[ℝ] EuclideanSpace ℝ τ) (b : EuclideanSpace ℝ τ)
    (x : X) (l : EuclideanSpace ℝ ι) (μ : EuclideanSpace ℝ κ) (ν : EuclideanSpace ℝ τ) : Prop where
  feasible : x ∈ feasibleSet D g B d A b
  nonneg : 0 ≤ l
  affine_nonneg : 0 ≤ μ
  complementary : ∀ i, l i * g i x = 0
  affine_complementary : ∀ i, μ i * (B x i - d i) = 0
  minimum : IsMinOn (lagrangian f g B d A b l μ ν) D x

variable {g : ι → X → ℝ} {B : X →L[ℝ] EuclideanSpace ℝ κ} {d : EuclideanSpace ℝ κ}
  {A : X →L[ℝ] EuclideanSpace ℝ τ} {b : EuclideanSpace ℝ τ}
  {l : EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ κ} {ν : EuclideanSpace ℝ τ}

private theorem lagrangian_of_feasible (hx : x ∈ feasibleSet D g B d A b) :
    lagrangian f g B d A b l μ ν x =
      f x + ∑ i, l i * g i x + ∑ j, μ j * (B x j - d j) := by
  simp [lagrangian, hx.2.1.2, PiLp.inner_apply, mul_comm]

/-- Sufficiency requires neither convexity nor a constraint qualification. -/
theorem KKT.mem_minimizers (hk : KKT D f g B d A b x l μ ν) :
    x ∈ minimizers f (feasibleSet D g B d A b) := by
  refine ⟨hk.feasible, isMinOn_iff.mpr fun y hy => ?_⟩
  have h := isMinOn_iff.mp hk.minimum y hy.1
  rw [lagrangian_of_feasible hk.feasible, lagrangian_of_feasible hy] at h
  simp only [hk.complementary, hk.affine_complementary, Finset.sum_const_zero, add_zero] at h
  exact h.trans ((add_le_of_nonpos_right (Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (hk.affine_nonneg i) (sub_nonpos.mpr (hy.2.1.1 i)))).trans
    (add_le_of_nonpos_right (Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hk.nonneg i) (hy.2.2 i))))

/-- Refined Slater necessity at an attained primal optimum. No derivatives are needed. -/
theorem exists_kkt [FiniteDimensional ℝ X]
    (hf : ConvexOn ℝ D f) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hs : ∃ z ∈ intrinsicInterior ℝ D, z ∈ polyhedron B d A b ∧ ∀ i, g i z < 0)
    (hx : x ∈ minimizers f (feasibleSet D g B d A b)) :
    ∃ l μ ν, KKT D f g B d A b x l μ ν := by
  obtain ⟨l, μ, ν, hl, hμ, h⟩ := exists_multipliers hf hg hs (isMinOn_iff.mp hx.2)
  have hi (i : ι) (_ : i ∈ Finset.univ) : l i * g i x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hl i) (hx.1.2.2 i)
  have hj (j : κ) (_ : j ∈ Finset.univ) : μ j * (B x j - d j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hμ j) (sub_nonpos.mpr (hx.1.2.1.1 j))
  have h₁ := Finset.sum_nonpos hi
  have h₂ := Finset.sum_nonpos hj
  have h₃ := h x hx.1.1
  rw [lagrangian_of_feasible hx.1] at h₃
  refine ⟨l, μ, ν, hx.1, hl, hμ, fun i => ?_, fun j => ?_, isMinOn_iff.mpr fun y hy => ?_⟩
  · exact (Finset.sum_eq_zero_iff_of_nonpos hi).mp (by linarith) i (Finset.mem_univ i)
  · exact (Finset.sum_eq_zero_iff_of_nonpos hj).mp (by linarith) j (Finset.mem_univ j)
  · rw [lagrangian_of_feasible hx.1]
    exact le_trans (by linarith) (h y hy)

private theorem convexOn_affine_pairing (hD : Convex ℝ D)
    (C : X →L[ℝ] EuclideanSpace ℝ κ) (c m : EuclideanSpace ℝ κ) :
    ConvexOn ℝ D (fun y => ⟪m, C y - c⟫) := by
  refine ⟨hD, fun y _ z _ r s _ _ hrs => ?_⟩
  simp only [map_add, map_smul, inner_sub_right, inner_add_right, real_inner_smul_right,
    smul_eq_mul]
  exact le_of_eq (by linear_combination ⟪m, c⟫ * hrs)

/-- The affine terms preserve convexity with either sign of their multipliers. -/
theorem convexOn_lagrangian (hf : ConvexOn ℝ D f) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hl : 0 ≤ l) : ConvexOn ℝ D (lagrangian f g B d A b l μ ν) := by
  have hi : ConvexOn ℝ D (fun y => ∑ i, l i * g i y) := by
    refine ⟨hf.1, fun y hy z hz r s hr hs hrs => ?_⟩
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ((hg i).smul (hl i)).2 hy hz hr hs hrs
  exact ((hf.add hi).add (convexOn_affine_pairing hf.1 B d μ)).add
    (convexOn_affine_pairing hf.1 A b ν)

variable [FiniteDimensional ℝ X]

/-- The ambient gradient collects the three blocks of row gradients. -/
theorem hasGradientAt_lagrangian (df : DifferentiableAt ℝ f x)
    (dg : ∀ i, DifferentiableAt ℝ (g i) x) :
    HasGradientAt (lagrangian f g B d A b l μ ν)
      (gradient f x + ∑ i, l i • gradient (g i) x +
        ∑ i, μ i • gradient (fun y => B y i - d i) x +
        ∑ i, ν i • gradient (fun y => A y i - b i) x) x := by
  have dB (i : κ) : DifferentiableAt ℝ (fun y => B y i - d i) x :=
    (((EuclideanSpace.proj i).comp B).differentiableAt).sub_const _
  have dA (i : τ) : DifferentiableAt ℝ (fun y => A y i - b i) x :=
    (((EuclideanSpace.proj i).comp A).differentiableAt).sub_const _
  rw [hasGradientAt_iff_hasFDerivAt]
  unfold lagrangian
  simp only [PiLp.inner_apply, Real.inner_apply, PiLp.sub_apply, map_add, map_sum,
    map_smul, toDual_gradient]
  exact ((df.hasFDerivAt.fun_add (HasFDerivAt.fun_sum fun i _ =>
    (dg i).hasFDerivAt.const_mul (l i))).fun_add (HasFDerivAt.fun_sum fun i _ =>
      (dB i).hasFDerivAt.const_mul (μ i))).fun_add (HasFDerivAt.fun_sum fun i _ =>
        (dA i).hasFDerivAt.const_mul (ν i))

/-- On the whole space, combining the two inequality blocks gives exactly
the usual NLP certificate, with no need for strict feasibility. -/
theorem kkt_univ_iff_nlp (hf : ConvexOn ℝ Set.univ f)
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i)) (df : DifferentiableAt ℝ f x)
    (dg : ∀ i, DifferentiableAt ℝ (g i) x) :
    KKT Set.univ f g B d A b x l μ ν ↔
      NLP.KKT f (Sum.elim g (fun i y => B y i - d i)) (fun i y => A y i - b i) x
        (Sum.elim l.ofLp μ.ofLp) ν.ofLp := by
  have hd := hasGradientAt_lagrangian (B := B) (d := d) (A := A) (b := b)
    (l := l) (μ := μ) (ν := ν) df dg
  have hmin (hl : 0 ≤ l) := isMinOn_iff_gradient_eq_zero_of_mem_interior
    (convexOn_lagrangian hf hg hl) (by simp : x ∈ interior Set.univ) hd.differentiableAt
  constructor
  · intro h
    refine ⟨⟨Sum.forall.mpr ⟨h.feasible.2.2, fun i => sub_nonpos.mpr (h.feasible.2.1.1 i)⟩,
      fun i => sub_eq_zero.mpr (congrArg (fun z : EuclideanSpace ℝ τ => z i) h.feasible.2.1.2)⟩,
      Sum.forall.mpr ⟨h.nonneg, h.affine_nonneg⟩,
      Sum.forall.mpr ⟨h.complementary, h.affine_complementary⟩, ?_⟩
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← add_assoc, hd.gradient]
      using (hmin h.nonneg).mp h.minimum
  · intro h
    have hl : 0 ≤ l := fun i => h.nonneg (.inl i)
    refine ⟨⟨Set.mem_univ x, ⟨fun i => sub_nonpos.mp (h.feasible.1 (.inr i)),
      PiLp.ext fun i => sub_eq_zero.mp (h.feasible.2 i)⟩, fun i => h.feasible.1 (.inl i)⟩,
      hl, fun i => h.nonneg (.inr i), fun i => h.complementary (.inl i),
      fun i => h.complementary (.inr i), (hmin hl).mpr ?_⟩
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← add_assoc, hd.gradient]
      using h.stationarity

end Mixed

end Optimlib
