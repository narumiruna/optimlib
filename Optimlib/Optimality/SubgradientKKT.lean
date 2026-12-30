module

public import Optimlib.Optimality.DomainKKT
public import Optimlib.Convex.SubdiffAffine
import Optimlib.Convex.SubdiffBasic

@[expose] public section

set_option autoImplicit false

open Set
open scoped Pointwise RealInnerProductSpace

namespace Optimlib

variable {X ι κ τ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {f : X → ℝ} {g : ι → X → ℝ} {x : X}

private theorem convexSubdiff_coe_add {q : X → ℝ} (hf : ConvexOn ℝ univ f)
    (hq : ConvexOn ℝ univ q) (x : X) :
    convexSubdiff (fun y => ((f y + q y : ℝ) : EReal)) x =
      convexSubdiff (fun y => (f y : EReal)) x + convexSubdiff (fun y => (q y : EReal)) x := by
  simpa only [EReal.coe_add, Pi.add_def] using convexSubdiff_add_of_ri
    (isProperFunction_coe f) (isProperFunction_coe q) (convex_realEpigraph_coe_iff.mpr hf)
    (convex_realEpigraph_coe_iff.mpr hq) (x := x) (by simp) (by simp)
    ⟨x, interior_subset_intrinsicInterior (by simp), interior_subset_intrinsicInterior (by simp)⟩

private theorem convexSubdiff_coe_mul {a : ℝ} (ha : 0 ≤ a) (hf : ConvexOn ℝ univ f) (x : X) :
    convexSubdiff (fun y => ((a * f y : ℝ) : EReal)) x =
      a • convexSubdiff (fun y => (f y : EReal)) x := by
  rcases ha.eq_or_lt with rfl | ha
  · obtain ⟨u, hu⟩ := convexSubdiff_coe_nonempty hf x
    ext w
    simp only [zero_mul, mem_smul_set, zero_smul]
    constructor
    · intro hw
      have ht := mem_convexSubdiff_coe_iff.mp hw (x + w)
      rw [add_sub_cancel_left, zero_add, real_inner_self_eq_norm_sq] at ht
      exact ⟨u, hu, (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg _)))).symm⟩
    · rintro ⟨_, _, rfl⟩
      exact mem_convexSubdiff_coe_iff.mpr fun y => by simp
  · simpa only [EReal.coe_mul] using convexSubdiff_const_mul ha (fun y => (f y : EReal)) x

theorem convexSubdiff_coe_add_weighted_sum (hf : ConvexOn ℝ univ f)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (s : Finset ι) (x : X) :
    convexSubdiff (fun y => ((f y + ∑ i ∈ s, l i * g i y : ℝ) : EReal)) x =
      convexSubdiff (fun y => (f y : EReal)) x +
        ∑ i ∈ s, l i • convexSubdiff (fun y => (g i y : EReal)) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc : ConvexOn ℝ univ (fun y => ∑ j ∈ s, l j * g j y) := by
      refine ⟨convex_univ, fun y hy z hz r t hr ht hrt => ?_⟩
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => ((hg j).smul (hl j)).2 hy hz hr ht hrt
    have he (y : X) : f y + ∑ j ∈ insert i s, l j * g j y =
        (f y + ∑ j ∈ s, l j * g j y) + l i * g i y := by
      rw [Finset.sum_insert hi, add_comm (l i * g i y), add_assoc]
    simp_rw [he]
    have hc' : ConvexOn ℝ univ (fun y => f y + ∑ j ∈ s, l j * g j y) := hf.add hc
    have hi' : ConvexOn ℝ univ (fun y => l i * g i y) := (hg i).smul (hl i)
    rw [convexSubdiff_coe_add hc' hi', convexSubdiff_coe_mul (hl i) (hg i),
      Finset.sum_insert hi, add_comm (l i • _), ← add_assoc, ih]

namespace Mixed

variable [Fintype ι] [Fintype κ] [Fintype τ]
  {D : Set X} {B : X →L[ℝ] EuclideanSpace ℝ κ} {d : EuclideanSpace ℝ κ}
  {A : X →L[ℝ] EuclideanSpace ℝ τ} {b : EuclideanSpace ℝ τ}
  {l : EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ κ} {ν : EuclideanSpace ℝ τ}

theorem convexSubdiff_lagrangian (hf : ConvexOn ℝ univ f)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hl : 0 ≤ l) (x : X) :
    convexSubdiff (fun y => (lagrangian f g B d A b l μ ν y : EReal)) x =
      convexSubdiff (fun y => (f y : EReal)) x +
        (∑ i, l i • convexSubdiff (fun y => (g i y : EReal)) x) +
        {B.adjoint μ} + {A.adjoint ν} := by
  have he (y : X) : (lagrangian f g B d A b l μ ν y : EReal) =
      ((f y + ∑ i, l i * g i y : ℝ) : EReal) + ↑(⟪B.adjoint μ, y⟫ + -⟪μ, d⟫) +
        ↑(⟪A.adjoint ν, y⟫ + -⟪ν, b⟫) := by
    rw [lagrangian, B.adjoint_inner_left, A.adjoint_inner_left, inner_sub_right,
      inner_sub_right, sub_eq_add_neg, sub_eq_add_neg, ← EReal.coe_add, ← EReal.coe_add]
  simp_rw [he]
  rw [convexSubdiff_add_affine, convexSubdiff_add_affine,
    convexSubdiff_coe_add_weighted_sum hf hg (l := l.ofLp) hl]

def SubgradientKKT (D : Set X) (f : X → ℝ) (g : ι → X → ℝ)
    (B : X →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
    (A : X →L[ℝ] EuclideanSpace ℝ τ) (b : EuclideanSpace ℝ τ)
    (x : X) (l : EuclideanSpace ℝ ι) (μ : EuclideanSpace ℝ κ) (ν : EuclideanSpace ℝ τ) : Prop :=
  x ∈ feasibleSet D g B d A b ∧ 0 ≤ l ∧ 0 ≤ μ ∧ (∀ i, l i * g i x = 0) ∧
    (∀ i, μ i * (B x i - d i) = 0) ∧
    0 ∈ convexSubdiff (fun y => (f y : EReal)) x +
      (∑ i, l i • convexSubdiff (fun y => (g i y : EReal)) x) +
      {B.adjoint μ} + {A.adjoint ν} + regularNormalConeAt D x

theorem kkt_iff_subgradientKKT (hf : ConvexOn ℝ univ f) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hD : Convex ℝ D) (hri : (intrinsicInterior ℝ D).Nonempty) :
    KKT D f g B d A b x l μ ν ↔ SubgradientKKT D f g B d A b x l μ ν := by
  have he (hx : x ∈ D) (hl : 0 ≤ l) : IsMinOn (lagrangian f g B d A b l μ ν) D x ↔
      0 ∈ convexSubdiff (fun y => (lagrangian f g B d A b l μ ν y : EReal)) x +
        regularNormalConeAt D x := by
    obtain ⟨z, hz⟩ := hri
    rw [← isMinOn_iff_zero_mem_convexSubdiff_add_regularNormalConeAt_of_ri
      (isProperFunction_coe _) (convex_realEpigraph_coe_iff.mpr (convexOn_lagrangian hf hg hl))
      hD hx (by simp) ⟨z, hz, interior_subset_intrinsicInterior (by simp)⟩]
    simp only [isMinOn_iff, EReal.coe_le_coe_iff]
  constructor
  · intro hk
    exact ⟨hk.feasible, hk.nonneg, hk.affine_nonneg, hk.complementary, hk.affine_complementary,
      by rw [← convexSubdiff_lagrangian hf hg hk.nonneg]; exact (he hk.feasible.1 hk.nonneg).mp hk.minimum⟩
  · rintro ⟨hx, hl, hμ, hc, hc', hs⟩
    rw [← convexSubdiff_lagrangian hf hg hl] at hs
    exact ⟨hx, hl, hμ, hc, hc', (he hx.1 hl).mpr hs⟩

theorem mem_minimizers_iff_exists_subgradientKKT (hf : ConvexOn ℝ univ f)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hD : Convex ℝ D)
    (hs : ∃ z ∈ intrinsicInterior ℝ D, z ∈ polyhedron B d A b ∧ ∀ i, g i z < 0) :
    x ∈ minimizers f (feasibleSet D g B d A b) ↔
      ∃ l μ ν, SubgradientKKT D f g B d A b x l μ ν := by
  have hri : (intrinsicInterior ℝ D).Nonempty := hs.imp fun _ h => h.1
  simp_rw [← kkt_iff_subgradientKKT hf hg hD hri]
  exact ⟨exists_kkt (hf.subset (subset_univ D) hD) (fun i => (hg i).subset (subset_univ D) hD) hs,
    fun ⟨_, _, _, hk⟩ => hk.mem_minimizers⟩

end Mixed
end Optimlib
