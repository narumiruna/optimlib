/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Optimlib.Duality.Lagrange

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Slater's condition for cone inequalities

Strict feasibility makes the upper image in the perturbation and objective
variables full-dimensional. Separating its interior gives a multiplier for every
finite lower bound, even if the infimum is not attained. The primal domain may
itself lie in an affine subspace.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Convexity of `g` on `S` in the order induced by `K`. -/
def ConeConvexOn (K : ProperCone ℝ Y) (S : Set X) (g : X → Y) : Prop :=
  Convex ℝ S ∧ ∀ x ∈ S, ∀ z ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    a • g x + b • g z - g (a • x + b • z) ∈ K

variable {K : ProperCone ℝ Y} {S : Set X} {f : X → ℝ} {g : X → Y} {v : ℝ}

private theorem convex_lagrangeUpperImage (hf : ConvexOn ℝ S f) (hg : ConeConvexOn K S g) :
    Convex ℝ {p : Y × ℝ | ∃ x ∈ S, p.1 - g x ∈ K ∧ f x ≤ p.2} := by
  rintro p ⟨x, hx, hpx, hfx⟩ q ⟨z, hz, hqz, hfz⟩ a b ha hb hab
  refine ⟨_, hf.1 hx hz ha hb hab, ?_, (hf.2 hx hz ha hb hab).trans
    (add_le_add (smul_le_smul_of_nonneg_left hfx ha) (smul_le_smul_of_nonneg_left hfz hb))⟩
  have h := K.add_mem (K.convex hpx hqz ha hb hab) (hg.2 x hx z hz a b ha hb hab)
  rwa [smul_sub, smul_sub, ← add_sub_add_comm, sub_add_sub_cancel] at h

variable [CompleteSpace Y]

/-- Normalize a separator at `(0, v)` using a point directly above it in the
interior. The resulting affine lower bound holds on all of `A`. -/
private theorem exists_upperImage_support {A : Set (Y × ℝ)} {r : ℝ} (hc : Convex ℝ A)
    (hs : ((0 : Y), r) ∈ interior A) (hr : v < r) (hl : ∀ t, ((0 : Y), t) ∈ A → v ≤ t) :
    ∃ y : Y, ∀ p ∈ A, v ≤ p.2 + ⟪p.1, y⟫ := by
  have hout : ((0 : Y), v) ∉ interior A := by
    intro hin
    have h := preimage_interior_subset_interior_preimage
      (f := fun t : ℝ => ((0 : Y), t)) (continuous_const.prodMk continuous_id)
      (t := A) (a := v) hin
    have h' : v ∈ interior (Set.Ici v) := interior_mono (fun t ht => hl t ht) h
    rw [interior_Ici] at h'
    exact lt_irrefl v h'
  obtain ⟨F, hF⟩ := geometric_hahn_banach_point_open hc.interior isOpen_interior hout
  have hle : A ⊆ {p | F (0, v) ≤ F p} := by
    apply Set.Subset.trans subset_closure
    rw [← hc.closure_interior_eq_closure_of_nonempty_interior ⟨_, hs⟩]
    exact closure_minimal (fun p hp => (hF p hp).le) (isClosed_le continuous_const F.continuous)
  let d := F (0, 1)
  have hscale (t : ℝ) : F (0, t) = t * d := by
    simpa [d] using F.map_smul t ((0 : Y), (1 : ℝ))
  have hd : 0 < d := by
    have h := hF _ hs
    rw [hscale, hscale, ← sub_pos, ← sub_mul] at h
    exact pos_of_mul_pos_right h (sub_nonneg.mpr hr.le)
  let y := d⁻¹ • (InnerProductSpace.toDual ℝ Y).symm (F.comp (ContinuousLinearMap.inl ℝ Y ℝ))
  refine ⟨y, ?_⟩
  rintro ⟨u, t⟩ hp
  have h : F (0, v) ≤ F (u, t) := hle hp
  rw [show (u, t) = ((0 : Y), t) + (u, (0 : ℝ)) by simp, map_add, hscale, hscale] at h
  change v ≤ t + ⟪u, y⟫
  rw [real_inner_comm, real_inner_smul_left, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ← div_eq_inv_mul,
    ← sub_le_iff_le_add', le_div_iff₀ hd, sub_mul]
  exact sub_le_iff_le_add'.mpr h

/-- Slater's condition turns every finite lower bound on the feasible objective
into a Lagrangian lower bound on `S`. For example, `S` can enforce affine equalities. -/
theorem exists_lagrangeMultiplier_of_slater (hf : ConvexOn ℝ S f) (hg : ConeConvexOn K S g)
    (hs : ∃ x ∈ S, -g x ∈ interior (K : Set Y)) (hv : ∀ x ∈ S, -g x ∈ K → v ≤ f x) :
    ∃ y ∈ ProperCone.innerDual (K : Set Y), ∀ x ∈ S, v ≤ lagrangian f g x y := by
  obtain ⟨x₀, hx₀, hstrict⟩ := hs
  let A := {p : Y × ℝ | ∃ x ∈ S, p.1 - g x ∈ K ∧ f x ≤ p.2}
  have h₀ := hv x₀ hx₀ (interior_subset hstrict)
  have hint : ((0 : Y), f x₀ + 1) ∈ interior A := by
    let U := {p : Y × ℝ | p.1 - g x₀ ∈ interior (K : Set Y)} ∩ {p | f x₀ < p.2}
    have hopen : IsOpen U :=
      (isOpen_interior.preimage (continuous_fst.sub continuous_const)).inter
        (isOpen_lt continuous_const continuous_snd)
    refine interior_maximal (s := A) (t := U) ?_ hopen ?_
    · rintro p ⟨hp, ht⟩
      exact ⟨x₀, hx₀, interior_subset hp, le_of_lt ht⟩
    · exact ⟨by simpa using hstrict, lt_add_one (f x₀)⟩
  have hl : ∀ t, ((0 : Y), t) ∈ A → v ≤ t := by
    rintro t ⟨x, hx, hk, ht⟩
    exact (hv x hx (by simpa using hk)).trans ht
  obtain ⟨y, hy⟩ := exists_upperImage_support (convex_lagrangeUpperImage hf hg) hint
    (h₀.trans_lt (lt_add_one _)) hl
  refine ⟨y, ProperCone.mem_innerDual.mpr ?_, fun x hx =>
    hy (g x, f x) ⟨x, hx, by simp, le_rfl⟩⟩
  -- No cone ray can decrease the supporting affine function without bound.
  intro k hk
  by_contra! hneg
  let t := (v - f x₀ - 1) / ⟪k, y⟫
  have ht : 0 ≤ t := div_nonneg_of_nonpos (by linarith) hneg.le
  have hm : t • k - g x₀ ∈ K := by
    rw [sub_eq_add_neg]
    exact K.add_mem (K.smul_mem hk ht) (interior_subset hstrict)
  have h : v ≤ f x₀ + ⟪t • k, y⟫ := hy (t • k, f x₀) ⟨x₀, hx₀, hm, le_rfl⟩
  rw [real_inner_smul_left, show t * ⟪k, y⟫ = v - f x₀ - 1 from div_mul_cancel₀ _ hneg.ne] at h
  linarith

/-- A finite primal infimum and strict feasibility imply equal values and dual
attainment. No primal minimizer is needed. -/
theorem lagrangeStrongDuality_of_slater (hf : ConvexOn ℝ Set.univ f)
    (hg : ConeConvexOn K Set.univ g) (hs : ∃ x, -g x ∈ interior (K : Set Y))
    (hv : optimalValue f (lagrangeFeasible K g) = (v : EReal)) :
    lagrangeDualValue K f g = optimalValue f (lagrangeFeasible K g) ∧
      ∃ y ∈ ProperCone.innerDual (K : Set Y),
        IsMaxOn (lagrangeDualFunction f g) (ProperCone.innerDual (K : Set Y) : Set Y) y ∧
        lagrangeDualFunction f g y = optimalValue f (lagrangeFeasible K g) := by
  obtain ⟨y, hy, hl⟩ := exists_lagrangeMultiplier_of_slater hf hg (by simpa using hs)
    (v := v) (fun x _ hx => EReal.coe_le_coe_iff.mp
      (hv.ge.trans (optimalValue_le f (show x ∈ lagrangeFeasible K g from hx))))
  have he : optimalValue f (lagrangeFeasible K g) ≤ lagrangeDualFunction f g y :=
    hv.le.trans (le_lagrangeDualFunction_iff.mpr fun x => hl x (Set.mem_univ _))
  exact ⟨le_antisymm (lagrangeWeakDuality K f g)
    (he.trans (lagrangeDualFunction_le_dualValue f g hy)), y, hy,
    fun z hz => (lagrangeDualFunction_le_optimalValue f g hz).trans he,
    le_antisymm (lagrangeDualFunction_le_optimalValue f g hy) he⟩

/-- Under Slater's condition every primal minimizer belongs to a saddle pair. -/
theorem exists_lagrangian_saddlePoint_of_slater (hf : ConvexOn ℝ Set.univ f)
    (hg : ConeConvexOn K Set.univ g) (hs : ∃ x, -g x ∈ interior (K : Set Y))
    {x : X} (hx : x ∈ minimizers f (lagrangeFeasible K g)) :
    ∃ y ∈ ProperCone.innerDual (K : Set Y),
      IsSaddlePointOn Set.univ (ProperCone.innerDual (K : Set Y) : Set Y) (lagrangian f g) x y := by
  obtain ⟨hfeas, hv⟩ := mem_minimizers_iff_optimalValue.mp hx
  obtain ⟨_, y, hy, _, he⟩ := lagrangeStrongDuality_of_slater hf hg hs hv
  exact ⟨y, hy, (lagrangian_isSaddlePointOn_iff hy).mpr
    ⟨hfeas, primalDualGap_eq_zero_iff.mpr (he.trans hv)⟩⟩

end Optimlib
