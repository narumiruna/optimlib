/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.ComplementarityTangent
public import Optimlib.Cone.SecondOrder.SecondOrderTangent
import Mathlib.Tactic.Module

/-!
# Second-order tangency at a pair of nonzero complementary points

Both points use the same moving unit vector, with opposite signs. The mixed
projection formula determines its acceleration. Eliminating that acceleration
leaves two scalar curvature conditions and one vector coupling condition.
-/

@[expose] public section

noncomputable section

open NormedSpace
open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "K" => (secondOrderCone E : Set V)
local notation "Ω" => socComplementaritySet E

private theorem frame_add_eq_iff (r : ℝ) (n k : E) (p : V) :
    r • socFrameMax n + WithLp.toLp 2 (0, k) = p ↔
      r * (1 / 2) = p.fst ∧ p.snd = p.fst • n + k := by
  rw [socFrameMax, smul_smul, ← (WithLp.ofLp_injective 2).eq_iff, Prod.ext_iff]
  change (r * (1 / 2) * 1 + 0 = p.fst ∧ (r * (1 / 2)) • n + k = p.snd) ↔ _
  rw [mul_one, add_zero]
  exact and_congr_right fun h => by rw [h, eq_comm]

/-- Eliminate the common angular acceleration `j`. Its normal component is
fixed by the unit length constraint, while its tangential part cancels in
the weighted sum `A • Q + B • P`. -/
private theorem mixed_acceleration_iff {A B a b c f γ : ℝ} {n g j P Q : E}
    (hR : 0 < A + B) (hn : ‖n‖ = 1) (hg : ⟪n, g⟫ = 0)
    (hγ : γ = ⟪n, P - Q⟫ + (A + B) * ‖g‖ ^ 2)
    (hj : (A + B) • j = P - Q - γ • n - (2 * (a + b)) • g) :
    ((c - f + γ) * (1 / 2) = c ∧ P = c • n + ((2 * a) • g + A • j)) ↔
      c = ⟪n, P⟫ + A * ‖g‖ ^ 2 ∧ f = ⟪-n, Q⟫ + B * ‖-g‖ ^ 2 ∧
      (A * b - B * a) • (-g - g) - c • (B • -n) - f • (A • n) = A • Q + B • P := by
  rw [inner_neg_left, norm_neg]
  rw [inner_sub_right] at hγ
  constructor
  · rintro ⟨hc, hP⟩
    have he : γ = c + f := by linarith only [hc]
    have hjn : ⟪n, j⟫ = -‖g‖ ^ 2 := by
      have h := congrArg (fun v => ⟪n, v⟫) hj
      simp only [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hn, hg] at h
      apply mul_left_cancel₀ hR.ne'
      linarith only [h, hγ]
    have hQ : Q = f • -n + ((2 * b) • -g - B • j) := by
      calc
        Q = P - γ • n - (2 * (a + b)) • g - (A + B) • j := by rw [hj]; module
        _ = _ := by rw [hP, he]; module
    rw [hP, hQ]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, inner_neg_right,
      real_inner_self_eq_norm_sq, hn, hg, hjn]
    exact ⟨by ring, by ring, by module⟩
  · rintro ⟨hP, hQ, hsum⟩
    have he : γ = c + f := by linarith only [hP, hQ, hγ]
    refine ⟨by linarith only [he], ?_⟩
    apply smul_right_injective E hR.ne'
    calc
      (A + B) • P = (A • Q + B • P) + A • (P - Q) := by module
      _ = (A + B) • (c • n + (2 * a) • g) + A • (A + B) • j := by
        rw [← hsum, hj, he]
        module
      _ = _ := by module

/-- Read both velocities from the mixed branch of the first derivative. -/
private theorem mixed_velocities {A B : ℝ} {z d w : V}
    (ht : z.fst = A - B) (hr : ‖z.snd‖ = A + B)
    (hl : -‖z.snd‖ < z.fst) (hu : z.fst < ‖z.snd‖)
    (hd : socProjectionDirectionalDeriv z (d - w) = d) :
    let n := normalize z.snd
    let g := unitFirst z.snd (d - w).snd
    radialFirst z.snd (d - w).snd = d.fst + w.fst ∧
      d.snd = d.fst • n + A • g ∧ w.snd = w.fst • -n + B • -g := by
  have hR : 0 < ‖z.snd‖ := by linarith
  simp only [socProjectionDirectionalDeriv, hu.not_gt, hl.not_gt, hR.ne', hu.ne, hl.ne',
    ↓reduceIte, frame_add_eq_iff, WithLp.sub_fst] at hd
  obtain ⟨hβ, hds⟩ := hd
  have he : radialFirst z.snd (d - w).snd = d.fst + w.fst := by
    unfold radialFirst
    linarith only [hβ]
  have hfac : (z.fst + ‖z.snd‖) / (2 * ‖z.snd‖) = A * ‖z.snd‖⁻¹ := by
    field_simp
    linarith only [ht, hr]
  rw [hfac, mul_smul] at hds
  let n := normalize z.snd
  let g := unitFirst z.snd (d - w).snd
  change d.snd = d.fst • n + A • g at hds
  refine ⟨he, hds, ?_⟩
  have hdiff : (A + B) • g = d.snd - w.snd - (d.fst + w.fst) • n := by
    unfold g unitFirst
    rw [← hr, smul_inv_smul₀ hR.ne', he]
    rfl
  calc
    w.snd = d.snd - (d.fst + w.fst) • n - (A + B) • g := by rw [hdiff]; module
    _ = _ := by rw [hds]; module

variable [CompleteSpace E]

/-- Recover the angular velocity and the scalar curvature test on one cone. -/
private theorem frontier_in_frame {x d : V} {n g : E}
    (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst) (hnx : normalize x.snd = n)
    (hn : ‖n‖ = 1) (hg : ⟪n, g⟫ = 0) (hd : d.snd = d.fst • n + x.fst • g) (p : V) :
    unitFirst x.snd d.snd = g ∧
      (p ∈ frontier (secondOrderTangentSet K x d) ↔
        p.fst = ⟪n, p.snd⟫ + x.fst * ‖g‖ ^ 2) := by
  have hβ : radialFirst x.snd d.snd = d.fst := by
    rw [radialFirst, hnx, hd, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn, hg]
    ring
  have htan : ⟪socReflect x, d⟫ = 0 := by rw [socReflect_inner_radial hx, hβ, sub_self, mul_zero]
  have hu : unitFirst x.snd d.snd = g := by
    rw [unitFirst, ← hx, hβ, hnx, hd, add_sub_cancel_left, inv_smul_smul₀ hp.ne']
  refine ⟨hu, ?_⟩
  rw [mem_frontier_secondOrderTangentSet_soc_boundary_radial hx hp htan, radialSecond, hnx,
    ← hx, hu, eq_comm]

/-- Chen, Ye, Zhang and Zhou (2019), Theorem 4.5 (iii). When both complementary
points are nonzero, both accelerations must be on their respective second-order
frontiers and satisfy the vector coupling equation. -/
theorem mem_secondOrderTangentSet_socComplementaritySet_both {x y d w : V}
    (hxy : (x, y) ∈ Ω) (hx : 0 < x.fst) (hy : 0 < y.fst)
    (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) (p q : V) :
    (p, q) ∈ secondOrderTangentSet Ω (x, y) (d, w) ↔
      p ∈ frontier (secondOrderTangentSet K x d) ∧ q ∈ frontier (secondOrderTangentSet K y w) ∧
      (x.fst * w.fst - y.fst * d.fst) • (unitFirst y.snd w.snd - unitFirst x.snd d.snd) -
        p.fst • y.snd - q.fst • x.snd = x.fst • q.snd + y.fst • p.snd := by
  obtain ⟨hxb, hyb, _⟩ := socComplementarity_boundary hxy hx hy
  have hop := socComplementarity_normal hxy hx hy
  have hR := add_pos hx hy
  have hnx : ‖normalize x.snd‖ = 1 := norm_normalize (norm_ne_zero_iff.mp (hxb ▸ hx.ne'))
  obtain ⟨hr, hzn'⟩ := socComplementarity_sub_frame hxy hx hy
  have hzn := hzn'.symm
  have hyn : normalize y.snd = -normalize (x - y).snd := by rw [hop, hzn]
  have hn : ‖normalize (x - y).snd‖ = 1 := hzn ▸ hnx
  have hl : -‖(x - y).snd‖ < (x - y).fst := by rw [hr, WithLp.sub_fst]; linarith
  have hu : (x - y).fst < ‖(x - y).snd‖ := by rw [hr, WithLp.sub_fst]; linarith
  have hg : ⟪normalize (x - y).snd, unitFirst (x - y).snd (d - w).snd⟫ = 0 := by
    rw [unitFirst, radialFirst, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn]
    ring
  obtain ⟨hβ, hd, hw⟩ := mixed_velocities (WithLp.sub_fst x y) hr hl hu
    ((mem_posTangentConeAt_socComplementaritySet_iff hxy d w).mp hdw)
  obtain ⟨hgx, hp⟩ := frontier_in_frame hxb hx hzn hn hg hd p
  obtain ⟨hgy, hq⟩ := frontier_in_frame hyb hy hyn (by rw [norm_neg, hn])
    (by rw [inner_neg_left, inner_neg_right, hg, neg_zero, neg_zero]) hw q
  have hxs : x.snd = x.fst • normalize (x - y).snd := by
    rw [← hzn, hxb, norm_smul_normalize]
  have hys : y.snd = y.fst • -normalize (x - y).snd := by
    rw [← hyn, hyb, norm_smul_normalize]
  rw [mem_secondOrderTangentSet_socComplementaritySet_iff hxy hdw,
    socProjectionSecondDirectionalDeriv_of_middle hl hu, hp, hq, hgx, hgy, hxs, hys]
  rw [socProjectionSecondMixed, frame_add_eq_iff, WithLp.sub_fst, WithLp.sub_fst, hβ,
    show d.fst - w.fst + (d.fst + w.fst) = 2 * d.fst by ring,
    show ((x - y).fst + ‖(x - y).snd‖) / 2 = x.fst by rw [WithLp.sub_fst, hr]; ring]
  apply mixed_acceleration_iff hR hn hg
  · rw [radialSecond, hr]
    rfl
  · rw [unitSecond, hr, smul_inv_smul₀ hR.ne', hβ]
    rfl

end Optimlib
