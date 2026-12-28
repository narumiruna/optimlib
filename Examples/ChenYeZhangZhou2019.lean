/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Tangent formulas for SOC complementarity sets

Chen, Ye, Zhang and Zhou (2019), [§§2–5](https://math.ntnu.edu.tw/~jschen/Papers/CYZZ2019-SIOPT-2019.pdf#page=4).
The scalar coordinate comes first. The paper writes `x̂ = (x₁,-x₂)` for `socReflect x`.
Steps tend to zero from above. The acceleration `(p,q)` has coefficient `h²/2`,
not `h²`. The case `n = 0` is a ray: there is no nonzero boundary vector to normalize.
-/

open scoped RealInnerProductSpace

namespace Optimlib.ChenYeZhangZhou2019

-- The ambient dimension m = n + 1 includes the scalar coordinate.
variable (n : ℕ)
local notation "V" => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))

/-- The SOC complementarity set Ω on p. 2987. -/
noncomputable def complementaritySet : Set (V × V) :=
  let K := secondOrderCone (EuclideanSpace ℝ (Fin n))
  {p | p.1 ∈ K ∧ p.2 ∈ K ∧ ⟪p.1, p.2⟫ = 0}

/-- Chen, Ye, Zhang and Zhou (2019), *Exact formula for the second-order tangent set
of the second-order cone complementarity set*, p. 2988, equation (2).
https://math.ntnu.edu.tw/~jschen/Papers/CYZZ2019-SIOPT-2019.pdf#page=3 -/
theorem mem_complementaritySet_iff (x y : V) :
    (x, y) ∈ complementaritySet n ↔
      coneProjection (secondOrderCone (EuclideanSpace ℝ (Fin n))) (x - y) = x :=
  (secondOrderCone_projection_sub_eq_iff x y).symm

local notation "K" => (secondOrderCone (EuclideanSpace ℝ (Fin n)) : Set V)
local notation "Ω" => complementaritySet n

theorem complementaritySet_eq : Ω = socComplementaritySet (EuclideanSpace ℝ (Fin n)) := rfl

/-- Equation (3): the direction is a fixed point of the first-order projection test. -/
theorem mem_tangent_iff {x y : V} (hxy : (x, y) ∈ Ω) (d w : V) :
    (d, w) ∈ posTangentConeAt Ω (x, y) ↔ socProjectionDirectionalDeriv (x - y) (d - w) = d :=
  mem_posTangentConeAt_socComplementaritySet_iff hxy d w

/-- Equation (4), Proposition 4.1: accelerations use the same projection of differences. -/
theorem mem_secondOrderTangent_iff {x y d w : V} (hxy : (x, y) ∈ Ω)
    (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) (p q : V) :
    (p, q) ∈ secondOrderTangentSet Ω (x, y) (d, w) ↔
      socProjectionSecondDirectionalDeriv (x - y) (d - w) (p - q) = p :=
  mem_secondOrderTangentSet_socComplementaritySet_iff hxy hdw p q

/-- Theorem 4.3: both inner and outer constructions agree at each order. -/
theorem inner_eq_outer {x y d w : V} (hxy : (x, y) ∈ Ω)
    (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) :
    innerTangentConeAt Ω (x, y) = posTangentConeAt Ω (x, y) ∧
    innerSecondOrderTangentSet Ω (x, y) (d, w) = secondOrderTangentSet Ω (x, y) (d, w) :=
  socComplementaritySet_secondOrder_directionallyDifferentiable hxy hdw

/-- In the tangential cases of Theorem 4.5, `unitFirst` is the paper's angular velocity
`(d₂ - d₁ x̄₂) / x₁`. Here `x₁ = ‖x₂‖ > 0` and `x̄₂ = normalize x₂`. -/
theorem angular_velocity {x d : V} (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst)
    (hd : ⟪socReflect x, d⟫ = 0) :
    unitFirst x.snd d.snd = x.fst⁻¹ • (d.snd - d.fst • NormedSpace.normalize x.snd) := by
  rw [socReflect_inner_radial hx, mul_eq_zero_iff_left hp.ne', sub_eq_zero] at hd
  rw [unitFirst, ← hx, hd]

/-- The two cross terms in case (iv), and in case (v) after swapping the pair. -/
theorem normal_acceleration {x d w : V} (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst)
    (hd : ⟪socReflect x, d⟫ = 0) (hw : ∃ c : ℝ, 0 < c ∧ w = c • socReflect x) (q : V) :
    (-q.fst) • NormedSpace.normalize x.snd - (2 * w.fst) • unitFirst x.snd d.snd =
      (-q.fst) • NormedSpace.normalize x.snd - (2 * w.fst / x.fst) • d.snd -
        (2 * d.fst / x.fst) • w.snd := by
  have he : w.snd = (-w.fst) • NormedSpace.normalize x.snd := by
    obtain ⟨c, _, rfl⟩ := hw
    simp [socReflect, hx, mul_smul, NormedSpace.norm_smul_normalize]
  rw [angular_velocity n hx hp hd, he, smul_smul, ← div_eq_mul_inv, smul_sub,
    smul_smul, smul_smul]
  rw [show 2 * d.fst / x.fst * -w.fst = -(2 * w.fst / x.fst * d.fst) by ring,
    neg_smul (2 * w.fst / x.fst * d.fst)]
  abel

/-- Theorem 4.5, pp. 2997–2998. Cases (iv) and (v) use the three alternatives of
`socBoundarySecondCondition`: inward, tangent with zero partner, or moving normal. -/
theorem secondOrder_cases {x y d w : V} (hxy : (x, y) ∈ Ω)
    (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) (p q : V) :
    (p, q) ∈ secondOrderTangentSet Ω (x, y) (d, w) ↔
      (‖x.snd‖ < x.fst ∧ y = 0 ∧ q = 0) ∨
      (x = 0 ∧ ‖y.snd‖ < y.fst ∧ p = 0) ∨
      (0 < x.fst ∧ 0 < y.fst ∧ p ∈ frontier (secondOrderTangentSet K x d) ∧
        q ∈ frontier (secondOrderTangentSet K y w) ∧
        (x.fst * w.fst - y.fst * d.fst) • (unitFirst y.snd w.snd - unitFirst x.snd d.snd) -
          p.fst • y.snd - q.fst • x.snd = x.fst • q.snd + y.fst • p.snd) ∨
      (x.fst = ‖x.snd‖ ∧ 0 < x.fst ∧ y = 0 ∧ socBoundarySecondCondition x d w p q) ∨
      (x = 0 ∧ y.fst = ‖y.snd‖ ∧ 0 < y.fst ∧ socBoundarySecondCondition y w d q p) ∨
      (x = 0 ∧ y = 0 ∧ (p, q) ∈ posTangentConeAt Ω (d, w)) :=
  mem_secondOrderTangentSet_socComplementaritySet_cases hxy hdw p q

open scoped Pointwise

/-- Corollary 4.4 (p. 2997): each inner set equals the outer product, with
the same positive step sequence for every block. -/
theorem product_tangents {ι : Type*} [Fintype ι] {x d : ι → V × V}
    (hx : x ∈ Set.univ.pi fun _ => Ω)
    (hd : d ∈ posTangentConeAt (Set.univ.pi fun _ => Ω) x) :
    let S := Set.univ.pi fun _ : ι => Ω
    innerTangentConeAt S x = posTangentConeAt S x ∧
    posTangentConeAt S x = (Set.univ.pi fun i => posTangentConeAt Ω (x i)) ∧
    innerSecondOrderTangentSet S x d = secondOrderTangentSet S x d ∧
    secondOrderTangentSet S x d = Set.univ.pi fun i => secondOrderTangentSet Ω (x i) (d i) := by
  let E := fun _ : ι => EuclideanSpace ℝ (Fin n)
  obtain ⟨h₁, h₂⟩ := pi_socComplementaritySet_secondOrder_directionallyDifferentiable
    (E := E) hx hd
  exact ⟨h₁, posTangentConeAt_pi_socComplementaritySet (E := E) hx, h₂,
    secondOrderTangentSet_pi_socComplementaritySet (E := E) hx hd⟩

/-- Proposition 5.1: the regular tangent is the greatest translation
subspace of the contingent cone, not its linear span. -/
theorem regular_tangent {x y : V} (hxy : (x, y) ∈ Ω) :
    ∃ L : Submodule ℝ (V × V), clarkeTangentConeAt Ω (x, y) = (L : Set (V × V)) ∧
      IsGreatest {W : Submodule ℝ (V × V) |
        posTangentConeAt Ω (x, y) + (W : Set (V × V)) ⊆ posTangentConeAt Ω (x, y)} L :=
  ⟨socTangentLinealitySubmodule hxy, clarkeTangentConeAt_socComplementaritySet hxy,
    isGreatest_socTangentLinealitySubmodule hxy⟩

/-- Corollary 5.2 and Proposition 5.3 (pp. 3003–3004): tangency is unchanged at
either order when a regular tangent is added. -/
theorem add_regular_tangent {x y d w : V} (hxy : (x, y) ∈ Ω)
    (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) :
    posTangentConeAt Ω (x, y) + clarkeTangentConeAt Ω (x, y) = posTangentConeAt Ω (x, y) ∧
    secondOrderTangentSet Ω (x, y) (d, w) + clarkeTangentConeAt Ω (x, y) =
      secondOrderTangentSet Ω (x, y) (d, w) := by
  rw [complementaritySet_eq, clarkeTangentConeAt_socComplementaritySet hxy]
  exact ⟨posTangentConeAt_socComplementaritySet_add_lineality hxy,
    secondOrderTangentSet_socComplementaritySet_add_lineality hxy hdw⟩

end Optimlib.ChenYeZhangZhou2019

namespace Optimlib.ChenYeZhangZhou2019.Example51

noncomputable section

set_option autoImplicit false

/-! ### Example 5.1 (pp. 3009–3010)

The four decision variables have indices 0 to 3. In each SOC block, the scalar
coordinate comes first. We prove optimality directly from the primal constraints.
-/

local notation "X" => EuclideanSpace ℝ (Fin 4)
local notation "E" => WithLp 2 (ℝ × ℝ)
local notation "V" => WithLp 2 (ℝ × E)
local notation "W" => WithLp 2 (V × V)
local notation "Ω" => socComplementarityPairs E
local notation "pair" => (WithLp.toLp 2 : V × V → W)

def vec (a b c : ℝ) : V := WithLp.toLp 2 (a, WithLp.toLp 2 (b, c))

def f (x : X) : ℝ := -(x 1) ^ 2 + x 0 - x 3

/-- The two blocks `G` and `H` in the constraint `F x ∈ Ω`. -/
def F (x : X) : W :=
  pair (vec (x 0) (x 2 - x 0) (x 0 - x 1), vec (1 - x 1) (x 0) (x 0 - x 3))

def xStar : X := !₂[0, 0, 0, 1]

def multiplier : W := pair (vec (-1) 0 1, vec (-1) 0 (-1))

def direction (t : ℝ) : X := !₂[t, 0, t, t]

local notation "y" => vec 1 0 (-1)

theorem F_xStar : F xStar = pair (0, y) := by
  simp [F, xStar, vec]

private theorem boundary : (y).fst = ‖(y).snd‖ := by
  simp [vec]

private theorem feasible : (0, y) ∈ socComplementaritySet E :=
  ⟨(secondOrderCone E).zero_mem, (mem_secondOrderCone _).mpr boundary.ge, inner_zero_left _⟩

theorem objective_bound {x : X} (hx : F x ∈ Ω) : -1 ≤ f x := by
  have hG := (WithLp.norm_snd_le ℝ (F x).fst.snd).trans ((mem_secondOrderCone _).mp hx.1)
  have hH := (WithLp.norm_snd_le ℝ (F x).snd.snd).trans ((mem_secondOrderCone _).mp hx.2.1)
  simp [F, vec, Real.norm_eq_abs, abs_le] at hG hH
  have hx₂ : 0 ≤ x 1 := by linarith
  have hx₂' : x 1 ≤ 1 := by linarith
  unfold f
  nlinarith [mul_nonneg hx₂ (sub_nonneg.mpr hx₂')]

theorem optimal : xStar ∈ minimizers f (F ⁻¹' Ω) := by
  refine ⟨?_, fun x hx => ?_⟩
  · change F xStar ∈ Ω
    rw [F_xStar]
    exact feasible
  · simpa [show f xStar = -1 by simp [f, xStar]] using objective_bound hx

private def A : X →L[ℝ] W :=
  LinearMap.toContinuousLinearMap {
    toFun := fun d => pair (vec (d 0) (d 2 - d 0) (d 0 - d 1), vec (-d 1) (d 0) (d 0 - d 3))
    map_add' := by
      intro a b
      simp [vec, WithLp.ext_iff, Prod.ext_iff, add_sub_add_comm]
      exact add_comm _ _
    map_smul' := by
      intro a b
      simp [vec, WithLp.ext_iff, Prod.ext_iff, mul_sub] }

private theorem affine : F = fun x => A x + pair (0, vec 1 0 0) := by
  funext x
  simp [F, A, vec, WithLp.ext_iff, Prod.ext_iff]
  ring

private theorem smooth_F : ContDiffAt ℝ 2 F xStar := by
  rw [affine]
  exact A.contDiff.contDiffAt.add contDiffAt_const

private theorem smooth_f : ContDiffAt ℝ 2 f xStar := by
  unfold f
  fun_prop

theorem fderiv_F (d : X) : fderiv ℝ F xStar d =
    pair (vec (d 0) (d 2 - d 0) (d 0 - d 1), vec (-d 1) (d 0) (d 0 - d 3)) := by
  rw [affine, (A.hasFDerivAt.add_const _).fderiv]
  rfl

theorem fderiv_f (d : X) : fderiv ℝ f xStar d = d 0 - d 3 := by
  let P (i : Fin 4) : X →L[ℝ] ℝ := EuclideanSpace.proj i
  have h (i : Fin 4) : HasFDerivAt (fun x : X => x i) (P i) xStar := (P i).hasFDerivAt
  have hf : HasFDerivAt f _ xStar := (((h 1).pow 2).neg.add (h 0)).sub (h 3)
  rw [hf.fderiv]
  simp [xStar, P]

private theorem pos : 0 < (y).fst := zero_lt_one

private theorem reflected (w : V) : ⟪socReflect y, w⟫ = w.fst + w.snd.snd := by
  simp [socReflect, vec, WithLp.prod_inner_apply]

/-- Equation (40): the tangent has two branches, including the zero left block. -/
theorem tangent_iff (d w : V) : pair (d, w) ∈ posTangentConeAt Ω (F xStar) ↔
    (0 ≤ w.fst + w.snd.snd ∧ d = 0) ∨
    (w.fst + w.snd.snd = 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ d = vec t 0 t) := by
  have ray (t : ℝ) : t • socReflect y = vec t 0 t := by
    simp [vec, socReflect, WithLp.ext_iff]
  rw [F_xStar, mem_posTangentConeAt_socComplementarityPairs_iff feasible,
    mem_posTangentConeAt_socComplementaritySet_right boundary pos,
    mem_posTangentConeAt_soc_boundary boundary pos, reflected]
  simp only [ray]

theorem lineality_iff (d w : V) :
    (d, w) ∈ socTangentLineality (F xStar).fst (F xStar).snd ↔
      d = 0 ∧ w.fst + w.snd.snd = 0 := by
  rw [F_xStar, WithLp.toLp_fst, WithLp.toLp_snd, mem_socTangentLineality_right boundary pos,
    reflected]

/-- The explicit decomposition into the derivative range and lineality in (32). -/
theorem nondegenerate : socNondegenerate F xStar := by
  intro z
  let a := z.fst.fst - z.fst.snd.snd
  let b := a + z.snd.fst
  refine ⟨!₂[z.fst.fst, a, z.fst.fst + z.fst.snd.fst, z.fst.snd.snd - z.snd.fst - z.snd.snd.snd],
    pair (0, vec b (z.snd.snd.fst - z.fst.fst) (-b)), ?_, ?_⟩
  · exact (lineality_iff _ _).mpr ⟨rfl, add_neg_cancel _⟩
  · rw [fderiv_F]
    simp [a, b, vec, WithLp.ext_iff, Prod.ext_iff]
    ring_nf
    simp

private theorem normal : multiplier ∈ regularNormalConeAt Ω (F xStar) := by
  rw [F_xStar, multiplier, mem_regularNormalConeAt_socComplementarityPairs_right boundary pos]
  refine ⟨⟨1, zero_le_one, ?_⟩, ?_⟩
  · simp [vec, socReflect, WithLp.ext_iff]
  · rw [real_inner_comm, reflected]
    simp [vec]

private theorem stationary :
    multiplier ∈ normalMultiplierSet f (fderiv ℝ F xStar) xStar (regularNormalConeAt Ω (F xStar)) := by
  refine ⟨normal, fun d => ?_⟩
  rw [fderiv_f, fderiv_F]
  simp [multiplier, vec, WithLp.prod_inner_apply]
  ring

/-- Theorem 5.4 identifies the same singleton for all three multiplier sets. -/
theorem multipliers :
    normalMultiplierSet f (fderiv ℝ F xStar) xStar (regularNormalConeAt Ω (F xStar)) = {multiplier} ∧
    normalMultiplierSet f (fderiv ℝ F xStar) xStar (limitingNormalConeAt Ω (F xStar)) = {multiplier} ∧
    normalMultiplierSet f (fderiv ℝ F xStar) xStar (clarkeNormalConeAt Ω (F xStar)) = {multiplier} := by
  obtain ⟨w, hr, hl, hc, _⟩ := socMPCC_secondOrder (F := F) (x := xStar) optimal.1
    smooth_f smooth_F optimal.2.isLocalMinOn nondegenerate
  have hw : multiplier = w := Set.mem_singleton_iff.mp (hr ▸ stationary)
  exact hw.symm ▸ ⟨hr, hl, hc⟩

/-- Exactly the ray `(t,0,t,t)` with `t ≥ 0`. -/
theorem critical_iff (d : X) : d ∈ preimageCriticalCone f F Ω xStar ↔
    ∃ t : ℝ, 0 ≤ t ∧ d = direction t := by
  simp [preimageCriticalCone, fderiv_f, fderiv_F, tangent_iff, vec]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨d 0, ?_, ?_⟩
    · rcases h' with h' | h' <;> linarith
    · ext i
      fin_cases i <;> simp [direction] <;> rcases h' with h' | h' <;> linarith
  · rintro ⟨t, ht, rfl⟩
    simp [direction, ht]

private theorem lagrangian (x : X) : preimageLagrangian f F multiplier x = -(x 1) ^ 2 - 1 := by
  simp [preimageLagrangian, f, F, multiplier, vec, WithLp.prod_inner_apply]
  ring

/-- Equation (41): the Lagrangian is constant along every critical line. -/
theorem hessian_zero {d : X} (hd : d ∈ preimageCriticalCone f F Ω xStar) :
    directionalSecond (preimageLagrangian f F multiplier) xStar d = 0 := by
  have hs : ContDiffAt ℝ 2 (preimageLagrangian f F multiplier) xStar :=
    smooth_f.add (contDiffAt_const.inner ℝ smooth_F)
  obtain ⟨t, _, rfl⟩ := (critical_iff d).mp hd
  rw [← iteratedDeriv_two_line hs]
  simp [lagrangian, direction, xStar, iteratedDeriv_const]

theorem fderiv_F_direction (t : ℝ) : fderiv ℝ F xStar (direction t) =
    pair (vec t 0 t, vec 0 t 0) := by
  simp [fderiv_F, direction]

/-- Proposition 5.5: the right boundary contributes `−t²`, also for `t = 0`. -/
theorem support {t : ℝ} (ht : 0 ≤ t) :
    supportFunction (secondOrderTangentSet Ω (F xStar) (fderiv ℝ F xStar (direction t)))
      multiplier = ↑(-(t ^ 2)) := by
  have hd := ((critical_iff (direction t)).mpr ⟨t, ht, rfl⟩).2
  have hn := normal
  rw [fderiv_F_direction, F_xStar, mem_posTangentConeAt_socComplementarityPairs_iff feasible] at hd
  rw [multiplier, F_xStar] at hn
  have hw : ⟪socReflect y, vec 0 t 0⟫ = 0 := by rw [reflected]; simp [vec]
  have ho : ⟪vec (-1) 0 1, vec t 0 t⟫ + ⟪vec (-1) 0 (-1), vec 0 t 0⟫ = 0 := by
    simp [vec, WithLp.prod_inner_apply]
  rw [F_xStar, fderiv_F_direction]
  change socSecondSupport 0 y (vec t 0 t) (vec 0 t 0) (vec (-1) 0 1) (vec (-1) 0 (-1)) = _
  rw [socSecondSupport_right boundary pos hw hd hn ho]
  simp [vec, WithLp.prod_inner_apply]

/-- The Hessian term minus the support of the second-order tangent set. -/
def corrected (d : X) : EReal :=
  ↑(directionalSecond (preimageLagrangian f F multiplier) xStar d) -
    supportFunction (secondOrderTangentSet Ω (F xStar) (fderiv ℝ F xStar d)) multiplier

/-- Equation (42) on the entire critical ray. -/
theorem corrected_eq {t : ℝ} (ht : 0 ≤ t) : corrected (direction t) = ↑(t ^ 2) := by
  have hd := (critical_iff (direction t)).mpr ⟨t, ht, rfl⟩
  rw [corrected, hessian_zero hd, support ht, ← EReal.coe_sub]
  simp

theorem corrected_pos {t : ℝ} (ht : 0 < t) : 0 < corrected (direction t) := by
  rw [corrected_eq ht.le, EReal.coe_pos]
  exact sq_pos_of_pos ht

/-- Strict positivity away from zero is a calculation for this example,
not a general sufficient condition for optimality. -/
theorem corrected_pos_of_ne_zero {d : X} (hd : d ∈ preimageCriticalCone f F Ω xStar)
    (hne : d ≠ 0) : 0 < corrected d := by
  obtain ⟨t, ht, rfl⟩ := (critical_iff d).mp hd
  refine corrected_pos (ht.lt_of_ne fun h => hne ?_)
  subst t
  ext i
  fin_cases i <;> simp [direction]

end

end Optimlib.ChenYeZhangZhou2019.Example51

#print axioms Optimlib.ChenYeZhangZhou2019.mem_complementaritySet_iff
