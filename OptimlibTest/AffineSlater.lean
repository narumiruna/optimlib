/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.AffineSlater

local notation "Rows" => EuclideanSpace ℝ
local notation "NoRows" => EuclideanSpace ℝ Empty

private theorem intrinsic_of_affine {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (S : AffineSubspace ℝ X) {x : X} (hx : x ∈ S) : x ∈ intrinsicInterior ℝ (S : Set X) := by
  apply mem_intrinsicInterior.mpr
  refine ⟨⟨x, subset_affineSpan ℝ _ hx⟩, ?_, rfl⟩
  have hall : (Subtype.val ⁻¹' (S : Set X) : Set (affineSpan ℝ (S : Set X))) = univ := by
    apply eq_univ_of_forall
    intro y
    exact (affineSpan_le.mpr (Set.Subset.refl (S : Set X)) : affineSpan ℝ (S : Set X) ≤ S)
      y.property
  rw [hall, interior_univ]
  exact mem_univ _

/-- Translate the line `y = 1` to its direction space and lift back. -/
theorem line_coordinates :
    let D := {p : Rows (Fin 2) | p 1 = 1}
    let z : Rows (Fin 2) := !₂[0, 1]
    z ∈ intrinsicInterior ℝ D ∧
      0 ∈ interior ((fun w : (affineSpan ℝ D).direction => w.val + z) ⁻¹' D) ∧
      ∀ x ∈ D, ∃ w : (affineSpan ℝ D).direction, w.val + z = x := by
  intro D z
  let S : AffineSubspace ℝ (Rows (Fin 2)) :=
    { carrier := D
      smul_vsub_vadd_mem' := by
        intro r x y p hx hy hp
        change (r • (x - y) + p) 1 = 1
        change x 1 = 1 at hx
        change y 1 = 1 at hy
        change p 1 = 1 at hp
        simp [hx, hy, hp] }
  have hz : z ∈ D := rfl
  have ha : z ∈ affineSpan ℝ D := subset_affineSpan ℝ D hz
  refine ⟨intrinsic_of_affine S hz, ?_, fun x hx => ?_⟩
  · have h : (fun w : (affineSpan ℝ D).direction => w.val + z) ⁻¹' D = univ := by
      apply eq_univ_of_forall
      intro w
      exact (affineSpan_le.mpr (Set.Subset.refl D) : affineSpan ℝ D ≤ S)
        (AffineSubspace.vadd_mem_of_mem_direction w.property ha)
    rw [h, interior_univ]
    exact mem_univ _
  · exact ⟨⟨x - z, AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D hx) ha⟩,
      sub_add_cancel _ _⟩

/-- Two identical equality rows fix `x = 1`. There are no inequality rows and
no ambient interior. The valid inequality `-x ≤ -1` requires negative weight. -/
theorem repeated_rows :
    let A := ContinuousLinearMap.toSpanSingleton ℝ (!₂[1, 1] : Rows (Fin 2))
    let b : Rows (Fin 2) := !₂[1, 1]
    let B : ℝ →L[ℝ] NoRows := 0
    interior (Mixed.polyhedron B 0 A b) = ∅ ∧
      ∃ ν, A.adjoint ν = -1 ∧ ⟪ν, b⟫ ≤ -1 := by
  intro A b B
  have hP : Mixed.polyhedron B 0 A b = {1} := by
    ext x
    constructor
    · intro hx
      have h := congrArg (fun v : Rows (Fin 2) => v 0) hx.2
      simpa [A, b, ContinuousLinearMap.toSpanSingleton_apply] using h
    · rintro rfl
      exact ⟨le_rfl, one_smul ℝ _⟩
  refine ⟨by rw [hP, interior_singleton], ?_⟩
  have h : ∀ x ∈ Mixed.polyhedron B 0 A b, ⟪(-1 : ℝ), x⟫ ≤ -1 := by
    rw [hP]
    simp
  obtain ⟨μ, ν, _, he, hi⟩ := Mixed.affine_farkas (by rw [hP]; exact singleton_nonempty _) h
  exact ⟨ν, by simpa [B] using he, by simpa using hi⟩

/-- Empty inequality and equality index types still give a certificate. -/
theorem empty_rows :
    let A : ℝ →L[ℝ] NoRows := 0
    ∃ μ ν, 0 ≤ μ ∧ A.adjoint μ + A.adjoint ν = 0 ∧ ⟪μ, (0 : NoRows)⟫ + ⟪ν, (0 : NoRows)⟫ ≤ 1 := by
  intro A
  exact Mixed.affine_farkas (B := A) (A := A) (d := 0) (b := 0) ⟨0, le_rfl, rfl⟩
    (fun x _ => by simp)

/-- With no affine rows and no domain restriction, the old feasible set,
Lagrangian and dual function agree for arbitrary nonlinear constraints. -/
theorem old_lagrangian {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype ι] (f : X → ℝ) (g : ι → X → ℝ) (l : Rows ι) :
    let G := fun x => (WithLp.toLp 2 fun i => g i x : Rows ι)
    let A : X →L[ℝ] NoRows := 0
    Mixed.feasibleSet univ g A 0 A 0 = lagrangeFeasible (nonnegOrthant ι) G ∧
      (∀ x, Mixed.lagrangian f g A 0 A 0 l 0 0 x = lagrangian f G x l) ∧
      Mixed.dualFunction univ f g A 0 A 0 l 0 0 = lagrangeDualFunction f G l := by
  intro G A
  have h (x : X) : Mixed.lagrangian f g A 0 A 0 l 0 0 x = lagrangian f G x l := by
    simp [Mixed.lagrangian, lagrangian, G, PiLp.inner_apply]
  refine ⟨?_, h, congrArg (fun F => optimalValue F univ) (funext h)⟩
  ext x
  simp [Mixed.feasibleSet, Mixed.polyhedron, A, lagrangeFeasible, G]

private noncomputable def scalar (t : ℝ) : Rows Unit := WithLp.toLp 2 fun _ => t

private noncomputable def row : ℝ →L[ℝ] Rows Unit :=
  ContinuousLinearMap.toSpanSingleton ℝ (scalar 1)

private theorem row_apply (x : ℝ) : row x = scalar x := by
  ext i
  simp [row, scalar, ContinuousLinearMap.toSpanSingleton_apply]

private theorem scalar_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ scalar x := fun _ => hx

/-- Minimize `3x` with threshold `1 - x ≤ 0`, affine row `-x ≤ -1` and `x = 1`.
The multipliers `(1,1,-1)` give the three perturbation signs. -/
theorem threshold_support (u w v : ℝ) :
    ((3 - u - w + v : ℝ) : EReal) ≤
      optimalValue (fun x : ℝ => 3 * x) {x | -x ≤ -1 + w ∧ x = 1 + v ∧ 1 - x ≤ u} := by
  let f := fun x : ℝ => 3 * x
  let g := fun _ : Unit => fun x : ℝ => 1 - x
  have hq : Mixed.dualFunction univ f g (-row) (scalar (-1)) row (scalar 1)
      (scalar 1) (scalar 1) (scalar (-1)) = ((3 : ℝ) : EReal) := by
    have hL (x : ℝ) : Mixed.lagrangian f g (-row) (scalar (-1)) row (scalar 1)
        (scalar 1) (scalar 1) (scalar (-1)) x = 3 := by
      simp [Mixed.lagrangian, row_apply, scalar, PiLp.inner_apply, f, g]
      ring
    exact le_antisymm ((optimalValue_le _ (mem_univ 0)).trans (EReal.coe_le_coe (hL _).le))
      (le_optimalValue_iff.mpr fun x _ => EReal.coe_le_coe (hL x).ge)
  have h := Mixed.rhs_support (scalar_nonneg zero_le_one) (scalar_nonneg zero_le_one)
    hq (scalar u) (scalar w) (scalar v)
  have he : {x | x ∈ univ ∧ x ∈ Mixed.polyhedron (-row) (scalar (-1) + scalar w)
      row (scalar 1 + scalar v) ∧ ∀ i, g i x ≤ scalar u i} =
      {x | -x ≤ -1 + w ∧ x = 1 + v ∧ 1 - x ≤ u} := by
    ext x
    constructor
    · rintro ⟨_, ⟨hi, he⟩, hg⟩
      rw [show (-row) x = -(row x) from rfl, row_apply] at hi
      rw [row_apply] at he
      exact ⟨hi (), congrArg (fun y : Rows Unit => y ()) he, hg ()⟩
    · rintro ⟨hi, he, hg⟩
      refine ⟨mem_univ _, ⟨?_, ?_⟩, fun _ => hg⟩
      · rw [show (-row) x = -(row x) from rfl, row_apply]
        exact fun _ => hi
      · rw [row_apply]
        exact PiLp.ext fun _ => he
  rw [he] at h
  simpa [scalar, PiLp.inner_apply, f] using h

/-- Along compatible shifts the support is sharp, whereas a tighter threshold
with unchanged equality makes the perturbed value infinite. -/
theorem threshold_shifts (t : ℝ) :
    optimalValue (fun x : ℝ => 3 * x)
      {x | -x ≤ -1 + (-t) ∧ x = 1 + t ∧ 1 - x ≤ -t} = ((3 * (1 + t) : ℝ) : EReal) ∧
    optimalValue (fun x : ℝ => 3 * x)
      {x | -x ≤ -1 + 0 ∧ x = 1 + 0 ∧ 1 - x ≤ -1} = ⊤ := by
  constructor
  · refine le_antisymm (optimalValue_le _ (x := 1 + t) ⟨by linarith, rfl, by linarith⟩) ?_
    rw [show 3 * (1 + t) = 3 - -t - -t + t by ring]
    exact threshold_support (-t) (-t) t
  · rw [show {x : ℝ | -x ≤ -1 + 0 ∧ x = 1 + 0 ∧ 1 - x ≤ -1} = ∅ by
          apply eq_empty_of_forall_notMem
          rintro x ⟨_, he, hi⟩
          linarith, optimalValue_empty]

/-- At zero `x² < 1` but `-x ≤ 0` is tight. Minimizing `-x` requires a
strictly positive nonlinear multiplier even though an affine row is present. -/
theorem active_nonlinear :
    let f := fun x : ℝ => -x
    let g := fun _ : Unit => fun x : ℝ => x ^ 2 - 1
    let A : ℝ →L[ℝ] NoRows := 0
    ∃ l μ ν, 0 < l () ∧ 0 ≤ μ ∧
      Mixed.dualFunction univ f g (-row) 0 A 0 l μ ν = ((-1 : ℝ) : EReal) := by
  intro f g A
  have hf : ConvexOn ℝ univ f := (concaveOn_id convex_univ).neg
  have hg : ∀ i, ConvexOn ℝ univ (g i) := fun _ =>
    (Even.convexOn_pow even_two).sub (concaveOn_const 1 convex_univ)
  have hp : optimalValue f (Mixed.feasibleSet univ g (-row) 0 A 0) = ((-1 : ℝ) : EReal) := by
    refine le_antisymm (optimalValue_le _ (x := 1) ?_) (le_optimalValue_iff.mpr ?_)
    · refine ⟨mem_univ _, ⟨?_, rfl⟩, fun _ => by norm_num [g]⟩
      change -(row 1) ≤ 0
      rw [row_apply]
      exact neg_nonpos.mpr (scalar_nonneg zero_le_one)
    · intro x hx
      have hi : x ^ 2 - 1 ≤ 0 := hx.2.2 ()
      exact EReal.coe_le_coe (neg_le_neg (by nlinarith))
  obtain ⟨_, l, μ, ν, hl, hμ, hq⟩ := Mixed.strong_duality hf hg
    ⟨0, interior_subset_intrinsicInterior (by simp), ⟨by rw [map_zero], map_zero A⟩,
      fun _ => by norm_num [g]⟩ hp
  refine ⟨l, μ, ν, lt_of_le_of_ne (hl ()) ?_, hμ, hq⟩
  intro he
  have h : -1 ≤ Mixed.lagrangian f g (-row) 0 A 0 l μ ν 2 :=
    EReal.coe_le_coe_iff.mp (hq.ge.trans (optimalValue_le _ (mem_univ 2)))
  have he' : l () = 0 := he.symm
  have hμ' : 0 ≤ μ () := hμ ()
  simp [Mixed.lagrangian, f, he', A, row_apply, scalar, PiLp.inner_apply] at h
  linarith

private noncomputable def opposite : Rows (Fin 3) →L[ℝ] Rows (Fin 2) :=
  (ContinuousLinearMap.toSpanSingleton ℝ (!₂[1, -1] : Rows (Fin 2))).comp
    (EuclideanSpace.proj 0)

private theorem opposite_apply (x : Rows (Fin 3)) : opposite x = !₂[x 0, -x 0] := by
  change x 0 • (!₂[1, -1] : Rows (Fin 2)) = _
  ext i
  fin_cases i <;> simp

/-- On `z = 0`, the rows `x ≤ 0` and `-x ≤ 0` can never both be strict.
The infimum of `exp y` is not attained; with no nonlinear rows, the dual
nevertheless has a maximizer of value zero. -/
theorem plane_exp :
    let D := {x : Rows (Fin 3) | x 2 = 0}
    let f := fun x : Rows (Fin 3) => Real.exp (x 1)
    let g := fun _ : Empty => fun _ : Rows (Fin 3) => (0 : ℝ)
    let A : Rows (Fin 3) →L[ℝ] NoRows := 0
    let S := Mixed.feasibleSet D g opposite 0 A 0
    (¬ ∃ x ∈ D, ∀ i, opposite x i < 0) ∧ optimalValue f S = 0 ∧ minimizers f S = ∅ ∧
      Mixed.dualValue D f g opposite 0 A 0 = 0 ∧
      ∃ l μ ν, 0 ≤ l ∧ 0 ≤ μ ∧ Mixed.dualFunction D f g opposite 0 A 0 l μ ν = 0 := by
  intro D f g A S
  have hfeas (t : ℝ) : !₂[0, t, 0] ∈ S := by
    refine ⟨rfl, ⟨?_, rfl⟩, fun i => i.elim⟩
    rw [opposite_apply]
    intro j
    fin_cases j <;> simp
  have hp : optimalValue f S = ((0 : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_optimalValue_iff.mpr fun x _ => EReal.coe_le_coe (Real.exp_pos _).le)
    by_contra! h
    obtain ⟨r, hr, hu⟩ := EReal.exists_between_coe_real h
    apply hu.not_ge
    simpa [f, Real.exp_log (EReal.coe_lt_coe_iff.mp hr)] using
      optimalValue_le f (hfeas (Real.log r))
  let H := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).ker
  have hf : ConvexOn ℝ D f :=
    (convexOn_exp.comp_linearMap (EuclideanSpace.proj (1 : Fin 3)).toLinearMap).subset
      (fun _ _ => mem_univ _) H.convex
  have hz : (0 : Rows (Fin 3)) ∈ intrinsicInterior ℝ D :=
    intrinsic_of_affine H.toAffineSubspace (H.zero_mem)
  obtain ⟨hd, hm⟩ := Mixed.strong_duality hf (g := g) (fun i => i.elim)
    ⟨0, hz, ⟨by rw [map_zero], map_zero A⟩, fun i => i.elim⟩ hp
  rw [EReal.coe_zero] at hp hd hm
  refine ⟨?_, hp, eq_empty_of_forall_notMem fun x hx => ?_, hd, hm⟩
  · rintro ⟨x, _, h⟩
    rw [opposite_apply] at h
    have h₀ : x 0 < 0 := h 0
    have h₁ : -x 0 < 0 := h 1
    linarith
  · exact (EReal.coe_pos.mpr (Real.exp_pos (x 1))).ne
      (hp.symm.trans (mem_minimizers_iff_optimalValue.mp hx).2)

private theorem convex_neg_sqrt : ConvexOn ℝ (Ici 0) (fun x => -Real.sqrt x) := by
  suffices ConcaveOn ℝ (Ici 0) Real.sqrt from this.neg
  refine ⟨convex_Ici _, fun x hx y hy r s hr hs hrs => ?_⟩
  have hc : ConvexOn ℝ univ (fun x : ℝ => x ^ 2) := Even.convexOn_pow even_two
  have h := hc.2 (mem_univ (Real.sqrt x)) (mem_univ (Real.sqrt y)) hr hs hrs
  dsimp only at h
  rw [Real.sq_sqrt hx, Real.sq_sqrt hy] at h
  exact Real.le_sqrt_of_sq_le h

/-- Given any finite nonnegative penalty, there are arbitrarily small
positive `x` with `-√x + m x < 0`. -/
theorem sqrt_escape (m : ℝ) (hm : 0 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Ioo 0 ε, -Real.sqrt x + m * x < 0 := by
  have hp : 0 < m + 1 := by linarith
  obtain ⟨t, ht, he⟩ := exists_between (lt_min (Real.sqrt_pos.mpr hε) (inv_pos.mpr hp))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp he
  have hmt : m * t < 1 := by
    rw [← one_div, lt_div_iff₀ hp] at h₂
    nlinarith
  refine ⟨t ^ 2, ⟨pow_pos ht _, (Real.lt_sqrt ht.le).mp h₁⟩, ?_⟩
  rw [Real.sqrt_sq ht.le]
  nlinarith [mul_lt_mul_of_pos_right hmt ht]

/-- Without a common relative-interior point even a convex objective and
one affine inequality need not give a multiplier attaining the primal value. -/
theorem sqrt_no_multiplier :
    let D := Ici (0 : ℝ)
    let f := fun x : ℝ => -Real.sqrt x
    let A : ℝ →L[ℝ] NoRows := 0
    let g := fun _ : Empty => fun _ : ℝ => (0 : ℝ)
    ConvexOn ℝ D f ∧ optimalValue f (Mixed.feasibleSet D g row 0 A 0) = 0 ∧
      (¬ ∃ x ∈ intrinsicInterior ℝ D, x ∈ Mixed.polyhedron row 0 A 0) ∧
      ∀ l μ ν, 0 ≤ μ → Mixed.dualFunction D f g row 0 A 0 l μ ν < 0 := by
  intro D f A g
  have hP : Mixed.feasibleSet D g row 0 A 0 = {0} := by
    ext x
    constructor
    · intro hx
      have hi := hx.2.1.1
      rw [row_apply] at hi
      exact le_antisymm (hi ()) hx.1
    · rintro rfl
      exact ⟨mem_Ici.mpr le_rfl, ⟨by rw [map_zero], map_zero A⟩, fun i => i.elim⟩
  have hp : optimalValue f (Mixed.feasibleSet D g row 0 A 0) = 0 := by
    simp [hP, optimalValue, f]
  have hn (l : NoRows) (μ : Rows Unit) (ν : NoRows) (hμ : 0 ≤ μ) :
      Mixed.dualFunction D f g row 0 A 0 l μ ν < 0 := by
    obtain ⟨x, hx, ht⟩ := sqrt_escape (μ ()) (hμ ()) zero_lt_one
    refine (optimalValue_le _ (show x ∈ D from hx.1.le)).trans_lt (EReal.coe_neg'.mpr ?_)
    simpa [Mixed.lagrangian, A, f, row_apply, scalar, PiLp.inner_apply, mul_comm] using ht
  refine ⟨convex_neg_sqrt, hp, ?_, hn⟩
  rintro ⟨x, hx, hP⟩
  have h := Mixed.strong_duality convex_neg_sqrt (g := g) (fun i => i.elim)
    ⟨x, hx, hP, fun i => i.elim⟩ (p := 0) (hp.trans EReal.coe_zero.symm)
  obtain ⟨_, l, μ, ν, _, hμ, he⟩ := h
  exact (hn l μ ν hμ).ne (he.trans EReal.coe_zero)

end Optimlib.Examples.AffineSlater

#check intrinsicInterior
#print axioms Optimlib.Mixed.polyhedron
#print axioms Optimlib.Mixed.convex_polyhedron
#print axioms Optimlib.Mixed.affine_farkas
#print axioms Optimlib.Mixed.exists_affine_multipliers
#print axioms Optimlib.Mixed.feasibleSet
#print axioms Optimlib.Mixed.lagrangian
#print axioms Optimlib.Mixed.dualFunction
#print axioms Optimlib.Mixed.dualValue
#print axioms Optimlib.Mixed.dualFunction_le_optimalValue
#print axioms Optimlib.Mixed.weak_duality
#print axioms Optimlib.Mixed.rhs_support
#print axioms Optimlib.Mixed.exists_multipliers
#print axioms Optimlib.Mixed.strong_duality
#print axioms Optimlib.Examples.AffineSlater.line_coordinates
#print axioms Optimlib.Examples.AffineSlater.repeated_rows
#print axioms Optimlib.Examples.AffineSlater.empty_rows
#print axioms Optimlib.Examples.AffineSlater.old_lagrangian
#print axioms Optimlib.Examples.AffineSlater.threshold_support
#print axioms Optimlib.Examples.AffineSlater.threshold_shifts
#print axioms Optimlib.Examples.AffineSlater.active_nonlinear
#print axioms Optimlib.Examples.AffineSlater.plane_exp
#print axioms Optimlib.Examples.AffineSlater.sqrt_escape
#print axioms Optimlib.Examples.AffineSlater.sqrt_no_multiplier
