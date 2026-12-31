import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.PiecewiseLinearQuadratic

theorem abs_plq : IsPiecewiseLinearQuadratic (fun x : ℝ => ↑|x|) :=
  isPolyhedralFunction_abs.isPiecewiseLinearQuadratic (isProperFunction_coe _)

theorem interval_graph :
    IsFiniteUnionOfPolyhedra (setValuedGraph (convexSubdiff
      (convexIndicator (Icc (-1 : ℝ) 1)))) :=
  (isPolyhedralFunction_convexIndicator_Icc_neg_one_one.isPiecewiseLinearQuadratic
    (isProperFunction_convexIndicator_iff.mpr ⟨0, by norm_num⟩)).convexSubdiff_graph

noncomputable def kink (x : ℝ) : EReal := ↑(x ^ 2 + (max x 0) ^ 2 + |x|)

noncomputable def kinkPiece (i : Bool) : PLQPiece kink where
  cell := if i then Ici 0 else Iic 0
  polyhedral := by
    cases i
    · exact IsPolyhedralSet.halfSpace (.id ℝ ℝ) 0
    · convert IsPolyhedralSet.halfSpace (-ContinuousLinearMap.id ℝ ℝ) 0 using 1
      ext x
      exact (neg_nonpos (a := x)).symm
  A := (if i then (4 : ℝ) else 2) • ContinuousLinearMap.id ℝ ℝ
  b := if i then -1 else 1
  c := 0
  symmetric := by
    intro x y
    let a : ℝ := if i then 4 else 2
    change ⟪a • x, y⟫ = ⟪x, a • y⟫
    rw [real_inner_smul_left, real_inner_smul_right]
  formula := by
    intro x hx
    unfold kink
    rw [EReal.coe_eq_coe_iff]
    cases i
    · change x ≤ 0 at hx
      simp [quadraticObjective, max_eq_right hx, abs_of_nonpos hx]
      ring
    · change 0 ≤ x at hx
      simp [quadraticObjective, max_eq_left hx, abs_of_nonneg hx]
      ring

theorem kink_cover : effectiveDomain kink = ⋃ i, (kinkPiece i).cell := by
  ext x
  rw [mem_iUnion, Bool.exists_bool]
  exact iff_of_true (EReal.coe_ne_top _) (le_total x 0)

theorem kink_plq : IsPiecewiseLinearQuadratic kink := by
  have hp : ConvexOn ℝ univ (fun x : ℝ => max x 0) :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  have ha : ConvexOn ℝ univ (fun x : ℝ => |x|) := convexOn_norm convex_univ
  have hq : ConvexOn ℝ univ (fun x : ℝ => x ^ 2) := even_two.convexOn_pow
  exact ⟨isProperFunction_coe _, convex_realEpigraph_coe_iff.mpr
    ((hq.add (hp.pow (fun _ _ => le_max_right _ _) 2)).add ha),
    Bool, inferInstance, kinkPiece, kink_cover⟩

theorem kink_graph :
    IsFiniteUnionOfPolyhedra (setValuedGraph (convexSubdiff kink)) ∧
      LowerSemicontinuous kink ∧ ¬ IsPolyhedralFunction kink := by
  refine ⟨kink_plq.convexSubdiff_graph, kink_plq.lsc, fun hp => ?_⟩
  obtain ⟨C, _, _, ι, _, _, a, b, h, hout⟩ :=
    (isPolyhedralFunction_iff_affine_max kink_plq.proper).mp hp
  have repr (x : ℝ) : x ^ 2 + (max x 0) ^ 2 + |x| = ⨆ i, a i x + b i :=
    EReal.coe_eq_coe_iff.mp (h x (by_contra fun hx => EReal.coe_ne_top _ (hout x hx)))
  let M := ⨆ i, a i 1
  let z := |M| + 1
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => a i z + b i)
  rw [← repr] at hi
  have hb := le_ciSup (Finite.bddAbove_range fun j => a j 0 + b j) i
  rw [← repr] at hb
  norm_num at hb
  have ha : a i 1 < z := lt_of_le_of_lt
    (le_ciSup (Finite.bddAbove_range fun j => a j 1) i)
    (lt_of_le_of_lt (le_abs_self M) (lt_add_one _))
  have he : a i z = z * a i 1 := by simpa using map_smul (a i) z (1 : ℝ)
  rw [he, max_eq_left hz.le, abs_of_pos hz] at hi
  nlinarith only [hi, hb, hz, mul_lt_mul_of_pos_left ha hz, sq_nonneg z]

theorem shared_boundary : convexSubdiff kink 0 = Icc (-1) 1 := by
  ext u
  rw [mem_convexSubdiff_iff_of_plq_cover kink_plq.proper kink_plq.convex kinkPiece kink_cover]
  simp [kinkPiece, Bool.forall_bool, mem_convexSubdiff_convexIndicator_iff,
    mem_effectiveDomain, kink]
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨by linarith [hl (-1) (by norm_num)], by linarith [hr 1 (by norm_num)]⟩
  · rintro ⟨hl, hr⟩
    exact ⟨fun _ hy => mul_nonpos_of_nonpos_of_nonneg hy (by linarith),
      fun _ hy => mul_nonpos_of_nonneg_of_nonpos hy (by linarith)⟩

theorem one_cell_insufficient :
    2 - ((kinkPiece false).A 0 - (kinkPiece false).b) ∈
      convexSubdiff (convexIndicator (kinkPiece false).cell) 0 ∧
      2 ∉ convexSubdiff kink 0 ∧ 0 ∈ convexSubdiff kink 0 := by
  rw [shared_boundary, mem_convexSubdiff_convexIndicator_iff]
  norm_num [kinkPiece]
  intro y hy
  linarith

local notation "Plane" => WithLp 2 (ℝ × ℝ)

noncomputable def axis (p : Plane) : EReal :=
  if p.snd = 0 then ↑(quadraticObjective (.id ℝ Plane) 0 p) else ⊤

noncomputable def reflection : Plane →L[ℝ] Plane :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ ℝ ℝ).prod (-WithLp.sndL 2 ℝ ℝ ℝ))

noncomputable def axisPiece : PLQPiece axis where
  cell := {p | p.snd = 0}
  polyhedral := IsPolyhedralSet.eq (WithLp.sndL 2 ℝ ℝ ℝ) 0
  A := reflection
  b := 0
  c := 0
  symmetric := by
    rintro ⟨⟨x, y⟩⟩ ⟨⟨u, v⟩⟩
    change ⟪WithLp.toLp 2 (x, -y), WithLp.toLp 2 (u, v)⟫ =
      ⟪WithLp.toLp 2 (x, y), WithLp.toLp 2 (u, -v)⟫
    simp [WithLp.prod_inner_apply]
  formula := by
    rintro ⟨⟨x, y⟩⟩ hy
    change y = 0 at hy
    subst y
    have he : reflection (WithLp.toLp 2 (x, 0)) = WithLp.toLp 2 (x, 0) := by
      change WithLp.toLp 2 (x, -(0 : ℝ)) = _
      rw [neg_zero]
    simp [axis, quadraticObjective, he]

theorem axis_domain : effectiveDomain axis = axisPiece.cell := by
  ext p
  by_cases h : p.snd = 0 <;> simp [mem_effectiveDomain, axis, axisPiece, h]

theorem axis_plq : IsPiecewiseLinearQuadratic axis := by
  have hp : IsProperFunction axis := by
    refine ⟨fun p => ?_, 0, by rw [axis_domain]; exact rfl⟩
    unfold axis
    split <;> simp
  refine ⟨hp, ?_, Unit, inferInstance, fun _ => axisPiece, by rw [axis_domain, iUnion_const]⟩
  rw [convex_realEpigraph_iff_on_domain hp, axis_domain]
  have hc := convexOn_quadraticObjective (Q := ContinuousLinearMap.id ℝ Plane)
    (fun _ => real_inner_self_nonneg) 0
  refine (hc.subset (subset_univ _) axisPiece.polyhedral.convex).congr fun x hx => ?_
  change x.snd = 0 at hx
  simp [axis, hx]

theorem axis_graph : IsFiniteUnionOfPolyhedra (setValuedGraph (convexSubdiff axis)) ∧
    axis (WithLp.toLp 2 (0, 1)) = ⊤ ∧
    ⟪reflection (WithLp.toLp 2 (0, 1)), WithLp.toLp 2 (0, 1)⟫ < 0 := by
  refine ⟨axis_plq.convexSubdiff_graph, by norm_num [axis], ?_⟩
  change ⟪WithLp.toLp 2 ((0 : ℝ), (-1 : ℝ)), WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))⟫ < 0
  norm_num [WithLp.prod_inner_apply, Real.inner_apply]

theorem axis_normals (x u v : ℝ) :
    WithLp.toLp 2 (u, v) ∈ convexSubdiff axis (WithLp.toLp 2 (x, 0)) ↔ u = x := by
  rw [mem_convexSubdiff_iff_of_plq_cover axis_plq.proper axis_plq.convex
    (fun _ : Unit => axisPiece) (by rw [axis_domain, iUnion_const]), axis_domain]
  simp [axisPiece, mem_convexSubdiff_convexIndicator_iff, WithLp.prod_inner_apply,
    reflection]
  constructor
  · intro h
    have hh := h (WithLp.toLp 2 (u, 0)) rfl
    simp at hh
    nlinarith
  · rintro rfl y hy
    simp [hy]

end Optimlib.Examples.PiecewiseLinearQuadratic

#print axioms Optimlib.PLQPiece
#print axioms Optimlib.PLQPiece.subset_effectiveDomain
#print axioms Optimlib.IsPiecewiseLinearQuadratic
#print axioms Optimlib.IsPiecewiseLinearQuadratic.lsc
#print axioms Optimlib.IsPolyhedralFunction.isPiecewiseLinearQuadratic
#print axioms Optimlib.mem_convexSubdiff_iff_of_plq_cover
#print axioms Optimlib.IsPiecewiseLinearQuadratic.convexSubdiff_graph
#print axioms Optimlib.Examples.PiecewiseLinearQuadratic.abs_plq
#print axioms Optimlib.Examples.PiecewiseLinearQuadratic.interval_graph
#print axioms Optimlib.Examples.PiecewiseLinearQuadratic.kink_cover
#print axioms Optimlib.Examples.PiecewiseLinearQuadratic.kink_plq
#print axioms Optimlib.Examples.PiecewiseLinearQuadratic.kink_graph
#print axioms Optimlib.Examples.PiecewiseLinearQuadratic.shared_boundary
#print axioms Optimlib.Examples.PiecewiseLinearQuadratic.one_cell_insufficient
#print axioms Optimlib.Examples.PiecewiseLinearQuadratic.axis_domain
#print axioms Optimlib.Examples.PiecewiseLinearQuadratic.axis_plq
#print axioms Optimlib.Examples.PiecewiseLinearQuadratic.axis_graph
#print axioms Optimlib.Examples.PiecewiseLinearQuadratic.axis_normals
