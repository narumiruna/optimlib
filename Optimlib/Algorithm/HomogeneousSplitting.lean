module

public import Optimlib.Algorithm.DouglasRachfordRate
public import Optimlib.Cone.EmbeddingCone
public import Optimlib.Problem.HomogeneousEmbedding
import Optimlib.Convex.PolyhedralGrowth

@[expose] public section

set_option autoImplicit false

open Filter Metric Topology
open scoped RealInnerProductSpace

namespace Optimlib

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X)

section

variable [CompleteSpace X] [CompleteSpace Y]

noncomputable def homogeneousOperator : HomogeneousSpace X Y →L[ℝ] HomogeneousSpace X Y :=
  let P := WithLp.fstL 2 ℝ X (WithLp 2 (Y × ℝ))
  let D := WithLp.sndL 2 ℝ X (WithLp 2 (Y × ℝ))
  let V := (WithLp.fstL 2 ℝ Y ℝ).comp D
  let T := (WithLp.sndL 2 ℝ Y ℝ).comp D
  let S := T.smulRight c - A.adjoint.comp V
  let E := A.comp P - T.smulRight b
  let G := (innerSL ℝ b).comp V - (innerSL ℝ c).comp P
  let W := (WithLp.prodContinuousLinearEquiv 2 ℝ Y ℝ).symm.toContinuousLinearMap.comp (E.prod G)
  (WithLp.prodContinuousLinearEquiv 2 ℝ X (WithLp 2 (Y × ℝ))).symm.toContinuousLinearMap.comp
    (S.prod W)

theorem homogeneousOperator_apply (u : HomogeneousSpace X Y) :
    homogeneousOperator A b c u = WithLp.toLp 2 (u.snd.snd • c - A.adjoint u.snd.fst,
      WithLp.toLp 2 (A u.fst - u.snd.snd • b, ⟪b, u.snd.fst⟫ - ⟪c, u.fst⟫)) := rfl

theorem inner_homogeneousOperator_self (u : HomogeneousSpace X Y) :
    ⟪u, homogeneousOperator A b c u⟫ = 0 := by
  simp only [homogeneousOperator_apply, HomogeneousSpace.inner_eq, WithLp.toLp_fst,
    WithLp.toLp_snd, inner_sub_right, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm u.fst c,
    real_inner_comm u.snd.fst b, real_inner_comm u.snd.fst (A u.fst)]
  ring

theorem adjoint_homogeneousOperator :
    (homogeneousOperator A b c).adjoint = -homogeneousOperator A b c := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℝ fun u => ?_
  change ⟪u, (homogeneousOperator A b c).adjoint v⟫ = ⟪u, -homogeneousOperator A b c v⟫
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm v _, inner_neg_right]
  have h := inner_homogeneousOperator_self A b c (u + v)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_homogeneousOperator_self, inner_homogeneousOperator_self] at h
  linarith only [h]

theorem isHomogeneousSolution_iff_mem (u : HomogeneousSpace X Y) :
    IsHomogeneousSolution K A b c u.fst u.snd.fst u.snd.snd ↔
      u ∈ homogeneousCone K Y ∧ homogeneousOperator A b c u ∈
        ProperCone.innerDual (homogeneousCone K Y : Set (HomogeneousSpace X Y)) := by
  rw [mem_homogeneousCone, mem_innerDual_homogeneousCone, homogeneousOperator_apply]
  simp only [IsHomogeneousSolution, WithLp.toLp_fst, WithLp.toLp_snd, sub_eq_zero, and_assoc]

theorem isHomogeneousSolution_iff_projection (u : HomogeneousSpace X Y) :
    IsHomogeneousSolution K A b c u.fst u.snd.fst u.snd.snd ↔
      coneProjection (homogeneousCone K Y) (u - homogeneousOperator A b c u) = u := by
  rw [isHomogeneousSolution_iff_mem, coneProjection_sub_eq_iff, inner_homogeneousOperator_self,
    and_iff_left rfl]

end

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem bijective_id_add_homogeneousOperator :
    Function.Bijective (ContinuousLinearMap.id ℝ (HomogeneousSpace X Y) +
      homogeneousOperator A b c) := by
  let F := ContinuousLinearMap.id ℝ (HomogeneousSpace X Y) + homogeneousOperator A b c
  have hinj : Function.Injective F := by
    intro u v huv
    have h : F (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h' := congrArg (fun z => ⟪u - v, z⟫) h
    change ⟪u - v, u - v + homogeneousOperator A b c (u - v)⟫ = ⟪u - v, 0⟫ at h'
    rw [inner_add_right, inner_homogeneousOperator_self, add_zero, inner_zero_right] at h'
    exact sub_eq_zero.mp (real_inner_self_nonpos.mp h'.le)
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := F.toLinearMap)).mp hinj⟩

noncomputable def homogeneousResolvent : HomogeneousSpace X Y ≃L[ℝ] HomogeneousSpace X Y :=
  (LinearEquiv.ofBijective
    (ContinuousLinearMap.id ℝ (HomogeneousSpace X Y) + homogeneousOperator A b c).toLinearMap
    (bijective_id_add_homogeneousOperator A b c)).toContinuousLinearEquiv.symm

theorem homogeneousResolvent_eq_iff (x u : HomogeneousSpace X Y) :
    homogeneousResolvent A b c x = u ↔ u + homogeneousOperator A b c u = x := by
  rw [homogeneousResolvent, ContinuousLinearEquiv.symm_apply_eq, eq_comm]
  rfl

theorem isFirmlyNonexpansive_homogeneousResolvent :
    IsFirmlyNonexpansive (homogeneousResolvent A b c) := by
  intro x y
  let u := homogeneousResolvent A b c (x - y)
  have he := (homogeneousResolvent_eq_iff A b c (x - y) u).mp rfl
  have hi := congrArg (fun v => ⟪u, v⟫) he
  change ⟪u, u + homogeneousOperator A b c u⟫ = ⟪u, x - y⟫ at hi
  rw [inner_add_right, inner_homogeneousOperator_self, add_zero, real_inner_self_eq_norm_sq] at hi
  rw [← map_sub]
  exact hi.le

noncomputable def homogeneousDR : HomogeneousSpace X Y → HomogeneousSpace X Y :=
  douglasRachford (coneProjection (homogeneousCone K Y)) (homogeneousResolvent A b c)

theorem isAveraged_homogeneousDR : IsAveraged (1 / 2) (homogeneousDR K A b c) :=
  isAveraged_douglasRachford (isFirmlyNonexpansive_coneProjection _)
    (isFirmlyNonexpansive_homogeneousResolvent A b c)

theorem homogeneousDR_fixedPoint_iff (w : HomogeneousSpace X Y) :
    homogeneousDR K A b c w = w ↔
      let u := coneProjection (homogeneousCone K Y) w
      IsHomogeneousSolution K A b c u.fst u.snd.fst u.snd.snd ∧
        w = u - homogeneousOperator A b c u := by
  rw [homogeneousDR, douglasRachford, add_eq_left, sub_eq_zero, homogeneousResolvent_eq_iff,
    reflectedResolvent, add_sub_assoc, add_right_inj, eq_sub_iff_add_eq, add_comm _ w,
    ← eq_sub_iff_add_eq]
  refine ⟨fun hw => ⟨?_, hw⟩, fun h => h.2⟩
  rw [isHomogeneousSolution_iff_projection, ← hw]

theorem homogeneousDR_of_solution (u : HomogeneousSpace X Y)
    (hu : IsHomogeneousSolution K A b c u.fst u.snd.fst u.snd.snd) :
    let w := u - homogeneousOperator A b c u
    homogeneousDR K A b c w = w ∧ coneProjection (homogeneousCone K Y) w = u := by
  have he := (isHomogeneousSolution_iff_projection K A b c u).mp hu
  refine ⟨(homogeneousDR_fixedPoint_iff K A b c _).mpr ?_, he⟩
  rw [he]
  exact ⟨hu, rfl⟩

theorem homogeneousDR_zero : homogeneousDR K A b c 0 = 0 := by
  simpa only [map_zero, sub_zero] using
    (homogeneousDR_of_solution K A b c 0 (isHomogeneousSolution_zero K A b c)).1

theorem exists_tendsto_homogeneousDR (w : HomogeneousSpace X Y) :
    let T := homogeneousDR K A b c
    let J := coneProjection (homogeneousCone K Y)
    ∃ z, T z = z ∧ IsHomogeneousSolution K A b c (J z).fst (J z).snd.fst (J z).snd.snd ∧
      Tendsto (fun k : ℕ => T^[k] w) atTop (𝓝 z) ∧
      Tendsto (fun k : ℕ => J (T^[k] w)) atTop (𝓝 (J z)) := by
  obtain ⟨z, hz, ht⟩ := exists_tendsto_douglasRachford (isFirmlyNonexpansive_coneProjection _)
    (isFirmlyNonexpansive_homogeneousResolvent A b c) (homogeneousDR_zero K A b c) w
  exact ⟨z, hz, ((homogeneousDR_fixedPoint_iff K A b c z).mp hz).1, ht⟩

theorem homogeneousDR_residual_sq_le {p : HomogeneousSpace X Y}
    (hp : homogeneousDR K A b c p = p) (w : HomogeneousSpace X Y) (k : ℕ) :
    let u := (homogeneousDR K A b c)^[k] w
    let J := coneProjection (homogeneousCone K Y)
    (↑k + 1 : ℝ) * ‖homogeneousResolvent A b c (reflectedResolvent J u) - J u‖ ^ 2 ≤
      ‖w - p‖ ^ 2 :=
  douglasRachford_residual_sq_le (isFirmlyNonexpansive_coneProjection _)
    (isFirmlyNonexpansive_homogeneousResolvent A b c) hp w k

theorem IsPolyhedralSet.coneProjection_graph {C : ProperCone ℝ X}
    (hC : IsPolyhedralSet (C : Set X)) :
    IsFiniteUnionOfPolyhedra {r : X × X | coneProjection C r.1 = r.2} := by
  have hf := isProperFunction_convexIndicator_iff.mpr C.nonempty
  have hp := isPolyhedralFunction_convexIndicator_iff.mpr hC
  have he : prox (convexIndicator (C : Set X)) 1 = coneProjection C := by
    funext x
    rw [prox_convexIndicator_eq_iff C.nonempty C.isClosed C.convex one_pos,
      mem_minimizers_iff_coneProjection]
  rw [← he]
  exact (hp.convexSubdiff_graph hf).prox hf hp.convex hp.lowerSemicontinuous one_pos

theorem homogeneousDR_graph_of_polyhedral (hK : IsPolyhedralSet (K : Set X)) :
    IsFiniteUnionOfPolyhedra {r : HomogeneousSpace X Y × HomogeneousSpace X Y |
      homogeneousDR K A b c r.1 = r.2} := by
  let P := WithLp.fstL 2 ℝ X (WithLp 2 (Y × ℝ))
  let T := (WithLp.sndL 2 ℝ Y ℝ).comp (WithLp.sndL 2 ℝ X (WithLp 2 (Y × ℝ)))
  have hC : IsPolyhedralSet (homogeneousCone K Y : Set (HomogeneousSpace X Y)) := by
    convert (hK.preimage P).inter (IsPolyhedralSet.halfSpace (-T) 0) using 1
    ext u
    change u.fst ∈ K ∧ 0 ≤ u.snd.snd ↔ u.fst ∈ K ∧ -u.snd.snd ≤ 0
    rw [neg_nonpos]
  exact hC.coneProjection_graph.douglasRachford
    (IsPolyhedralSet.graph
      (homogeneousResolvent A b c).toContinuousLinearMap).isFiniteUnionOfPolyhedra

theorem homogeneousDR_linearRate_of_polyhedral (hK : IsPolyhedralSet (K : Set X))
    (w : HomogeneousSpace X Y) :
    let T := homogeneousDR K A b c
    ∃ M q : ℝ, 0 < M ∧ 0 < q ∧ q < 1 ∧
      ∀ k : ℕ, infDist (T^[k] w) {u | T u = u} ≤ M * q ^ k :=
  (isAveraged_homogeneousDR K A b c).exists_infDist_linearRate_of_polyhedralGraph
    (homogeneousDR_zero K A b c) w (homogeneousDR_graph_of_polyhedral K A b c hK)

theorem isPolyhedralSet_nonnegOrthant (ι : Type*) [Fintype ι] :
    IsPolyhedralSet (nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) := by
  convert IsPolyhedralSet.of_forall (fun i : ι => -EuclideanSpace.proj i) (fun _ => 0) using 1
  ext u
  rw [SetLike.mem_coe, mem_nonnegOrthant, Set.mem_ofPred_eq]
  exact forall_congr' fun i => (neg_nonpos (a := u i)).symm

theorem homogeneousDR_linearRate_nonnegOrthant {ι : Type*} [Fintype ι]
    (A : EuclideanSpace ℝ ι →L[ℝ] Y) (b : Y) (c : EuclideanSpace ℝ ι)
    (w : HomogeneousSpace (EuclideanSpace ℝ ι) Y) :
    let T := homogeneousDR (nonnegOrthant ι) A b c
    ∃ M q : ℝ, 0 < M ∧ 0 < q ∧ q < 1 ∧
      ∀ k : ℕ, infDist (T^[k] w) {u | T u = u} ≤ M * q ^ k :=
  homogeneousDR_linearRate_of_polyhedral _ A b c (isPolyhedralSet_nonnegOrthant ι) w

end Optimlib
