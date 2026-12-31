module

public import Optimlib.Analysis.AveragedRate
public import Optimlib.Convex.PolyhedralGraphCalculus
import Optimlib.Convex.PolyhedralGrowth

@[expose] public section

set_option autoImplicit false

open Filter Metric Topology

namespace Optimlib

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : Set (X × Y)}

private theorem exists_piece_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (e : (X × Y) ≃L[ℝ] E) (hG : IsPolyhedralSet G)
    {p : X} (hp : (p, 0) ∈ G) :
    ∃ C : ℝ, ∀ x y, (x, y) ∈ G → ∃ u, (u, 0) ∈ G ∧ ‖x - u‖ ≤ C * ‖y‖ := by
  let P := e.symm ⁻¹' G
  let L := (ContinuousLinearMap.fst ℝ X Y).comp e.symm.toContinuousLinearMap
  let R := e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ X Y)
  let B := R.comp ((ContinuousLinearMap.snd ℝ X Y).comp e.symm.toContinuousLinearMap)
  have hP : IsPolyhedralSet P := hG.preimage e.symm.toContinuousLinearMap
  have hB (v : E) : B v = 0 ↔ (e.symm v).2 = 0 := by
    change e (0, (e.symm v).2) = 0 ↔ _
    rw [e.map_eq_zero_iff]
    exact ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩
  have hne : {v ∈ P | B v = 0}.Nonempty := by
    refine ⟨e (p, 0), ?_, (hB _).mpr ?_⟩ <;> simp [P, hp]
  obtain ⟨M, hM, h⟩ := hP.exists_hoffman_rows (0 : Empty → E →L[ℝ] ℝ) B
  specialize h 0 0
  simp at h
  have hc : IsClosed {v ∈ P | B v = 0} :=
    hP.isClosed.inter (isClosed_eq B.continuous continuous_const)
  refine ⟨‖L‖ * (M * ‖R‖), fun x y hxy => ?_⟩
  obtain ⟨v, ⟨hv, hv0⟩, he⟩ := hc.exists_infDist_eq_dist hne (e (x, y))
  refine ⟨L v, ?_, ?_⟩
  · change ((e.symm v).1, (0 : Y)) ∈ G
    rw [← (hB v).mp hv0]
    exact hv
  · have hle := h hne (e (x, y)) (by simpa [P] using hxy)
    have hl : L (e (x, y)) = x := congrArg Prod.fst (e.symm_apply_apply _)
    have hr : B (e (x, y)) = R y := congrArg (fun a => R a.2) (e.symm_apply_apply _)
    rw [he, dist_eq_norm, hr] at hle
    calc
      ‖x - L v‖ = ‖L (e (x, y) - v)‖ := by rw [map_sub, hl]
      _ ≤ ‖L‖ * ‖e (x, y) - v‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (M * (‖R‖ * ‖y‖)) := mul_le_mul_of_nonneg_left
        (hle.trans (mul_le_mul_of_nonneg_left (R.le_opNorm _) hM.le)) (norm_nonneg _)
      _ = _ := by rw [mul_assoc, mul_assoc]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

private theorem eventually_piece_bound (hG : IsPolyhedralSet G) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 (0 : Y), ∀ x, (x, y) ∈ G →
      ∃ u, (u, 0) ∈ G ∧ ‖x - u‖ ≤ C * ‖y‖ := by
  by_cases h0 : (0 : Y) ∈ Prod.snd '' G
  · obtain ⟨⟨p, y⟩, hp, hy⟩ := h0
    change y = 0 at hy
    subst y
    let e := (Module.finBasis ℝ (X × Y)).equivFun.toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)).symm
    obtain ⟨C, h⟩ := exists_piece_bound e hG hp
    exact ⟨C, .of_forall fun y x => h x y⟩
  · refine ⟨1, ?_⟩
    filter_upwards [hG.snd.isClosed.isOpen_compl.mem_nhds h0] with y hy x hxy
    exact (hy ⟨(x, y), hxy, rfl⟩).elim

theorem IsFiniteUnionOfPolyhedra.exists_residual_errorBound (hG : IsFiniteUnionOfPolyhedra G) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ x y, (x, y) ∈ G → ‖y‖ < ε →
      infDist x {u | (u, 0) ∈ G} ≤ C * ‖y‖ := by
  obtain ⟨ι, _, P, hP, rfl⟩ := hG
  choose M hM using fun i => eventually_piece_bound (hP i)
  obtain ⟨C, hC⟩ := (Set.finite_range M).bddAbove
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr hM)
  refine ⟨max C 1, ε, lt_max_of_lt_right one_pos, hε, fun x y hxy hy => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxy
  obtain ⟨u, hu, hle⟩ := h (y := y) (by rwa [dist_zero_right]) i x hi
  have hmem : u ∈ {u | (u, 0) ∈ ⋃ i, P i} := Set.mem_iUnion.mpr ⟨i, hu⟩
  refine (infDist_le_dist_of_mem hmem).trans ?_
  rw [dist_eq_norm]
  exact hle.trans (mul_le_mul_of_nonneg_right
    ((hC (Set.mem_range_self i)).trans (le_max_left _ _)) (norm_nonneg _))

section

variable {T : X → X} {p : X}

theorem IsFiniteUnionOfPolyhedra.exists_fixedPointErrorBound
    (hG : IsFiniteUnionOfPolyhedra {r : X × X | T r.1 = r.2}) (hp : T p = p) :
    ∃ κ ε : ℝ, 0 < ε ∧ HasFixedPointErrorBoundOn T κ {x | ‖T x - x‖ < ε} := by
  let A := ContinuousLinearMap.fst ℝ X X
  let B := ContinuousLinearMap.snd ℝ X X
  obtain ⟨κ, ε, hκ, hε, h⟩ := (hG.preimage (A.prod (B + A))).exists_residual_errorBound
  refine ⟨κ, ε, hε, ⟨p, hp⟩, hκ, fun x hx => ?_⟩
  have hmem : (x, T x - x) ∈ A.prod (B + A) ⁻¹' {r : X × X | T r.1 = r.2} :=
    (sub_add_cancel (T x) x).symm
  simpa [A, B] using h x (T x - x) hmem hx

end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] {α : ℝ} {T : H → H} {p : H}

theorem IsAveraged.exists_infDist_linearRate_of_polyhedralGraph (h : IsAveraged α T)
    (hp : T p = p) (w : H) (hG : IsFiniteUnionOfPolyhedra {r : H × H | T r.1 = r.2}) :
    ∃ M q : ℝ, 0 < M ∧ 0 < q ∧ q < 1 ∧
      ∀ k : ℕ, infDist (T^[k] w) {u | T u = u} ≤ M * q ^ k := by
  obtain ⟨_, _, hε, hb⟩ := hG.exists_fixedPointErrorBound hp
  exact h.exists_infDist_linearRate_of_eventually hp w hb.pos (h.eventually_residual_bound w hε hb)

theorem IsAveraged.exists_linearRate_of_polyhedralGraph (h : IsAveraged α T)
    (hp : T p = p) (w : H) (hG : IsFiniteUnionOfPolyhedra {r : H × H | T r.1 = r.2}) :
    ∃ z : H, T z = z ∧ Tendsto (fun k : ℕ => T^[k] w) atTop (𝓝 z) ∧
      ∃ M q : ℝ, 0 < M ∧ 0 < q ∧ q < 1 ∧ ∀ k : ℕ, ‖T^[k] w - z‖ ≤ M * q ^ k := by
  obtain ⟨_, _, hε, hb⟩ := hG.exists_fixedPointErrorBound hp
  exact h.exists_linearRate_of_residual_bound w hε hb

end Optimlib
