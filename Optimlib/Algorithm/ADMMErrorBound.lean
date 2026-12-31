module

public import Optimlib.Algorithm.ADMMOptimality
public import Optimlib.Algorithm.ADMMSplitting
public import Optimlib.Convex.PiecewiseLinearQuadratic
public import Optimlib.Variational.PolyhedralErrorBound

@[expose] public section

set_option autoImplicit false

open Filter Metric Topology

namespace Optimlib

abbrev ADMMTriple (X Z Y : Type*) := WithLp 2 (X × WithLp 2 (Z × Y))

def ADMMState.triple {X Z Y : Type*} (s : ADMMState X Z Y) : ADMMTriple X Z Y :=
  WithLp.toLp 2 (s.x, WithLp.toLp 2 (s.z, s.y))

namespace ADMMProblem

variable {X Z Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Y]
  (P : ADMMProblem X Z Y)

def saddleSet : Set (ADMMTriple X Z Y) :=
  {q | P.IsSaddle ⟨q.fst, q.snd.fst, q.snd.snd⟩}

noncomputable def saddleDist (s : ADMMState X Z Y) : ℝ := infDist s.triple P.saddleSet

def saddleResidual (q : ADMMTriple X Z Y) : Set (ADMMTriple X Z Y) :=
  {e | P.A q.fst + P.B q.snd.fst - e.snd.snd = P.b ∧
    -P.A.toContinuousLinearMap.adjoint q.snd.snd + e.fst ∈ convexSubdiff P.f q.fst ∧
    -P.B.toContinuousLinearMap.adjoint q.snd.snd + e.snd.fst ∈ convexSubdiff P.g q.snd.fst}

theorem saddleSet_eq_zeros : P.saddleSet = {q | 0 ∈ P.saddleResidual q} := by
  ext q
  simp only [saddleSet, saddleResidual, Set.mem_ofPred_eq, isSaddle_iff_kkt, residual,
    WithLp.zero_fst, WithLp.zero_snd, add_zero, sub_zero, sub_eq_zero]

variable {P} {p r s t : ADMMState X Z Y} {u : ℕ → ADMMState X Z Y}

theorem saddleResidual_graph
    (hf : IsFiniteUnionOfPolyhedra (setValuedGraph (convexSubdiff P.f)))
    (hg : IsFiniteUnionOfPolyhedra (setValuedGraph (convexSubdiff P.g))) :
    IsFiniteUnionOfPolyhedra (setValuedGraph P.saddleResidual) := by
  let Q := WithLp.fstL 2 ℝ (ADMMTriple X Z Y) (ADMMTriple X Z Y)
  let E := WithLp.sndL 2 ℝ (ADMMTriple X Z Y) (ADMMTriple X Z Y)
  let Lx := WithLp.fstL 2 ℝ X (WithLp 2 (Z × Y))
  let R := WithLp.sndL 2 ℝ X (WithLp 2 (Z × Y))
  let Lz := (WithLp.fstL 2 ℝ Z Y).comp R
  let Ly := (WithLp.sndL 2 ℝ Z Y).comp R
  let F := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap.comp
    ((Lx.comp Q).prod (-(P.A.toContinuousLinearMap.adjoint.comp (Ly.comp Q)) + Lx.comp E))
  let G := (WithLp.prodContinuousLinearEquiv 2 ℝ Z Z).symm.toContinuousLinearMap.comp
    ((Lz.comp Q).prod (-(P.B.toContinuousLinearMap.adjoint.comp (Ly.comp Q)) + Lz.comp E))
  let L := P.A.toContinuousLinearMap.comp (Lx.comp Q) +
    P.B.toContinuousLinearMap.comp (Lz.comp Q) - Ly.comp E
  exact (IsPolyhedralSet.eq L P.b).isFiniteUnionOfPolyhedra.inter
    ((hf.preimage F).inter (hg.preimage G))

theorem Step.mem_saddleResidual (h : P.Step s t) :
    ADMMState.triple ⟨P.dualResidual s t, 0, P.residual t⟩ ∈ P.saddleResidual t.triple := by
  refine ⟨sub_sub_cancel _ _, h.x_subgradient, ?_⟩
  change -P.B.toContinuousLinearMap.adjoint t.y + 0 ∈ convexSubdiff P.g t.z
  rw [add_zero]
  exact h.z_subgradient

theorem exists_saddleResidual_errorBound
    (hf : IsFiniteUnionOfPolyhedra (setValuedGraph (convexSubdiff P.f)))
    (hg : IsFiniteUnionOfPolyhedra (setValuedGraph (convexSubdiff P.g))) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ q e, e ∈ P.saddleResidual q → ‖e‖ < ε →
      infDist q P.saddleSet ≤ C * ‖e‖ := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ (ADMMTriple X Z Y)
    (ADMMTriple X Z Y)).symm.toContinuousLinearMap
  rw [P.saddleSet_eq_zeros]
  exact ((saddleResidual_graph hf hg).preimage L).exists_residual_errorBound

theorem exists_step_errorBound
    (hf : IsFiniteUnionOfPolyhedra (setValuedGraph (convexSubdiff P.f)))
    (hg : IsFiniteUnionOfPolyhedra (setValuedGraph (convexSubdiff P.g))) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ s t, P.Step s t → ‖P.dualResidual s t‖ + ‖P.residual t‖ < ε →
      P.saddleDist t ≤ C * (‖P.dualResidual s t‖ + ‖P.residual t‖) := by
  obtain ⟨C, ε, hC, hε, h⟩ := exists_saddleResidual_errorBound hf hg
  refine ⟨C, ε, hC, hε, fun s t hst ht => ?_⟩
  have he : ‖ADMMState.triple ⟨P.dualResidual s t, (0 : Z), P.residual t⟩‖ ≤
      ‖P.dualResidual s t‖ + ‖P.residual t‖ := by
    have hle := norm_add_le (WithLp.toLp 2 (P.dualResidual s t, (0 : WithLp 2 (Z × Y))))
      (WithLp.toLp 2 (0, WithLp.toLp 2 ((0 : Z), P.residual t)))
    simpa only [ADMMState.triple, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add,
      WithLp.norm_toLp_fst, WithLp.norm_toLp_snd] using hle
  exact (h _ _ hst.mem_saddleResidual (he.trans_lt ht)).trans (mul_le_mul_of_nonneg_left he hC.le)

theorem IsSaddle.isAveraged_dualDR (hp : P.IsSaddle p) : IsAveraged (1 / 2) P.dualDR :=
  isAveraged_douglasRachford
    (isFirmlyNonexpansive_prox hp.proper_dualG P.convex_dualG P.closed_dualG P.ρ_pos)
    (isFirmlyNonexpansive_prox hp.proper_dualF P.convex_dualF P.closed_dualF P.ρ_pos)

theorem Step.dual_image_bounds (h : P.Step s t) (hp : P.IsSaddle p) (w : Y) :
    ‖t.y - prox P.dualG P.ρ w‖ ≤ ‖P.dualPoint t - w‖ ∧
    ‖P.ρ • P.B t.z - (prox P.dualG P.ρ w - w)‖ ≤ ‖P.dualPoint t - w‖ := by
  have hg := isFirmlyNonexpansive_prox hp.proper_dualG P.convex_dualG P.closed_dualG P.ρ_pos
  constructor
  · simpa only [h.prox_dualG, NNReal.coe_one, one_mul] using
      hg.lipschitz.norm_sub_le (P.dualPoint t) w
  have hc := hg.id_sub.lipschitz.norm_sub_le (P.dualPoint t) w
  rw [h.prox_dualG, NNReal.coe_one, one_mul, ← norm_neg, neg_sub, dualPoint] at hc
  rwa [show w - prox P.dualG P.ρ w - (t.y - P.ρ • P.B t.z - t.y) =
      P.ρ • P.B t.z - (prox P.dualG P.ρ w - w) by abel] at hc

theorem Step.residuals_le_increment (h : P.Step s t) (hprev : P.Step r s) (hp : P.IsSaddle p) :
    ‖P.residual t‖ ≤ P.ρ⁻¹ * ‖P.dualPoint t - P.dualPoint s‖ ∧
    ‖P.dualResidual s t‖ ≤
      ‖P.A.toContinuousLinearMap.adjoint‖ * ‖P.dualPoint t - P.dualPoint s‖ := by
  obtain ⟨hy, hz⟩ := h.dual_image_bounds hp (P.dualPoint s)
  rw [hprev.prox_dualG, h.update, add_sub_cancel_left, norm_smul_of_nonneg P.ρ_pos.le] at hy
  rw [hprev.prox_dualG, show s.y - P.dualPoint s = P.ρ • P.B s.z from sub_sub_cancel _ _,
    ← smul_sub] at hz
  refine ⟨(le_inv_mul_iff₀ P.ρ_pos).mpr hy, ?_⟩
  rw [dualResidual, ← map_smul]
  exact (P.A.toContinuousLinearMap.adjoint.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _))

theorem IsSaddle.infDist_dualPoint_le (hp : P.IsSaddle p) (s : ADMMState X Z Y) :
    infDist (P.dualPoint s) {w | P.dualDR w = w} ≤
      (1 + P.ρ * ‖P.B.toContinuousLinearMap‖) * P.saddleDist s := by
  have hρ := P.ρ_pos
  unfold saddleDist
  apply ((isGLB_infDist (s := P.saddleSet) ⟨p.triple, hp⟩).mul_left (by positivity)).2
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  let t : ADMMState X Z Y := ⟨q.fst, q.snd.fst, q.snd.snd⟩
  have ht : P.IsSaddle t := hq
  have hs := WithLp.norm_snd_le X (s.triple - q)
  have hy : ‖s.y - t.y‖ ≤ ‖s.triple - q‖ :=
    (WithLp.norm_snd_le Z (s.triple.snd - q.snd)).trans hs
  have hz : ‖s.z - t.z‖ ≤ ‖s.triple - q‖ :=
    (WithLp.norm_fst_le Z (s.triple.snd - q.snd)).trans hs
  refine (infDist_le_dist_of_mem (y := P.dualPoint t) ht.dual_fixedPoint.1).trans ?_
  dsimp only
  rw [dist_eq_norm, dist_eq_norm, dualPoint, dualPoint, sub_sub_sub_comm,
    ← smul_sub, ← map_sub, add_mul, one_mul, mul_assoc]
  refine (norm_sub_le _ _).trans (add_le_add hy ?_)
  rw [norm_smul_of_nonneg hρ.le]
  exact mul_le_mul_of_nonneg_left ((P.B.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _))) hρ.le

theorem IsOrbit.eventually_dual_errorBound (hu : P.IsOrbit u) (hp : P.IsSaddle p)
    (hf : IsFiniteUnionOfPolyhedra (setValuedGraph (convexSubdiff P.f)))
    (hg : IsFiniteUnionOfPolyhedra (setValuedGraph (convexSubdiff P.g))) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ k : ℕ in atTop,
      let s := u (k + 1)
      let t := u (k + 2)
      let d := ‖P.dualPoint t - P.dualPoint s‖
      let C := (1 + P.ρ * ‖P.B.toContinuousLinearMap‖) * H
      P.saddleDist t ≤ H * d ∧
      infDist (P.dualPoint t) {w | P.dualDR w = w} ≤ C * d ∧
      infDist (P.dualPoint s) {w | P.dualDR w = w} ≤ (1 + C) * d := by
  obtain ⟨K, ε, hK, hε, h⟩ := exists_step_errorBound hf hg
  let L := ‖P.A.toContinuousLinearMap.adjoint‖ + P.ρ⁻¹
  have hρ := P.ρ_pos
  have hL : 0 < L := by unfold L; positivity
  refine ⟨K * L, mul_pos hK hL, ?_⟩
  have hi := hp.isAveraged_dualDR.tendsto_increment hp.dual_fixedPoint.1 (P.dualPoint (u 1))
  have hsmall := (hi.norm.const_mul L).eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hsmall] with k hk
  let s := u (k + 1)
  let t := u (k + 2)
  let d := ‖P.dualPoint t - P.dualPoint s‖
  have hd : L * d < ε := by
    unfold d s t
    rw [hu.dualPoint_eq_iterate (k + 1), hu.dualPoint_eq_iterate k]
    exact hk
  obtain ⟨hr, hr'⟩ := (hu (k + 1)).residuals_le_increment (hu k) hp
  have hrL : ‖P.dualResidual s t‖ + ‖P.residual t‖ ≤ L * d := by
    unfold L
    rw [add_mul]
    exact add_le_add hr' hr
  have hs : P.saddleDist t ≤ K * L * d := by
    rw [mul_assoc]
    exact (h s t (hu (k + 1)) (hrL.trans_lt hd)).trans (mul_le_mul_of_nonneg_left hrL hK.le)
  have ht : infDist (P.dualPoint t) {w | P.dualDR w = w} ≤
      (1 + P.ρ * ‖P.B.toContinuousLinearMap‖) * (K * L) * d := by
    rw [mul_assoc]
    exact (hp.infDist_dualPoint_le t).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  refine ⟨hs, ht, (infDist_le_infDist_add_dist (y := P.dualPoint t)).trans ?_⟩
  rw [add_mul, one_mul, add_comm, dist_comm, dist_eq_norm]
  exact add_le_add_right ht _

variable (P) in
noncomputable def dualBImage (w : Y) : Y := P.ρ⁻¹ • (prox P.dualG P.ρ w - w)

variable (P) in
structure GeometricRate (u : ℕ → ADMMState X Z Y) (w : Y) (M q H : ℝ) (N : ℕ) : Prop where
  fixed : P.dualDR w = w
  tendsto_dualPoint : Tendsto (fun k => P.dualPoint (u k)) atTop (𝓝 w)
  M_pos : 0 < M
  q_pos : 0 < q
  q_lt_one : q < 1
  H_pos : 0 < H
  dualPoint_le : ∀ k : ℕ, ‖P.dualPoint (u (k + 1)) - w‖ ≤ M * q ^ k
  y_le : ∀ k : ℕ, ‖(u (k + 1)).y - prox P.dualG P.ρ w‖ ≤ M * q ^ k
  Bz_le : ∀ k : ℕ, ‖P.B (u (k + 1)).z - P.dualBImage w‖ ≤ P.ρ⁻¹ * (M * q ^ k)
  Ax_le : ∀ k : ℕ, ‖P.A (u (k + 2)).x - (P.b - P.dualBImage w)‖ ≤
    (1 + q) * (P.ρ⁻¹ * (M * q ^ k))
  residual_le : ∀ k : ℕ, ‖P.residual (u (k + 2))‖ ≤ P.ρ⁻¹ * (M * q ^ k)
  dualResidual_le : ∀ k : ℕ, ‖P.dualResidual (u (k + 1)) (u (k + 2))‖ ≤
    ‖P.A.toContinuousLinearMap.adjoint‖ * (M * q ^ k)
  saddleDist_le : ∀ k ≥ N, P.saddleDist (u (k + 2)) ≤ H * (M * q ^ k)

theorem GeometricRate.infDist_le {w : Y} {M q H : ℝ} {N : ℕ}
    (h : P.GeometricRate u w M q H N) (k : ℕ) :
    infDist (P.dualPoint (u (k + 1))) {v | P.dualDR v = v} ≤ M * q ^ k := by
  refine (infDist_le_dist_of_mem (y := w) h.fixed).trans ?_
  rw [dist_eq_norm]
  exact h.dualPoint_le k

theorem IsOrbit.geometric_rate_of_polyhedral_graph (hu : P.IsOrbit u) (hp : P.IsSaddle p)
    (hf : IsFiniteUnionOfPolyhedra (setValuedGraph (convexSubdiff P.f)))
    (hg : IsFiniteUnionOfPolyhedra (setValuedGraph (convexSubdiff P.g))) :
    ∃ (w : Y) (M q H : ℝ) (N : ℕ), P.GeometricRate u w M q H N := by
  obtain ⟨H, hH, hb⟩ := hu.eventually_dual_errorBound hp hf hg
  let C := 1 + (1 + P.ρ * ‖P.B.toContinuousLinearMap‖) * H
  have hρ := P.ρ_pos
  have hC : 0 < C := by unfold C; positivity
  have hi : ∀ᶠ k : ℕ in atTop,
      infDist (P.dualDR^[k] (P.dualPoint (u 1))) {v | P.dualDR v = v} ≤
        C * ‖P.dualDR^[k + 1] (P.dualPoint (u 1)) - P.dualDR^[k] (P.dualPoint (u 1))‖ := by
    filter_upwards [hb] with k hk
    rw [← hu.dualPoint_eq_iterate k, ← hu.dualPoint_eq_iterate (k + 1)]
    exact hk.2.2
  obtain ⟨w, hfix, ht, M, q, hM, hq, hq', hrate⟩ :=
    hp.isAveraged_dualDR.exists_linearRate_of_eventually hp.dual_fixedPoint.1
      (P.dualPoint (u 1)) hC hi
  have hw (k : ℕ) : ‖P.dualPoint (u (k + 1)) - w‖ ≤ M * q ^ k := by
    rw [hu.dualPoint_eq_iterate]
    exact hrate k
  have hd (k : ℕ) : ‖P.dualPoint (u (k + 2)) - P.dualPoint (u (k + 1))‖ ≤ M * q ^ k := by
    have hc := (isFirmlyNonexpansive_iff_isAveraged.mpr hp.isAveraged_dualDR).id_sub
    have h := hc.lipschitz.norm_sub_le (P.dualPoint (u (k + 1))) w
    rw [hfix, sub_self, sub_zero, NNReal.coe_one, one_mul, norm_sub_rev,
      ← (hu (k + 1)).dualDR (hu k)] at h
    exact h.trans (hw k)
  have hz (k : ℕ) : ‖P.B (u (k + 1)).z - P.dualBImage w‖ ≤ P.ρ⁻¹ * (M * q ^ k) := by
    rw [le_inv_mul_iff₀ hρ, ← norm_smul_of_nonneg hρ.le, smul_sub, dualBImage,
      smul_inv_smul₀ hρ.ne']
    exact ((hu k).dual_image_bounds hp w).2.trans (hw k)
  have hr (k : ℕ) : ‖P.residual (u (k + 2))‖ ≤ P.ρ⁻¹ * (M * q ^ k) :=
    ((hu (k + 1)).residuals_le_increment (hu k) hp).1.trans
      (mul_le_mul_of_nonneg_left (hd k) (inv_nonneg.mpr hρ.le))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  refine ⟨w, M, q, H, N, hfix, ?_, hM, hq, hq', hH, hw,
    fun k => ((hu k).dual_image_bounds hp w).1.trans (hw k), hz, ?_, hr, ?_, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    exact ht.congr' (.of_forall fun k => (hu.dualPoint_eq_iterate k).symm)
  · intro k
    rw [show P.A (u (k + 2)).x - (P.b - P.dualBImage w) =
        P.residual (u (k + 2)) - (P.B (u (k + 2)).z - P.dualBImage w) by unfold residual; abel]
    refine (norm_sub_le _ _).trans ((add_le_add (hr k) (hz (k + 1))).trans ?_)
    rw [pow_succ]
    exact le_of_eq (by ring)
  · intro k
    exact ((hu (k + 1)).residuals_le_increment (hu k) hp).2.trans
      (mul_le_mul_of_nonneg_left (hd k) (norm_nonneg _))
  · intro k hk
    exact (hN k hk).1.trans (mul_le_mul_of_nonneg_left (hd k) hH.le)

theorem IsOrbit.geometric_rate_of_plq (hu : P.IsOrbit u) (hp : P.IsSaddle p)
    (hf : IsPiecewiseLinearQuadratic P.f) (hg : IsPiecewiseLinearQuadratic P.g) :
    ∃ (w : Y) (M q H : ℝ) (N : ℕ), P.GeometricRate u w M q H N :=
  hu.geometric_rate_of_polyhedral_graph hp hf.convexSubdiff_graph hg.convexSubdiff_graph

end ADMMProblem
end Optimlib
