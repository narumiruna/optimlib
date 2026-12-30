module

public import Optimlib.Optimality.MultiplierSet
public import Optimlib.Optimality.CriticalCone
import Optimlib.Algorithm.WorkingSetRows
import Optimlib.Duality.AffineBound
import Optimlib.Variational.PreimageBound
import Optimlib.Variational.PreimageTangent
import Mathlib.Analysis.Calculus.ContDiff.WithLp

public section

set_option autoImplicit false

open Filter
open scoped RealInnerProductSpace Topology

namespace Optimlib.NLP

variable {X ι κ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [Fintype ι] [Fintype κ]
  {f : X → ℝ} {g : ι → X → ℝ} {h : κ → X → ℝ} {x d p : X}

omit [FiniteDimensional ℝ X] in
theorem lagrangianHessian_apply (hf : ContDiffAt ℝ 2 f x) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) (μ : ι → ℝ) (ν : κ → ℝ) (d : X) :
    lagrangianHessian f g h x μ ν d = directionalSecond f x d +
      ∑ i, μ i * directionalSecond (g i) x d + ∑ j, ν j * directionalSecond (h j) x d := by
  have he : fderiv ℝ (lagrangian f g h μ ν) =ᶠ[𝓝 x] fun y => fderiv ℝ f y +
      ∑ i, μ i • fderiv ℝ (g i) y + ∑ j, ν j • fderiv ℝ (h j) y := by
    filter_upwards [hf.eventually (by simp), eventually_all.mpr fun i => (hg i).eventually (by simp),
      eventually_all.mpr fun j => (hh j).eventually (by simp)] with y hy hy' hy''
    exact (((hy.differentiableAt two_ne_zero).hasFDerivAt.fun_add
      (HasFDerivAt.fun_sum fun i _ => (hy' i).differentiableAt two_ne_zero |>.hasFDerivAt.const_mul
        (μ i))).fun_add (HasFDerivAt.fun_sum fun j _ =>
          ((hy'' j).differentiableAt two_ne_zero).hasFDerivAt.const_mul (ν j))).fderiv
  have hd {q : X → ℝ} (hq : ContDiffAt ℝ 2 q x) : DifferentiableAt ℝ (fderiv ℝ q) x :=
    (hq.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [lagrangianHessian, directionalSecond_apply, he.fderiv_eq,
    (((hd hf).hasFDerivAt.fun_add (HasFDerivAt.fun_sum fun i _ =>
      (hd (hg i)).hasFDerivAt.fun_const_smul (μ i))).fun_add (HasFDerivAt.fun_sum fun j _ =>
        (hd (hh j)).hasFDerivAt.fun_const_smul (ν j))).fderiv]
  simp [directionalSecond_apply]

omit [FiniteDimensional ℝ X] in
private theorem row_second (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) (d : X) (j : κ) :
    directionalSecond (fun y => WithLp.toLp 2 fun k => h k y) x d j =
      directionalSecond (h j) x d := by
  let H : X → EuclideanSpace ℝ κ := fun y => WithLp.toLp 2 fun k => h k y
  have hH : ContDiffAt ℝ 2 H x := (contDiffAt_piLp 2).mpr hh
  let B := ContinuousLinearMap.compL ℝ X (EuclideanSpace ℝ κ) ℝ (EuclideanSpace.proj j)
  have he : fderiv ℝ (h j) =ᶠ[𝓝 x] B ∘ fderiv ℝ H := by
    filter_upwards [hH.eventually (by simp)] with y hy
    exact ((EuclideanSpace.proj j).hasFDerivAt.comp y
      (hy.differentiableAt two_ne_zero).hasFDerivAt).fderiv
  have hd := (hH.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [directionalSecond_apply (h j), he.fderiv_eq, (B.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  rfl

omit [Fintype ι] in
private theorem equality_acceleration (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (hx : ∀ j, h j x = 0) (hs : Function.Surjective (fun v : X => fun j => ⟪gradient (h j) x, v⟫))
    (hd : ∀ j, ⟪gradient (h j) x, d⟫ = 0)
    (hp : ∀ j, ⟪gradient (h j) x, p⟫ + directionalSecond (h j) x d = 0) :
    p ∈ secondOrderTangentSet {y | ∀ j, h j y = 0} x d := by
  let H : X → EuclideanSpace ℝ κ := fun y => WithLp.toLp 2 fun j => h j y
  have hH : ContDiffAt ℝ 2 H x := (contDiffAt_piLp 2).mpr hh
  have hD (v : X) (j : κ) : fderiv ℝ H x v j = ⟪gradient (h j) x, v⟫ := by
    rw [inner_gradient_left]
    exact (congrArg (fun L : X →L[ℝ] ℝ => L v) ((EuclideanSpace.proj j).hasFDerivAt.comp x
      (hH.differentiableAt two_ne_zero).hasFDerivAt).fderiv).symm
  have h0 : H x = 0 := PiLp.ext hx
  have hb := exists_preimage_error_bound (F := H) (x := x) (S := {0}) isClosed_singleton
    h0 (hH.of_le (by norm_num)) (by
      intro z
      obtain ⟨v, hv⟩ := hs z.ofLp
      refine ⟨v, 0, ⟨h0, fun y _ hy _ _ => ⟨fun _ => 0, tendsto_const_nhds,
        .of_forall fun n => by simpa using hy n⟩⟩, ?_⟩
      rw [add_zero]
      exact PiLp.ext fun j => ((hD v j).trans (congr_fun hv j)).symm)
  have h1 : fderiv ℝ H x d = 0 := PiLp.ext fun j => (hD _ _).trans (hd j)
  have h2 : fderiv ℝ H x p + directionalSecond H x d = 0 := by
    apply PiLp.ext
    intro j
    rw [PiLp.add_apply, hD, show directionalSecond H x d j = _ from row_second hh d j]
    exact hp j
  have he : {y | ∀ j, h j y = 0} = H ⁻¹' {0} := by
    ext y
    change (∀ j, h j y = 0) ↔ H y = 0
    rw [PiLp.ext_iff]
    rfl
  rw [he]
  apply mem_secondOrderTangentSet_preimage_of_bound h0 hH hb
  obtain ⟨t, ht⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  rw [h0, h1, h2]
  exact ⟨t, ht, fun _ => 0, tendsto_const_nhds, .of_forall fun n => by simp⟩

private theorem strict_acceleration (hq : MFCQ g h x) (hx : x ∈ feasibleSet g h)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (hd : d ∈ linearizedCone g h x)
    (hi : ∀ i ∈ activeSet g x, ⟪gradient (g i) x, d⟫ = 0 →
      ⟪gradient (g i) x, p⟫ + directionalSecond (g i) x d < 0)
    (he : ∀ j, ⟪gradient (h j) x, p⟫ + directionalSecond (h j) x d = 0) :
    p ∈ secondOrderTangentSet (feasibleSet g h) x d := by
  obtain ⟨t, ht, v, hv, hE⟩ := equality_acceleration hh hx.2 hq.1 hd.2 he
  obtain ⟨ht₀, hpos⟩ := tendsto_nhdsWithin_iff.mp ht
  let y := fun n => x + t n • d + (t n ^ 2 / 2) • v n
  have hy : Tendsto y atTop (𝓝 x) := by
    simpa [y] using ((ht₀.smul_const d).const_add x).add (((ht₀.pow 2).div_const 2).smul hv)
  have hI : ∀ᶠ n in atTop, ∀ i, g i (y n) ≤ 0 := by
    refine eventually_all.mpr fun i => ?_
    rcases (hx.1 i).eq_or_lt with ha | ha
    · have hl := tendsto_parabolic_quotient (hg i) d ht hv
      simp only [ha, zero_add, ← inner_gradient_left] at hl
      rcases (hd.1 i ha).eq_or_lt with hz | hz
      · simp only [hz, smul_zero, sub_zero] at hl
        filter_upwards [hpos, hl.eventually_le_const (hi i ha hz)] with n (hn : 0 < t n) hn'
        exact nonpos_of_mul_nonpos_right hn' (by positivity : 0 < (t n ^ 2 / 2)⁻¹)
      · have hlim := ((ht₀.div_const 2).mul hl).add_const ⟪gradient (g i) x, d⟫
        rw [zero_div, zero_mul, zero_add] at hlim
        filter_upwards [hpos, hlim.eventually_le_const hz] with n (hn : 0 < t n) hn'
        change t n / 2 * ((t n ^ 2 / 2)⁻¹ * (g i (y n) - t n * ⟪gradient (g i) x, d⟫)) +
          ⟪gradient (g i) x, d⟫ ≤ 0 at hn'
        field_simp at hn'
        linarith
    · exact ((hg i).continuousAt.tendsto.comp hy).eventually_le_const ha
  exact ⟨t, ht, v, hv, (hI.and hE).mono fun _ h => h⟩

theorem MFCQ.exists_kkt_nonneg_of_critical (hq : MFCQ g h x) (hx : x ∈ feasibleSet g h)
    (hm : IsLocalMinOn f (feasibleSet g h) x) (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (hd : d ∈ criticalCone f g h x) :
    ∃ μ ν, KKT f g h x μ ν ∧ 0 ≤ lagrangianHessian f g h x μ ν d := by
  classical
  let I := {i | i ∈ activeSet g x ∧ ⟪gradient (g i) x, d⟫ = 0}
  let a := fun i => if i ∈ I then gradient (g i) x else 0
  let b : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i =>
    if i ∈ I then -directionalSecond (g i) x d else 0
  let c := fun j => gradient (h j) x
  let e : EuclideanSpace ℝ κ := WithLp.toLp 2 fun j => -directionalSecond (h j) x d
  let S := Mixed.polyhedron (rowMap a) b (rowMap c) e
  obtain ⟨w, hw, hw'⟩ := hq.2
  have hne : S.Nonempty := by
    obtain ⟨v, hv⟩ := hq.1 e.ofLp
    have hi : ∀ᶠ t : ℝ in atTop, ∀ i, ⟪a i, v + t • w⟫ ≤ b i := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : i ∈ I
      · have hneg : ⟪a i, w⟫ < 0 := by simpa [a, hi] using hw i hi.1
        filter_upwards [(tendsto_id.atTop_mul_const_of_neg hneg).eventually
          (eventually_le_atBot (b i - ⟪a i, v⟫))] with t ht
        rw [inner_add_right, real_inner_smul_right]
        exact le_sub_iff_add_le'.mp ht
      · exact .of_forall fun t => by simp [a, b, hi]
    obtain ⟨t, ht⟩ := hi.exists
    refine ⟨v + t • w, ht, PiLp.ext fun j => ?_⟩
    rw [rowMap_apply, inner_add_right, real_inner_smul_right, show ⟪c j, w⟫ = 0 from hw' j,
      mul_zero, add_zero]
    exact congr_fun hv j
  have hfd : fderiv ℝ f x d = 0 := by
    have ht := hq.posTangentConeAt_eq_linearizedCone hx (fun i => (hg i).differentiableAt two_ne_zero)
      (fun j => (hh j).of_le (by norm_num))
    exact le_antisymm (by rw [← inner_gradient_left]; exact hd.2)
      (hm.hasFDerivWithinAt_nonneg (hf.differentiableAt two_ne_zero).hasFDerivAt.hasFDerivWithinAt
        (ht.symm.subset hd.1))
  have hbound (v : X) (hv : v ∈ S) : ⟪-gradient f x, v⟫ ≤ directionalSecond f x d := by
    rw [inner_neg_left, inner_gradient_left, neg_le_iff_add_nonneg]
    have ht : Tendsto (fun t : ℝ => v + t • w) (𝓝[>] 0) (𝓝 v) := by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).smul_const w).const_add v
    apply ge_of_tendsto (tendsto_const_nhds.add (((fderiv ℝ f x).continuous.tendsto v).comp ht))
    filter_upwards [self_mem_nhdsWithin] with t (ht' : 0 < t)
    rw [add_comm]
    apply isLocalMinOn_secondOrder_nonneg hm hf hfd
    apply strict_acceleration hq hx hg hh hd.1
    · intro i hi hz
      have hi' : i ∈ I := ⟨hi, hz⟩
      have hle : ⟪gradient (g i) x, v⟫ ≤ -directionalSecond (g i) x d := by
        simpa [a, b, hi'] using (show ⟪a i, v⟫ ≤ b i from hv.1 i)
      rw [inner_add_right, real_inner_smul_right]
      linarith [mul_neg_of_pos_of_neg ht' (hw i hi)]
    · intro j
      have hje : ⟪gradient (h j) x, v⟫ = -directionalSecond (h j) x d :=
        congrArg (fun z : EuclideanSpace ℝ κ => z j) hv.2
      rw [inner_add_right, real_inner_smul_right, hw' j, mul_zero, add_zero, hje, neg_add_cancel]
  obtain ⟨u, v, hu, hs, hb⟩ := Mixed.affine_farkas hne hbound
  let μ := fun i => if i ∈ I then u i else 0
  refine ⟨μ, v.ofLp, ⟨hx, fun i => ite_nonneg (hu i) le_rfl, ?_, ?_⟩, ?_⟩
  · intro i
    by_cases hi : i ∈ I
    · exact mul_eq_zero_of_right _ hi.1
    · simp [μ, hi]
  · have hμ (i : ι) : μ i • gradient (g i) x = u i • a i := by
      by_cases hi : i ∈ I <;> simp [μ, a, hi]
    rw [add_assoc, add_comm, ← eq_neg_iff_add_eq_zero, ← hs, adjoint_rowMap_apply,
      adjoint_rowMap_apply]
    simp only [hμ, c]
  · have hμ (i : ι) : u i * b i = -(μ i * directionalSecond (g i) x d) := by
      by_cases hi : i ∈ I <;> simp [μ, b, hi]
    rw [lagrangianHessian_apply hf hg hh]
    simp only [PiLp.inner_apply, Real.inner_apply, hμ, e, mul_neg, Finset.sum_neg_distrib] at hb
    linarith

omit [FiniteDimensional ℝ X] in
theorem continuous_lagrangianHessian_multipliers (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) (d : X) :
    Continuous (fun q : (ι → ℝ) × (κ → ℝ) => lagrangianHessian f g h x q.1 q.2 d) := by
  simp_rw [lagrangianHessian_apply hf hg hh]
  refine Continuous.add (Continuous.add continuous_const (continuous_finsetSum _ ?_))
    (continuous_finsetSum _ ?_)
  · intro i _
    exact ((continuous_apply i).comp continuous_fst).mul continuous_const
  · intro j _
    exact ((continuous_apply j).comp continuous_snd).mul continuous_const

private theorem exists_max_nonneg {α : Type*} [TopologicalSpace α] {s : Set α} {u : α → ℝ}
    {q : α} (hs : IsCompact s) (hu : Continuous u) (hq : q ∈ s) (hp : 0 ≤ u q) :
    ∃ p ∈ s, 0 ≤ u p ∧ IsMaxOn u s p := by
  obtain ⟨p, hp', hmax⟩ := hs.exists_isMaxOn ⟨_, hq⟩ hu.continuousOn
  exact ⟨p, hp', hp.trans (hmax hq), hmax⟩

theorem MFCQ.exists_max_lagrangianHessian_nonneg (hq : MFCQ g h x)
    (hx : x ∈ feasibleSet g h) (hm : IsLocalMinOn f (feasibleSet g h) x)
    (hf : ContDiffAt ℝ 2 f x) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) (hd : d ∈ criticalCone f g h x) :
    ∃ p ∈ multiplierSet f g h x, 0 ≤ lagrangianHessian f g h x p.1 p.2 d ∧
      IsMaxOn (fun q => lagrangianHessian f g h x q.1 q.2 d) (multiplierSet f g h x) p := by
  obtain ⟨μ, ν, hk, hpos⟩ := hq.exists_kkt_nonneg_of_critical hx hm hf hg hh hd
  have hc := continuous_lagrangianHessian_multipliers hf hg hh d
  have hp : (μ, ν) ∈ multiplierSet f g h x := hk
  exact exists_max_nonneg (hq.isCompact_multiplierSet f) hc hp hpos

end Optimlib.NLP
