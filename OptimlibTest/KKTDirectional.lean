import Optimlib

set_option autoImplicit false

open Filter Optimlib Optimlib.NLP
open scoped RealInnerProductSpace Topology

namespace OptimlibTest.KKTDirectional

noncomputable section

local notation "Z" => ℝ × (Bool → ℝ) × (Empty → ℝ)

def g (i : Bool) (y : ℝ) : ℝ := if i then y - y ^ 2 else y - 1

def h : Empty → ℝ → ℝ := Empty.elim

def μ (i : Bool) : ℝ := if i then 1 else 0

def rhs (v a b : ℝ) : Z := (v, fun i => if i then a else b, 0)

def response (v a : ℝ) : Z := (a, fun i => if i then v + 2 * a else 0, 0)

private theorem grad (i : Bool) : gradient (g i) 0 = 1 := by
  rw [gradient_eq_deriv']
  cases i
  · exact ((hasDerivAt_id' (0 : ℝ)).sub_const 1).deriv
  · change deriv (fun y : ℝ => y - y ^ 2) 0 = 1
    simp

private theorem hess (u : ℝ) :
    fderiv ℝ (gradient (NLP.lagrangian Neg.neg g h μ 0)) 0 u = -2 * u := by
  have hl : NLP.lagrangian Neg.neg g h μ 0 = fun y => -(y ^ 2) := by
    funext y
    simp [NLP.lagrangian, g, μ]
    ring
  have hg : gradient (NLP.lagrangian Neg.neg g h μ 0) = fun y => -2 * y := by
    funext y
    rw [hl, gradient_eq_deriv', (hasDerivAt_pow 2 y).fun_neg.deriv]
    norm_num
  rw [hg, fderiv_eq_smul_deriv, ((hasDerivAt_id' (0 : ℝ)).const_mul (-2)).deriv]
  simp [mul_comm]

private theorem active : activeSet g 0 = {true} := by
  ext i
  cases i <;> norm_num [activeSet, g]

private theorem regular : LICQ g h 0 := by
  let : Subsingleton (activeSet g 0) := by rw [active]; infer_instance
  apply LinearIndependent.of_subsingleton (.inl ⟨true, by rw [active]; rfl⟩)
  exact (grad true).trans_ne one_ne_zero

private theorem kkt : KKT Neg.neg g h 0 μ 0 := by
  refine ⟨⟨fun i => ?_, fun j => j.elim⟩, fun i => ?_, fun i => ?_, ?_⟩
  · cases i <;> norm_num [g]
  · cases i <;> norm_num [μ]
  · cases i <;> norm_num [g, μ]
  · simp [μ, grad]
    simp [gradient_eq_deriv']

private theorem smooth (i : Bool) : ContDiffAt ℝ 2 (g i) 0 := by
  cases i
  · exact contDiffAt_id.sub contDiffAt_const
  · exact contDiffAt_id.sub (contDiffAt_id.pow 2)

private theorem curvature : StrongSOSC Neg.neg g h 0 μ 0 := by
  intro u hu _ hne
  have hz := hu true one_pos
  rw [grad, Real.inner_apply, one_mul] at hz
  exact (hne hz).elim

theorem signed_derivative (v a b : ℝ) :
    DirectionalKKT Neg.neg g h 0 μ 0 (rhs v a b) (response v a) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun j => j.elim, ?_⟩
  · rw [active, Set.mem_singleton_iff] at hi
    simp [hi, μ]
  · cases i <;> norm_num [μ] at hi
    rw [grad]
    simp [rhs, response]
  · cases i <;> simp [active, response] at hi ⊢
  · rw [hess]
    simp [grad, rhs, response]

theorem negative_normal_curvature :
    StrongSOSC Neg.neg g h 0 μ 0 ∧
      ⟪fderiv ℝ (gradient (NLP.lagrangian Neg.neg g h μ 0)) 0 1, (1 : ℝ)⟫ < 0 ∧
      DirectionalKKT Neg.neg g h 0 μ 0 (rhs 0 (-1) 5) (response 0 (-1)) ∧
      (response 0 (-1)).2.1 true < 0 ∧
      DirectionalKKT Neg.neg g h 0 μ 0 (rhs 0 1 (-5)) (response 0 1) ∧
      0 < (response 0 1).2.1 true := by
  refine ⟨curvature, ?_, signed_derivative .., ?_, signed_derivative .., ?_⟩
  · rw [hess]
    norm_num
  · norm_num [response]
  · norm_num [response]

theorem inactive_row :
    ∃ S : Z → Z, S 0 = (0, μ, 0) ∧ (∀ᶠ r in 𝓝 0, KKTSystem Neg.neg g h r (S r)) ∧
      ∀ v a b, minimizers
          (quadraticObjective (fderiv ℝ (gradient (NLP.lagrangian Neg.neg g h μ 0)) 0) v)
          (directionalQPFeasible g h 0 μ (rhs v a b)) = {a} ∧
        Tendsto (fun p : ℝ × Z => p.1⁻¹ • (S (p.1 • p.2) - S 0))
          (𝓝[>] 0 ×ˢ 𝓝 (rhs v a b)) (𝓝 (response v a)) := by
  obtain ⟨S, hs, ⟨_, _, hu, _, _, _, he⟩, hd⟩ := regular.exists_directionalKKT_branch
    kkt contDiffAt_id.neg smooth (fun j => j.elim) curvature
  refine ⟨S, hs, ?_, fun v a b => ⟨?_, (hd _ _).mp (signed_derivative ..)⟩⟩
  · filter_upwards [hu] with r hr
    exact ((he r hr _).mpr rfl).2
  · exact (signed_derivative v a b).minimizers kkt contDiffAt_id.neg smooth
      (fun j => j.elim) curvature

local notation "Y" => ℝ × EuclideanSpace ℝ Unit

def project (z : Z) : Y := (z.1, WithLp.toLp 2 fun _ => z.2.1 true)

def activeRow (y : ℝ) : EuclideanSpace ℝ Unit := WithLp.toLp 2 fun _ => g true y

theorem strict_compressed_inverse :
    let p := project (0, μ, 0)
    let J := kktBlock (fderiv ℝ activeRow 0) (sqpHessian Neg.neg activeRow p)
    ∃ S : Y → Y, S 0 = p ∧ ContDiffAt ℝ 1 S 0 ∧ HasStrictFDerivAt S J.inverse 0 ∧
      (∀ᶠ r in 𝓝 0, PerturbedKKT Set.univ (sqpResidual Neg.neg activeRow) r (S r)) ∧
      ∀ d, ∃! w, DirectionalKKT Neg.neg g h 0 μ 0 d w ∧ J.inverse (project d) = project w := by
  intro p J
  have ha : ContDiffAt ℝ 2 activeRow 0 := (contDiffAt_piLp 2).mpr fun _ => smooth true
  have hA : fderiv ℝ activeRow 0 = rowMap (fun _ : Unit => gradient (g true) 0) :=
    (hasFDerivAt_sqpRows (h := fun _ : Unit => g true)
      (fun _ => ((smooth true).differentiableAt two_ne_zero).hasGradientAt)).fderiv
  have hs : Function.Surjective (fderiv ℝ activeRow 0) := by
    rw [hA, surjective_rowMap_iff]
    exact LinearIndependent.of_subsingleton () ((grad true).trans_ne one_ne_zero)
  have hz : sqpResidual Neg.neg activeRow p = 0 := by
    refine Prod.ext ?_ (PiLp.ext fun _ => ?_)
    · change gradient (Neg.neg : ℝ → ℝ) 0 + (fderiv ℝ activeRow 0).adjoint p.2 = 0
      rw [hA, adjoint_rowMap_apply]
      simp [p, project, μ, grad]
      simp [gradient_eq_deriv']
    · change g true 0 = 0
      simp [g]
  have hp (u : ℝ) (hu : fderiv ℝ activeRow 0 u = 0) (hne : u ≠ 0) :
      0 < ⟪sqpHessian Neg.neg activeRow p u, u⟫ := by
    have he := congrArg (fun y : EuclideanSpace ℝ Unit => y ()) hu
    rw [hA, rowMap_apply, grad, Real.inner_apply, one_mul] at he
    exact (hne he).elim
  have hL : sqpLagrangian Neg.neg activeRow p.2 = NLP.lagrangian Neg.neg g h μ 0 := by
    funext y
    simp [sqpLagrangian, NLP.lagrangian, PiLp.inner_apply, p, project, μ, activeRow]
  obtain ⟨S, hS, hc, hd, _, _, he⟩ := exists_contDiff_perturbedKKT (I := Set.univ) (p := p)
    contDiffAt_id.neg ha hz (fun _ _ => one_pos) hs hp
  refine ⟨S, hS, hc, hd, he.mono (fun _ hr => ((hr _).mpr rfl).2), fun d => ?_⟩
  obtain ⟨w, hw, hu⟩ := regular.existsUnique_directionalKKT kkt contDiffAt_id.neg smooth
    (fun j => j.elim) curvature d
  refine ⟨w, ⟨hw, ?_⟩, fun _ hy => hu _ hy.1⟩
  apply (isInvertible_kktBlock hs hp).inverse_apply_eq.mpr
  rw [kktBlock_apply, hA, adjoint_rowMap_apply, sqpHessian, hL]
  have hi := hw.2.2.1 false (by simp [active])
  refine Prod.ext ?_ (PiLp.ext fun _ => (hw.2.1 true one_pos).symm)
  simpa [p, project, hi] using hw.2.2.2.2.symm

theorem dependent_rows :
    let f := fun y : ℝ => y ^ 2
    let G := fun _ : Bool => (id : ℝ → ℝ)
    KKT f G h 0 0 0 ∧ StrongSOSC f G h 0 0 0 ∧ ¬ LICQ G h 0 ∧
      ¬ ∃! w, DirectionalKKT f G h 0 0 0 (1, 0, 0) w := by
  intro f G
  have hk : KKT f G h 0 0 0 := by
    refine ⟨⟨fun _ => le_rfl, fun j => j.elim⟩, fun _ => le_rfl, fun _ => zero_mul _, ?_⟩
    simp [gradient_eq_deriv', f]
  have hf : ContDiffAt ℝ 2 f 0 := contDiffAt_id.pow 2
  have hp : StrongSOSC f G h 0 0 0 := by
    intro u _ _ hu
    rw [lagrangianHessian_apply hf (fun _ => contDiffAt_id) (fun j => j.elim)]
    have he : directionalSecond f 0 u = (2 : ℝ) * u ^ 2 := by
      rw [← iteratedDeriv_two_line hf]
      simp [f, mul_pow]
    simpa [he] using mul_pos zero_lt_two (sq_pos_of_ne_zero hu)
  have hn : ¬ ∃! w, DirectionalKKT f G h 0 0 0 (1, 0, 0) w := by
    let m := fun b i : Bool => if i = b then (1 : ℝ) else 0
    have hd (b : Bool) : DirectionalKKT f G h 0 0 0 (1, 0, 0) (0, m b, 0) := by
      refine ⟨fun i _ _ => ⟨by simp, ite_nonneg zero_le_one le_rfl, by simp⟩,
        fun i hi => (lt_irrefl _ hi).elim, fun i hi => (hi rfl).elim, fun j => j.elim, ?_⟩
      cases b <;> simp [m, G, gradient_eq_deriv']
    intro hu
    exact one_ne_zero (congrArg (fun w : Z => w.2.1 true) (hu.unique (hd true) (hd false)))
  exact ⟨hk, hp, fun hq => hn (hq.existsUnique_directionalKKT hk hf (fun _ => contDiffAt_id)
    (fun j => j.elim) hp _), hn⟩

end

end OptimlibTest.KKTDirectional

#print axioms Optimlib.exists_lipschitz_perturbedKKT_block
#print axioms Optimlib.NLP.inner_fderiv_gradient
#print axioms Optimlib.NLP.DirectionalKKT
#print axioms Optimlib.NLP.LICQ.exists_lipschitz_directionalKKT
#print axioms Optimlib.NLP.LICQ.existsUnique_directionalKKT
#print axioms Optimlib.NLP.DirectionalKKT.smul
#print axioms Optimlib.NLP.directionalQPFeasible
#print axioms Optimlib.NLP.DirectionalKKT.minimizers
#print axioms Optimlib.NLP.LICQ.mem_minimizers_iff_directionalKKT
#print axioms Optimlib.NLP.DirectionalKKT.tendsto
#print axioms Optimlib.NLP.LICQ.exists_directionalKKT_branch
#print axioms OptimlibTest.KKTDirectional.signed_derivative
#print axioms OptimlibTest.KKTDirectional.negative_normal_curvature
#print axioms OptimlibTest.KKTDirectional.inactive_row
#print axioms OptimlibTest.KKTDirectional.strict_compressed_inverse
#print axioms OptimlibTest.KKTDirectional.dependent_rows
