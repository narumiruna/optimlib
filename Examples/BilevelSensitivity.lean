import Optimlib

set_option autoImplicit false

open Filter Set Topology

namespace Optimlib.Examples.BilevelSensitivity

open NLP

noncomputable section

def response (r : ℝ) : ℝ × ℝ := (min r 0, max (-2 * r) 0)

theorem lower_solution (r : ℝ) :
    minimizers (fun x : ℝ => x ^ 2) (Iic r) = {(response r).1} := by
  ext x
  rw [mem_minimizers_iff, isMinOn_iff, mem_singleton_iff]
  simp only [mem_Iic, response]
  rcases le_total r 0 with hr | hr
  · rw [min_eq_left hr]
    constructor
    · rintro ⟨hx, hm⟩
      by_contra hn
      have h := lt_of_le_of_ne hx hn
      nlinarith [hm r le_rfl]
    · rintro rfl
      exact ⟨le_rfl, fun y hy => by nlinarith⟩
  · rw [min_eq_right hr]
    constructor
    · rintro ⟨_, hm⟩
      nlinarith [hm 0 hr]
    · rintro rfl
      exact ⟨hr, fun y _ => by nlinarith⟩

def objective (_ : ℝ) : ℝ → ℝ := fun x => x ^ 2

def bound (r : ℝ) (_ : Unit) : ℝ → ℝ := fun x => x - r

def noEq (_ : ℝ) : Empty → ℝ → ℝ := Empty.elim

local notation "Z" => ℝ × (Unit → ℝ) × (Empty → ℝ)

def state (r : ℝ) : Z := ((response r).1, fun _ => (response r).2, 0)

theorem lower_kkt (r : ℝ) :
    KKT (objective r) (bound r) (noEq r) (state r).1 (state r).2.1 (state r).2.2 := by
  rw [← kktSystem_zero_iff]
  unfold KKTSystem state response objective bound
  rcases le_total r 0 with hr | hr
  · simp [gradient_eq_deriv', min_eq_left hr, max_eq_left (show 0 ≤ -(2 * r) by linarith)]
    linarith
  · simp [gradient_eq_deriv', hr]

private theorem residual_eq (q : ℝ × Z) :
    parametricKKTResidual objective bound noEq q =
      (2 * q.2.1 + q.2.2.1 (), fun _ => q.2.1 - q.1, 0) := by
  unfold parametricKKTResidual objective bound
  refine Prod.ext ?_ (Prod.ext rfl (funext fun j => j.elim))
  simp [gradient_eq_deriv']

private def residualMap : (ℝ × Z) →L[ℝ] Z :=
  LinearMap.toContinuousLinearMap {
    toFun := parametricKKTResidual objective bound noEq
    map_add' := fun p q => by
      rw [residual_eq, residual_eq, residual_eq]
      exact Prod.ext (by simp; ring) (Prod.ext (funext fun _ => by simp; ring) (by simp))
    map_smul' := fun a p => by
      simp only [RingHom.id_apply, residual_eq]
      exact Prod.ext (by simp; ring) (Prod.ext (funext fun _ => by simp; ring) (by simp)) }

private theorem directional (d : ℝ) :
    DirectionalKKT (objective 0) (bound 0) (noEq 0) 0 0 0 (-residualMap (d, 0)) (state d) := by
  have hL : gradient (NLP.lagrangian (objective 0) (bound 0) (noEq 0) 0 0) =
      ⇑((2 : ℝ) • (ContinuousLinearMap.id ℝ ℝ)) := by
    funext x
    unfold NLP.lagrangian objective
    simp [gradient_eq_deriv']
  have hR : residualMap (d, 0) = (0, fun _ => -d, 0) := by
    change parametricKKTResidual objective bound noEq (d, 0) = _
    simp [residual_eq]
  rw [DirectionalKKT, hL, ContinuousLinearMap.fderiv, hR]
  unfold bound state response
  rcases le_total d 0 with hd | hd
  · simp [activeSet, gradient_eq_deriv', min_eq_left hd,
      max_eq_left (show 0 ≤ -(2 * d) by linarith)]
    linarith
  · simp [activeSet, gradient_eq_deriv', hd]

private def readout : Z →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z.1, z.2.1 ())
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem response_directional (d : ℝ) : HasHadamardDerivAt response 0 d (response d) := by
  have hq : LICQ (bound 0) (noEq 0) 0 := by
    apply LinearIndependent.of_subsingleton (.inl ⟨(), show bound 0 () 0 = 0 from sub_self _⟩)
    change gradient (bound 0 ()) 0 ≠ 0
    unfold bound
    simp [gradient_eq_deriv']
  have hk : KKT (objective 0) (bound 0) (noEq 0) 0 0 0 := by
    simpa [state, response] using! lower_kkt 0
  have hf : ContDiffAt ℝ 2 (objective 0) 0 := contDiffAt_id.pow 2
  have hg : ∀ i, ContDiffAt ℝ 2 (bound 0 i) 0 := fun _ => contDiffAt_id.sub contDiffAt_const
  have hh : ∀ j, ContDiffAt ℝ 2 (noEq 0 j) 0 := fun j => j.elim
  have hp : StrongSOSC (objective 0) (bound 0) (noEq 0) 0 0 0 := by
    intro v _ _ hv
    rw [lagrangianHessian_apply hf hg hh]
    have he : directionalSecond (objective 0) 0 v = 2 * v ^ 2 := by
      rw [← iteratedDeriv_two_line hf]
      simp [objective, mul_pow]
    simpa [he] using mul_pos zero_lt_two (sq_pos_of_ne_zero hv)
  have hR : HasStrictFDerivAt (parametricKKTResidual objective bound noEq)
      residualMap (0, 0, 0, 0) := residualMap.hasStrictFDerivAt
  obtain ⟨T, _, _, ⟨V, hv, he⟩, hd⟩ :=
    hq.exists_hadamard_parameterizedKKT hk hf hg hh hp hR
  have hc : Tendsto state (𝓝 0) (𝓝 (0, 0, 0)) := by
    have h : Continuous state := by unfold state response; fun_prop
    simpa [state, response] using! h.tendsto 0
  have heq : T =ᶠ[𝓝 0] state := by
    filter_upwards [he, hc.eventually hv] with y hy hyV
    exact ((hy _).mp ⟨hyV, lower_kkt y⟩).symm
  have ht := ((hd _ _).mp (directional d)).congr_of_eventuallyEq heq
  exact (hasHadamardDerivAt_of_hasFDerivAt (x := state 0) readout.hasFDerivAt (state d)).comp ht

theorem response_positive {d : ℝ} (hd : 0 < d) :
    HasHadamardDerivAt response 0 d (0, 0) := by
  have h : response d = (0, 0) := Prod.ext (min_eq_right hd.le)
    (max_eq_right (by linarith : -2 * d ≤ 0))
  rw [← h]
  exact response_directional d

theorem response_negative {d : ℝ} (hd : d < 0) :
    HasHadamardDerivAt response 0 d (d, -2 * d) := by
  have h : response d = (d, -2 * d) := Prod.ext (min_eq_left hd.le)
    (max_eq_left (by linarith : 0 ≤ -2 * d))
  rw [← h]
  exact response_directional d

theorem response_zero : HasHadamardDerivAt response 0 0 (0, 0) := by
  simpa [response] using response_directional 0

theorem not_additive : response (1 + -1) ≠ response 1 + response (-1) := by
  norm_num [response, Prod.ext_iff]

theorem not_differentiable : ¬ DifferentiableAt ℝ response 0 := by
  intro h
  have he (d : ℝ) : response d = fderiv ℝ response 0 d :=
    (response_directional d).unique (hasHadamardDerivAt_of_hasFDerivAt h.hasFDerivAt d)
  exact not_additive (by rw [he, map_add, ← he, ← he])

def loss {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] : ℝ × ℝ × X →L[ℝ] ℝ :=
  .fst ℝ ℝ (ℝ × X) + (2 : ℝ) •
    ((ContinuousLinearMap.fst ℝ ℝ X).comp (.snd ℝ ℝ (ℝ × X)))

def upper (r : ℝ) := r + 2 * (response r).1

theorem upper_directional (d : ℝ) :
    HasHadamardDerivAt upper 0 d (d + 2 * min d 0) :=
  (response_directional d).bilevel (loss (X := ℝ)).hasFDerivAt

theorem upper_switch : HasHadamardDerivAt upper 0 1 1 ∧
    HasHadamardDerivAt upper 0 (-1) (-3) := by
  constructor
  · simpa using upper_directional 1
  · convert upper_directional (-1) using 1
    norm_num

local notation "Line" => EuclideanSpace ℝ Unit
local notation "Y" => ℝ × Line

def line : ℝ →L[ℝ] Line := rowMap (fun _ => 1)

def row (r : ℝ) : ℝ → Line := fun x => line (x - r)

def activeRay : ℝ →L[ℝ] Y :=
  (ContinuousLinearMap.id ℝ ℝ).prod ((-2 : ℝ) • line)

def activeResidual : (ℝ × Y) →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap {
    toFun := fun q => (2 * q.2.1 + q.2.2 (), line (q.2.1 - q.1))
    map_add' := fun p q => Prod.ext (by simp; ring) (by simp; abel)
    map_smul' := fun a p => Prod.ext (by simp; ring) (by
      change line (a • p.2.1 - a • p.1) = a • line (p.2.1 - p.1)
      rw [← smul_sub, map_smul]) }

private theorem row_deriv (r x : ℝ) : HasFDerivAt (row r) line x := by
  unfold row
  simp_rw [map_sub]
  exact line.hasFDerivAt.sub_const _

private theorem active_formula (r : ℝ) :
    (fun z => activeResidual (r, z)) = sqpResidual (objective r) (row r) := by
  funext z
  rw [sqpResidual, (row_deriv r z.1).fderiv]
  refine Prod.ext ?_ rfl
  change 2 * z.1 + z.2 () = _
  unfold objective line
  simp [gradient_eq_deriv', adjoint_rowMap_apply]

private theorem active_zero (r : ℝ) : activeResidual (r, activeRay r) = 0 := by
  change (2 * r + (-2 : ℝ) * line r (), line (r - r)) = (0 : Y)
  simp [line, Prod.ext_iff]

def activeBlock (r : ℝ) : Y →L[ℝ] Y :=
  kktBlock (fderiv ℝ (row r) r) (sqpHessian (objective r) (row r) (activeRay r))

def partialR : ℝ →L[ℝ] Y := activeResidual.comp (.inl ℝ ℝ Y)

theorem active_implicit {r : ℝ} (hr : r < 0) :
    (activeBlock r).IsInvertible ∧ kktJVP (activeBlock r) partialR = activeRay := by
  have hh : ContDiffAt ℝ 2 (row r) r := by unfold row; fun_prop
  have hz : sqpResidual (objective r) (row r) (activeRay r) = 0 := by
    rw [← active_formula]
    exact active_zero r
  have hn (s : ℝ) (hs : s < 0) : ∀ i ∈ (univ : Set Unit), 0 < (activeRay s).2 i := by
    intro i _
    change 0 < (-2 : ℝ) * line s i
    simp [line]
    linarith
  have hs : Function.Surjective (fderiv ℝ (row r) r) := by
    rw [(row_deriv r r).fderiv]
    exact fun u => ⟨u (), PiLp.ext fun i => by cases i; simp [line]⟩
  have hp (u : ℝ) (hu : fderiv ℝ (row r) r u = 0) (hne : u ≠ 0) : False := by
    rw [(row_deriv r r).fderiv] at hu
    exact hne (by simpa [line] using congrArg (fun w : Line => w ()) hu)
  obtain ⟨hi, T, _, ht, V, hv, he⟩ := exists_strictFDerivAt_parameterizedKKT
    (θ := r) (G := fun y z => activeResidual (y, z)) (contDiffAt_id.pow 2) hh hz
    (hn r hr) hs (fun u hu hne => (hp u hu hne).elim) (active_formula r)
    activeResidual.hasStrictFDerivAt
  have h : T =ᶠ[𝓝 r] activeRay := by
    filter_upwards [he, activeRay.continuous.continuousAt hv, gt_mem_nhds hr] with y hy hyV hy0
    apply Eq.symm
    refine (hy _).mp ⟨hyV, ?_⟩
    rw [PerturbedKKT, active_zero]
    exact ⟨rfl, fun i => ⟨fun h => ⟨le_rfl, (hn y hy0 i h).le, by simp⟩, fun _ => rfl⟩⟩
  exact ⟨hi, (ht.congr_of_eventuallyEq h).hasFDerivAt.unique activeRay.hasFDerivAt⟩

theorem response_active {r : ℝ} (hr : r < 0) :
    HasDerivAt response (1, -2) r := by
  let C : Y →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ Line).prod
    (line.adjoint.comp (.snd ℝ ℝ Line))
  have hd : HasFDerivAt activeRay (kktJVP (activeBlock r) partialR) r := by
    rw [(active_implicit hr).2]
    exact activeRay.hasFDerivAt
  have he : response =ᶠ[𝓝 r] C ∘ activeRay := by
    filter_upwards [gt_mem_nhds hr] with y hy
    refine Prod.ext (min_eq_left hy.le) ?_
    change max (-2 * y) 0 = line.adjoint ((-2 : ℝ) • line y)
    rw [max_eq_left (by linarith)]
    simp [line, adjoint_rowMap_apply]
  have h := ((C.hasFDerivAt.comp r hd).congr_of_eventuallyEq he).hasDerivAt
  rw [(active_implicit hr).2] at h
  convert h using 1
  change ((1, -2) : ℝ × ℝ) = (1, line.adjoint ((-2 : ℝ) • line 1))
  simp [line, adjoint_rowMap_apply]

def reverseDerivative (r : ℝ) : StrongDual ℝ ℝ :=
  loss.comp (.inl ℝ ℝ Y) + kktVJP (activeBlock r) partialR (loss.comp (.inr ℝ ℝ Y))

theorem upper_implicit {r : ℝ} (hr : r < 0) : HasFDerivAt upper (reverseDerivative r) r := by
  have h : HasFDerivAt activeRay (kktJVP (activeBlock r) partialR) r := by
    rw [(active_implicit hr).2]
    exact activeRay.hasFDerivAt
  apply (hasFDerivAt_bilevel_kktVJP h (loss (X := Line)).hasFDerivAt).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hr] with y hy
  change y + 2 * min y 0 = y + 2 * y
  rw [min_eq_left hy.le]

theorem upper_direct {r : ℝ} (hr : r < 0) : HasDerivAt upper 3 r := by
  have hd : HasDerivAt (fun y : ℝ => 3 * y) 3 r := by
    simpa using (hasDerivAt_id' r).const_mul (3 : ℝ)
  apply hd.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hr] with y hy
  simp only [upper, response, min_eq_left hy.le]
  ring

theorem upper_smooth_agree {r : ℝ} (hr : r < 0) : reverseDerivative r 1 = 3 :=
  (upper_implicit hr).hasDerivAt.unique (upper_direct hr)

theorem upper_inactive {r : ℝ} (hr : 0 < r) : HasDerivAt upper 1 r := by
  apply (hasDerivAt_id' r).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with y hy
  simp [upper, response, hy.le]

end

end Optimlib.Examples.BilevelSensitivity

#print axioms Optimlib.Examples.BilevelSensitivity.lower_solution
#print axioms Optimlib.Examples.BilevelSensitivity.lower_kkt
#print axioms Optimlib.Examples.BilevelSensitivity.response_directional
#print axioms Optimlib.Examples.BilevelSensitivity.response_positive
#print axioms Optimlib.Examples.BilevelSensitivity.response_negative
#print axioms Optimlib.Examples.BilevelSensitivity.response_zero
#print axioms Optimlib.Examples.BilevelSensitivity.not_additive
#print axioms Optimlib.Examples.BilevelSensitivity.not_differentiable
#print axioms Optimlib.Examples.BilevelSensitivity.upper_directional
#print axioms Optimlib.Examples.BilevelSensitivity.upper_switch
#print axioms Optimlib.Examples.BilevelSensitivity.active_implicit
#print axioms Optimlib.Examples.BilevelSensitivity.response_active
#print axioms Optimlib.Examples.BilevelSensitivity.upper_implicit
#print axioms Optimlib.Examples.BilevelSensitivity.upper_direct
#print axioms Optimlib.Examples.BilevelSensitivity.upper_smooth_agree
#print axioms Optimlib.Examples.BilevelSensitivity.upper_inactive
