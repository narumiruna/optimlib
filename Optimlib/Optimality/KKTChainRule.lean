module

public import Optimlib.Analysis.HadamardDerivative
public import Optimlib.Optimality.KKTDirectional

@[expose] public section

set_option autoImplicit false

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Optimlib

variable {P Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] {θ : P} {p : Z} {B : P →L[ℝ] Z} {Δ : P × Z → Z}

private theorem localization_add_residual [CompleteSpace P] [CompleteSpace Z]
    {S : Z → Z} {K : ℝ≥0} (hl : LipschitzWith K S) (hs : S 0 = p)
    (hz : Δ (θ, p) = 0) (hd : HasStrictFDerivAt Δ (B.comp (.fst ℝ P Z)) (θ, p)) :
    HasLipschitzLocalization (fun y z => z = S (-Δ (y, z))) θ p := by
  let L := B.comp (.fst ℝ P Z)
  let G : P × Z → P × Z := fun w => (0, Δ w - (L w - B θ))
  let M : P × Z → P × Z := fun q => (q.1, S q.2)
  let R : P → P × Z := fun y => (y, B θ - B y)
  have hg : HasStrictFDerivAt G (0 : P × Z →L[ℝ] P × Z) (θ, p) := by
    have h := hd.fun_sub (L.hasStrictFDerivAt.sub_const (B θ))
    rw [show B.comp (.fst ℝ P Z) - L = 0 from sub_self L] at h
    exact (hasStrictFDerivAt_const (0 : P) _).prodMk h
  have hm := (ContinuousLinearMap.fst ℝ P Z).lipschitzWith.prodMk
    (hl.comp (ContinuousLinearMap.snd ℝ P Z).lipschitzWith)
  have h0 : M (R θ - G (θ, p)) = (θ, p) := by simp [M, R, G, L, hz, hs]
  have hr := LipschitzWith.id.prodMk ((LipschitzWith.const (B θ)).sub B.lipschitzWith)
  obtain ⟨T, ht, C, U, hu, V, hv, hlT, he⟩ :=
    lipschitzLocalization_of_strict_remainder (S := M) hm hg h0
  have hT := (ContinuousLinearMap.snd ℝ P Z).lipschitzWith.comp_lipschitzOnWith
    (hlT.comp hr.lipschitzOnWith (mapsTo_preimage R U))
  let A := fun y => (T (R y)).2
  have ha : A θ = p := congrArg Prod.snd ht
  have hu' : R ⁻¹' U ∈ 𝓝 θ := hr.continuous.continuousAt hu
  have hc : Tendsto A (𝓝 θ) (𝓝 p) := ha ▸ (hT.continuousOn.continuousAt hu').tendsto
  rw [nhds_prod_eq] at hv
  obtain ⟨D, hD, W, hw, hV⟩ := mem_prod_iff.mp hv
  refine ⟨A, ha, _, R ⁻¹' U ∩ (D ∩ A ⁻¹' W), inter_mem hu' (inter_mem hD (hc hw)), W, hw,
    hT.mono inter_subset_left, fun y hy z => ?_⟩
  have ht' := ((he (R y) hy.1 _).mpr rfl).2
  have hfst : (T (R y)).1 = y := by
    simpa [M, R, G] using congrArg Prod.fst ht'
  have hyz : (y, z) = M (R y - G (y, z)) ↔ z = S (-Δ (y, z)) := by
    simp [M, R, G, L, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  constructor
  · rintro ⟨hw', hz⟩
    exact congrArg Prod.snd ((he (R y) hy.1 _).mp ⟨hV ⟨hy.2.1, hw'⟩, hyz.mpr hz⟩)
  · intro heq
    exact ⟨heq.symm ▸ hy.2.2, hyz.mp ((he (R y) hy.1 _).mpr (Prod.ext hfst.symm heq)).2⟩

theorem exists_parameterized_response [CompleteSpace P] [FiniteDimensional ℝ Z]
    {Q : Z → Z → Prop} {S : Z → Z} (hs : S 0 = p) (hl : LocallyLipschitzAt S 0)
    (he : ∃ V ∈ 𝓝 p, ∀ᶠ r in 𝓝 0, ∀ z, z ∈ V ∧ Q r z ↔ z = S r)
    (hz : Δ (θ, p) = 0) (hd : HasStrictFDerivAt Δ (B.comp (.fst ℝ P Z)) (θ, p)) :
    ∃ R : P → Z, R θ = 0 ∧ HasStrictFDerivAt R (-B) θ ∧ LocallyLipschitzAt (S ∘ R) θ ∧
      ∃ V ∈ 𝓝 p, ∀ᶠ y in 𝓝 θ, ∀ z, z ∈ V ∧ Q (-Δ (y, z)) z ↔ z = S (R y) := by
  obtain ⟨K, U, hu, huS⟩ := hl
  obtain ⟨A, ha, hsa⟩ := huS.extend_finite_dimension
  have h0 : A 0 = p := (hsa (mem_of_mem_nhds hu)).symm.trans hs
  obtain ⟨V, hv, he⟩ := he
  have hc : Tendsto (-Δ) (𝓝 (θ, p)) (𝓝 0) := by
    simpa only [Pi.neg_apply, hz, neg_zero] using hd.continuousAt.neg.tendsto
  have hloc : HasLipschitzLocalization (fun y z => Q (-Δ (y, z)) z) θ p := by
    apply (localization_add_residual ha h0 hz hd).congr
    filter_upwards [hc.eventually he, hc.eventually hu, prod_mem_nhds univ_mem hv]
      with ⟨y, z⟩ hg hr h
    change z = A ((-Δ) (y, z)) ↔ _
    rw [← hsa hr, ← hg]
    exact and_iff_right h.2
  obtain ⟨T, ht, C, D, hD, W, hW, hT, hg⟩ := hloc
  let F : P → P × Z := fun y => (y, T y)
  let R : P → Z := fun y => -Δ (F y)
  have hf : Tendsto F (𝓝 θ) (𝓝 (θ, p)) :=
    tendsto_id.prodMk_nhds (ht ▸ (hT.continuousOn.continuousAt hD).tendsto)
  have hr : HasStrictFDerivAt R (-B) θ := by
    have h : HasStrictFDerivAt (fun y => Δ (F y)) B θ := by
      apply hasStrictFDerivAt_iff_isLittleO.mpr
      apply (hd.isLittleO.comp_tendsto (hf.prodMap_nhds hf)).trans_isBigO
      apply Asymptotics.IsBigO.of_bound (max 1 C : ℝ≥0)
      filter_upwards [prod_mem_nhds hD hD] with q hq
      simpa only [dist_eq_norm] using!
        (LipschitzWith.id.lipschitzOnWith.prodMk hT).dist_le_mul _ hq.1 _ hq.2
    exact h.neg
  have hr0 : R θ = 0 := by simp [R, F, ht, hz]
  obtain ⟨L, H, hh, hL⟩ := hr.exists_lipschitzOnWith
  have hU : R ⁻¹' U ∈ 𝓝 θ := (hr0 ▸ hr.continuousAt.tendsto : Tendsto R (𝓝 θ) (𝓝 0)) hu
  refine ⟨R, hr0, hr, ⟨_, H ∩ R ⁻¹' U, inter_mem hh hU,
    huS.comp (hL.mono inter_subset_left) (fun _ h => h.2)⟩, W, hW, ?_⟩
  filter_upwards [hD, (hc.comp hf).eventually he, hf.eventually (prod_mem_nhds univ_mem hv)]
    with y hy hR hyV
  have h : T y = S (R y) := (hR _).mp ⟨hyV.2, ((hg y hy _).mpr rfl).2⟩
  intro z
  rw [hg y hy, h]

theorem hasStrictFDerivAt_residual_difference {F : P × Z → Z} {L : P × Z →L[ℝ] Z}
    (hf : HasStrictFDerivAt F L (θ, p)) :
    HasStrictFDerivAt (fun q => F q - F (θ, q.2))
      ((L.comp (.inl ℝ P Z)).comp (.fst ℝ P Z)) (θ, p) := by
  let A := ContinuousLinearMap.snd ℝ P Z
  have hg := (hasStrictFDerivAt_const θ (θ, p)).prodMk (A.hasStrictFDerivAt (𝕜 := ℝ))
  have h := hf.fun_sub (hf.comp (θ, p) (f := fun q : P × Z => (θ, q.2)) hg)
  have he : L - L.comp ((0 : P × Z →L[ℝ] P).prod A) =
      (L.comp (.inl ℝ P Z)).comp (.fst ℝ P Z) := by
    apply ContinuousLinearMap.ext
    intro q
    change L q - L (0, q.2) = L (q.1, 0)
    rw [← map_sub]
    exact congrArg L (Prod.ext (sub_zero _) (sub_self _))
  rwa [he] at h

section LinearSolves

variable {J : Z →L[ℝ] Z} {w a : StrongDual ℝ Z}

noncomputable def kktJVP (J : Z →L[ℝ] Z) (B : P →L[ℝ] Z) : P →L[ℝ] Z :=
  J.inverse.comp (-B)

noncomputable def kktVJP (J : Z →L[ℝ] Z) (B : P →L[ℝ] Z) (w : StrongDual ℝ Z) :
    StrongDual ℝ P :=
  -((w.comp J.inverse).comp B)

theorem kktJVP_eq_iff (hi : J.IsInvertible) {d : P} {v : Z} :
    kktJVP J B d = v ↔ J v = -B d := by
  rw [kktJVP, ContinuousLinearMap.comp_apply, hi.inverse_apply_eq, eq_comm]
  rfl

theorem existsUnique_kktVJP_solve (hi : J.IsInvertible) (w : StrongDual ℝ Z) :
    ∃! a : StrongDual ℝ Z, a.comp J = w := by
  refine ⟨w.comp J.inverse, ContinuousLinearMap.ext fun z => ?_, fun a ha => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, hi.inverse_apply_self]
  · rw [← ha]
    exact ContinuousLinearMap.ext fun z => by
      simp only [ContinuousLinearMap.comp_apply, hi.self_apply_inverse]

theorem kktVJP_of_solve (hi : J.IsInvertible) (ha : a.comp J = w) :
    kktVJP J B w = -(a.comp B) := by
  rw [kktVJP, ← ha]
  exact ContinuousLinearMap.ext fun d => by
    change -a (J (J.inverse (B d))) = -a (B d)
    rw [hi.self_apply_inverse]

theorem kktVJP_apply (J : Z →L[ℝ] Z) (B : P →L[ℝ] Z) (w : StrongDual ℝ Z) (d : P) :
    kktVJP J B w d = w (kktJVP J B d) := by
  change -w (J.inverse (B d)) = w (J.inverse (-B d))
  rw [map_neg, map_neg]

theorem hasFDerivAt_bilevel_kktVJP {T : P → Z} {ℓ : P × Z → ℝ} {L : StrongDual ℝ (P × Z)}
    (ht : HasFDerivAt T (kktJVP J B) θ) (hℓ : HasFDerivAt ℓ L (θ, T θ)) :
    HasFDerivAt (fun y => ℓ (y, T y))
      (L.comp (.inl ℝ P Z) + kktVJP J B (L.comp (.inr ℝ P Z))) θ := by
  have he : L.comp ((ContinuousLinearMap.id ℝ P).prod (kktJVP J B)) =
      L.comp (.inl ℝ P Z) + kktVJP J B (L.comp (.inr ℝ P Z)) := by
    apply ContinuousLinearMap.ext
    intro d
    change L (d, kktJVP J B d) = L (d, 0) + kktVJP J B (L.comp (.inr ℝ P Z)) d
    rw [kktVJP_apply, ContinuousLinearMap.comp_apply, ← map_add]
    simp
  rw [← he]
  exact hℓ.comp θ (f := fun y => (y, T y)) ((hasFDerivAt_id θ).prodMk ht)

end LinearSolves

section StrictComplementarity

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] {I : Set ι} {f : E → ℝ} {h : E → EuclideanSpace ℝ ι}

local notation "Y" => E × EuclideanSpace ℝ ι

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] in
private theorem perturbedKKT_residual_difference {G H : Y → Y} {z : Y} :
    PerturbedKKT I H (-(G z - H z)) z ↔ PerturbedKKT I G 0 z := by
  simp only [PerturbedKKT, neg_sub, Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply, Prod.fst_zero,
    Prod.snd_zero, PiLp.zero_apply, sub_zero, sub_sub_cancel, le_sub_self_iff, eq_sub_iff_add_eq,
    add_eq_left]

theorem exists_strictFDerivAt_parameterizedKKT [CompleteSpace P]
    {q : Y} {G : P → Y → Y} {L : P × Y →L[ℝ] Y}
    (hf : ContDiffAt ℝ 2 f q.1) (hh : ContDiffAt ℝ 2 h q.1) (hz : sqpResidual f h q = 0)
    (hn : ∀ i ∈ I, 0 < q.2 i) (hs : Function.Surjective (fderiv ℝ h q.1))
    (hp : ∀ d, fderiv ℝ h q.1 d = 0 → d ≠ 0 → 0 < ⟪sqpHessian f h q d, d⟫)
    (hG : G θ = sqpResidual f h) (hd : HasStrictFDerivAt (Function.uncurry G) L (θ, q)) :
    let J := kktBlock (fderiv ℝ h q.1) (sqpHessian f h q)
    J.IsInvertible ∧ ∃ T : P → Y, T θ = q ∧
      HasStrictFDerivAt T (kktJVP J (L.comp (.inl ℝ P Y))) θ ∧
      ∃ V ∈ 𝓝 q, ∀ᶠ y in 𝓝 θ, ∀ z, z ∈ V ∧ PerturbedKKT I (G y) 0 z ↔ z = T y := by
  obtain ⟨S, hS, _, hJ, he⟩ := exists_contDiff_perturbedKKT hf hh hz hn hs hp
  obtain ⟨R, hr, hdR, _, V, hv, hg⟩ := exists_parameterized_response
    hS hJ.exists_lipschitzOnWith he (sub_self _) (hasStrictFDerivAt_residual_difference hd)
  refine ⟨isInvertible_kktBlock hs hp, S ∘ R, by rw [Function.comp_apply, hr, hS], ?_, V, hv, ?_⟩
  · rw [← hr] at hJ
    exact hJ.comp θ hdR
  · filter_upwards [hg] with y hy z
    rw [← perturbedKKT_residual_difference (H := G θ), hG]
    simpa only [Function.uncurry_apply_pair, Function.comp_apply, hG] using hy z

end StrictComplementarity

namespace NLP

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ] {x : E} {μ : ι → ℝ} {ν : κ → ℝ}
  {f : P → E → ℝ} {g : P → ι → E → ℝ} {h : P → κ → E → ℝ}

local notation "Y" => E × (ι → ℝ) × (κ → ℝ)

noncomputable def parametricKKTResidual (f : P → E → ℝ) (g : P → ι → E → ℝ)
    (h : P → κ → E → ℝ) (q : P × Y) : Y :=
  (gradient (f q.1) q.2.1 + ∑ i, q.2.2.1 i • gradient (g q.1 i) q.2.1 +
    ∑ j, q.2.2.2 j • gradient (h q.1 j) q.2.1,
    fun i => g q.1 i q.2.1, fun j => h q.1 j q.2.1)

private theorem contDiffAt_parameter_gradient
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (θ, x)) :
    ContDiffAt ℝ 1 (fun q : P × E => gradient (f q.1) q.2) (θ, x) := by
  let R : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let A := ContinuousLinearMap.inr ℝ P E
  have h := (hf.fderiv_right (m := 1) le_rfl).clm_comp (contDiffAt_const (c := A))
  apply (R.contDiff.contDiffAt.comp (θ, x) h).congr_of_eventuallyEq
  filter_upwards [hf.eventually (by simp)] with q hq
  have ha : HasFDerivAt (fun u => (q.1, u)) A q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id _)
  have hd : HasFDerivAt (f q.1) ((fderiv ℝ (Function.uncurry f) q).comp A) q.2 :=
    (hq.differentiableAt two_ne_zero).hasFDerivAt.comp (g := Function.uncurry f) q.2 ha
  exact congrArg R hd.fderiv

theorem contDiffAt_parametricKKTResidual
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (θ, x))
    (hg : ∀ i, ContDiffAt ℝ 2 (fun q : P × E => g q.1 i q.2) (θ, x))
    (hh : ∀ j, ContDiffAt ℝ 2 (fun q : P × E => h q.1 j q.2) (θ, x)) :
    ContDiffAt ℝ 1 (parametricKKTResidual f g h) (θ, x, μ, ν) := by
  let p := (θ, x, μ, ν)
  have hp : ContDiffAt ℝ 1 (fun q : P × Y => (q.1, q.2.1)) p :=
    contDiffAt_fst.prodMk contDiffAt_snd.fst
  unfold parametricKKTResidual
  refine ContDiffAt.prodMk (((contDiffAt_parameter_gradient hf).comp p hp).add
    (ContDiffAt.sum ?_) |>.add (ContDiffAt.sum ?_))
    (ContDiffAt.prodMk (contDiffAt_pi.mpr ?_) (contDiffAt_pi.mpr ?_))
  · intro i _
    exact ((contDiffAt_apply ℝ (fun _ => ℝ) i μ).comp p contDiffAt_snd.snd.fst).fun_smul
      ((contDiffAt_parameter_gradient (f := fun y => g y i) (hg i)).comp p hp)
  · intro j _
    exact ((contDiffAt_apply ℝ (fun _ => ℝ) j ν).comp p contDiffAt_snd.snd.snd).fun_smul
      ((contDiffAt_parameter_gradient (f := fun y => h y j) (hh j)).comp p hp)
  · exact fun i => ((hg i).of_le (by norm_num)).comp (g := fun q : P × E => g q.1 i q.2) p hp
  · exact fun j => ((hh j).of_le (by norm_num)).comp (g := fun q : P × E => h q.1 j q.2) p hp

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem kktSystem_residual_difference {y : P} {z : Y} :
    KKTSystem (f θ) (g θ) (h θ)
      (-(parametricKKTResidual f g h (y, z) - parametricKKTResidual f g h (θ, z))) z ↔
    KKT (f y) (g y) (h y) z.1 z.2.1 z.2.2 := by
  rw [← kktSystem_zero_iff]
  simp only [KKTSystem, parametricKKTResidual, neg_sub, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, sub_zero, sub_sub_cancel, le_sub_self_iff,
    eq_sub_iff_add_eq, add_eq_left]

theorem LICQ.exists_hadamard_parameterizedKKT [CompleteSpace P]
    (hq : LICQ (g θ) (h θ) x) (hk : KKT (f θ) (g θ) (h θ) x μ ν)
    (hf : ContDiffAt ℝ 2 (f θ) x) (hg : ∀ i, ContDiffAt ℝ 2 (g θ i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h θ j) x) (hp : StrongSOSC (f θ) (g θ) (h θ) x μ ν)
    {L : P × Y →L[ℝ] Y}
    (hd : HasStrictFDerivAt (parametricKKTResidual f g h) L (θ, x, μ, ν)) :
    ∃ T : P → Y, T θ = (x, μ, ν) ∧ LocallyLipschitzAt T θ ∧
      (∃ V ∈ 𝓝 (x, μ, ν), ∀ᶠ y in 𝓝 θ, ∀ z : Y,
        z ∈ V ∧ KKT (f y) (g y) (h y) z.1 z.2.1 z.2.2 ↔ z = T y) ∧
      ∀ d w, DirectionalKKT (f θ) (g θ) (h θ) x μ ν (-L (d, 0)) w ↔
        HasHadamardDerivAt T θ d w := by
  obtain ⟨S, hs, ⟨K, U, hu, V, hv, hl, he⟩, ht⟩ := hq.exists_directionalKKT_branch hk hf hg hh hp
  obtain ⟨R, hr, hdR, hlR, W, hw, hgR⟩ := exists_parameterized_response
    (Q := KKTSystem (f θ) (g θ) (h θ)) hs ⟨K, U, hu, hl⟩
    ⟨V, hv, eventually_of_mem hu he⟩ (sub_self _) (hasStrictFDerivAt_residual_difference hd)
  refine ⟨S ∘ R, by rw [Function.comp_apply, hr, hs], hlR, ⟨W, hw, ?_⟩, fun d w => ?_⟩
  · filter_upwards [hgR] with y hy z
    rw [← kktSystem_residual_difference (θ := θ)]
    exact hy z
  · have h (v : Y) (hv : DirectionalKKT (f θ) (g θ) (h θ) x μ ν (-L (d, 0)) v) :
        HasHadamardDerivAt (S ∘ R) θ d v := by
      have hS : HasHadamardDerivAt S (R θ) (-L (d, 0)) v := by
        rw [hr]
        simpa only [HasHadamardDerivAt, zero_add] using (ht _ _).mp hv
      exact hS.comp (hasHadamardDerivAt_of_hasFDerivAt hdR.hasFDerivAt d)
    refine ⟨h w, fun hw => ?_⟩
    obtain ⟨v, hv, _⟩ := hq.existsUnique_directionalKKT hk hf hg hh hp (-L (d, 0))
    exact (h v hv).unique hw ▸ hv

end NLP

end Optimlib
