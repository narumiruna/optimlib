module

public import Optimlib.Optimality.KKTSensitivity

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Optimlib

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {I : Set ι} {f : E → ℝ} {h : E → EuclideanSpace ℝ ι}
  {p : E × EuclideanSpace ℝ ι}

private def rowCone (W : Set ι) : Set (EuclideanSpace ℝ ι) :=
  {b | (∀ i, b i ≤ 0) ∧ ∀ i ∉ W, b i = 0}

private def rowSpace (W : Set ι) : Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {b | ∀ i ∉ W, b i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hu hv i hi => by simp [hu i hi, hv i hi]
  smul_mem' := fun a _ hu i hi => by simp [hu i hi]

omit [Fintype ι] in
private theorem convex_rowCone (W : Set ι) : Convex ℝ (rowCone W) := by
  intro x hx y hy a b ha hb _
  exact ⟨fun i => add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx.1 i))
    (mul_nonpos_of_nonneg_of_nonpos hb (hy.1 i)), (rowSpace W).add_mem
      ((rowSpace W).smul_mem a hx.2) ((rowSpace W).smul_mem b hy.2)⟩

omit [Fintype ι] in
private theorem closed_rowCone (W : Set ι) : IsClosed (rowCone W) := by
  simp_rw [rowCone, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le (PiLp.continuous_apply _ _ i) continuous_const).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (PiLp.continuous_apply _ _ i) continuous_const)

private theorem normal_rowCone {b w : EuclideanSpace ℝ ι} {W : Set ι} :
    w ∈ regularNormalConeAt (rowCone W) b ↔
    ∀ i, (i ∈ W → b i ≤ 0 ∧ 0 ≤ w i ∧ w i * b i = 0) ∧ (i ∉ W → b i = 0) := by
  classical
  rw [mem_regularNormalConeAt_iff_of_convex (convex_rowCone W)]
  constructor
  · rintro ⟨hb, hw⟩ i
    refine ⟨fun hi => ⟨hb.1 i, ?_⟩, hb.2 i⟩
    have h (t : ℝ) (ht : b i + t ≤ 0) : t * w i ≤ 0 := by
      have hmem : b + EuclideanSpace.single i t ∈ rowCone W := by
        have he (j : ι) (hj : j ≠ i) : (b + EuclideanSpace.single i t) j = b j := by
          rw [PiLp.add_apply, PiLp.single_eq_of_ne _ hj, add_zero]
        refine ⟨fun j => ?_, fun j hj => (he j (by rintro rfl; exact hj hi)).trans (hb.2 j hj)⟩
        by_cases hj : j = i
        · subst j; rwa [PiLp.add_apply, PiLp.single_eq_same]
        · rw [he j hj]; exact hb.1 j
      have hu := hw _ hmem
      rwa [add_sub_cancel_left, EuclideanSpace.inner_single_right, RCLike.conj_to_real] at hu
    have hn : 0 ≤ w i := by simpa using h (-1) (by linarith [hb.1 i])
    exact ⟨hn, le_antisymm (mul_nonpos_of_nonneg_of_nonpos hn (hb.1 i))
      (by simpa [mul_comm] using h (-b i) (by simp))⟩
  · intro he
    refine ⟨⟨fun i => ?_, fun i => (he i).2⟩, fun y hy => ?_⟩
    · by_cases hi : i ∈ W
      · exact ((he i).1 hi).1
      · exact ((he i).2 hi).le
    · rw [PiLp.inner_apply]
      apply Finset.sum_nonpos
      intro i _
      rw [Real.inner_apply, PiLp.sub_apply]
      by_cases hi : i ∈ W
      · obtain ⟨_, hn, hz⟩ := (he i).1 hi
        rw [mul_sub, hz, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hn (hy.1 i)
      · simp [hy.2 i hi, (he i).2 hi]

def PerturbedKKT (I : Set ι) (G : E × EuclideanSpace ℝ ι → E × EuclideanSpace ℝ ι)
    (r z : E × EuclideanSpace ℝ ι) : Prop :=
  (G z).1 = r.1 ∧ ∀ i,
    (i ∈ I → (G z).2 i ≤ r.2 i ∧ 0 ≤ z.2 i ∧ z.2 i * ((G z).2 i - r.2 i) = 0) ∧
    (i ∉ I → (G z).2 i = r.2 i)

theorem exists_lipschitz_perturbedKKT_block {A : E →L[ℝ] EuclideanSpace ℝ ι}
    {H : E →L[ℝ] E} (hs : Function.Surjective A)
    (hp : ∀ d, (∀ i ∉ I, A d i = 0) → d ≠ 0 → 0 < ⟪H d, d⟫) :
    ∃ S : E × EuclideanSpace ℝ ι → E × EuclideanSpace ℝ ι, ∃ K, LipschitzWith K S ∧
      ∀ r z, PerturbedKKT I (kktBlock A H) r z ↔ z = S r := by
  obtain ⟨S, K, hl, he⟩ := exists_lipschitz_linearizedKKT hs (convex_rowCone I)
    (closed_rowCone I) ⟨fun _ => le_rfl, fun _ _ => rfl⟩ (L := rowSpace I) (fun _ h => h.2) hp
  refine ⟨S, K, hl, fun r z => ?_⟩
  rw [← he, LinearizedKKT, normal_rowCone, PerturbedKKT, kktBlock_apply]
  simp only [PiLp.sub_apply, sub_nonpos, sub_eq_zero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem eventually_perturbedKKT {G : E × EuclideanSpace ℝ ι → E × EuclideanSpace ℝ ι}
    (hn : ∀ i ∈ I, 0 ≤ p.2 i) :
    ∀ᶠ rz in 𝓝 (0, p), ConeKKT G (rowCone {i ∈ I | p.2 i = 0}) p rz.1 rz.2 ↔
      PerturbedKKT I G rz.1 rz.2 := by
  have ht : ∀ᶠ rz : (E × EuclideanSpace ℝ ι) × (E × EuclideanSpace ℝ ι) in 𝓝 (0, p),
      ∀ i, 0 < p.2 i → 0 < rz.2.2 i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : 0 < p.2 i
    · exact (continuousAt_const.eventually_lt
        ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).continuousAt.comp continuousAt_snd.snd)
        hi).mono fun _ h _ => h
    · exact .of_forall fun _ h => (hi h).elim
  filter_upwards [ht] with ⟨r, z⟩ hz
  rw [ConeKKT, PerturbedKKT, normal_rowCone]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  by_cases hi : i ∈ I
  · by_cases hp : p.2 i = 0
    · simp [hi, hp]
    · have hpos : 0 < z.2 i := hz i (lt_of_le_of_ne (hn i hi) (Ne.symm hp))
      simp [hi, hp, hpos.le, hpos.ne', sub_eq_zero, mul_eq_zero]
      exact fun h => h.le
  · simp [hi, sub_eq_zero]

theorem robinson_strong_regularity {G : E × EuclideanSpace ℝ ι → E × EuclideanSpace ℝ ι}
    {A : E →L[ℝ] EuclideanSpace ℝ ι} {H : E →L[ℝ] E} (hg : G p = 0)
    (hn : ∀ i ∈ I, 0 ≤ p.2 i) (hd : HasStrictFDerivAt G (kktBlock A H) p)
    (hs : Function.Surjective A)
    (hp : ∀ d, (∀ i, i ∉ I ∨ 0 < p.2 i → A d i = 0) → d ≠ 0 → 0 < ⟪H d, d⟫) :
    HasLipschitzLocalization (PerturbedKKT I G) 0 p := by
  let W := {i ∈ I | p.2 i = 0}
  refine (lipschitzLocalization_coneKKT hg hd hs (convex_rowCone W) (closed_rowCone W)
    ⟨fun _ => le_rfl, fun _ _ => rfl⟩ (L := rowSpace W) (fun _ h => h.2) ?_).congr
    (eventually_perturbedKKT hn)
  intro d hd
  exact hp d fun i hi => hd i fun h => hi.elim (fun hn => hn h.1) (fun ht => ht.ne' h.2)

theorem lipschitzLocalization_perturbedKKT (hf : ContDiffAt ℝ 2 f p.1)
    (hh : ContDiffAt ℝ 2 h p.1) (hz : sqpResidual f h p = 0) (hn : ∀ i ∈ I, 0 ≤ p.2 i)
    (hs : Function.Surjective (fderiv ℝ h p.1))
    (hp : ∀ d, (∀ i, i ∉ I ∨ 0 < p.2 i → fderiv ℝ h p.1 d i = 0) → d ≠ 0 →
      0 < ⟪sqpHessian f h p d, d⟫) :
    HasLipschitzLocalization (PerturbedKKT I (sqpResidual f h)) 0 p :=
  robinson_strong_regularity hz hn ((contDiffAt_sqpResidual hf hh).hasStrictFDerivAt
    (hasFDerivAt_sqpResidual hf hh) one_ne_zero) hs hp

theorem exists_contDiff_perturbedKKT (hf : ContDiffAt ℝ 2 f p.1) (hh : ContDiffAt ℝ 2 h p.1)
    (hz : sqpResidual f h p = 0) (hn : ∀ i ∈ I, 0 < p.2 i)
    (hs : Function.Surjective (fderiv ℝ h p.1))
    (hp : ∀ d, fderiv ℝ h p.1 d = 0 → d ≠ 0 → 0 < ⟪sqpHessian f h p d, d⟫) :
    ∃ S : E × EuclideanSpace ℝ ι → E × EuclideanSpace ℝ ι, S 0 = p ∧ ContDiffAt ℝ 1 S 0 ∧
      HasStrictFDerivAt S (kktBlock (fderiv ℝ h p.1) (sqpHessian f h p)).inverse 0 ∧
      ∃ V ∈ 𝓝 p, ∀ᶠ r in 𝓝 0, ∀ z, z ∈ V ∧ PerturbedKKT I (sqpResidual f h) r z ↔ z = S r := by
  obtain ⟨S, hS, hc, hd, V, hv, he⟩ := exists_contDiff_kkt_response hf hh hz hs hp
  have hu : ∀ᶠ z in 𝓝 p, ∀ i ∈ I, 0 < z.2 i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i ∈ I
    · exact (continuousAt_const.eventually_lt
        ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).continuousAt.comp continuousAt_snd)
        (hn i hi)).mono fun _ h _ => h
    · exact .of_forall fun _ h => (hi h).elim
  have ht : Tendsto S (𝓝 0) (𝓝 p) := hS ▸ hc.continuousAt.tendsto
  refine ⟨S, hS, hc, hd, V ∩ {z | ∀ i ∈ I, 0 < z.2 i}, inter_mem hv hu, ?_⟩
  filter_upwards [ht.eventually hu, he] with r hr her
  intro z
  rw [← her]
  constructor
  · rintro ⟨⟨hzv, hzn⟩, h₁, h₂⟩
    refine ⟨hzv, Prod.ext h₁ (PiLp.ext fun i => ?_)⟩
    by_cases hi : i ∈ I
    · exact sub_eq_zero.mp ((mul_eq_zero.mp ((h₂ i).1 hi).2.2).resolve_left (hzn i hi).ne')
    · exact (h₂ i).2 hi
  · intro hz
    have hn : ∀ i ∈ I, 0 < z.2 i := (her z).mp hz |>.symm ▸ hr
    refine ⟨⟨hz.1, hn⟩, ?_⟩
    rw [PerturbedKKT, hz.2]
    exact ⟨rfl, fun i => ⟨fun hi => ⟨le_rfl, (hn i hi).le, by simp⟩, fun _ => rfl⟩⟩

end Optimlib
