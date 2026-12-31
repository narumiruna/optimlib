module

public import Optimlib.Optimality.RobinsonKKT
public import Optimlib.Optimality.CriticalCone
import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Optimlib.NLP

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] [Fintype κ] {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ}
  {x : E} {μ : ι → ℝ} {ν : κ → ℝ}

local notation "Z" => E × (ι → ℝ) × (κ → ℝ)

def StrongSOSC (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E)
    (μ : ι → ℝ) (ν : κ → ℝ) : Prop :=
  ∀ d, (∀ i, 0 < μ i → ⟪gradient (g i) x, d⟫ = 0) →
    (∀ j, ⟪gradient (h j) x, d⟫ = 0) → d ≠ 0 → 0 < lagrangianHessian f g h x μ ν d

def KKTSystem (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (r z : Z) : Prop :=
  (∀ i, g i z.1 ≤ r.2.1 i) ∧ (∀ j, h j z.1 = r.2.2 j) ∧ (∀ i, 0 ≤ z.2.1 i) ∧
    (∀ i, z.2.1 i * (g i z.1 - r.2.1 i) = 0) ∧
    gradient f z.1 + ∑ i, z.2.1 i • gradient (g i) z.1 + ∑ j, z.2.2 j • gradient (h j) z.1 = r.1

theorem kktSystem_zero_iff : KKTSystem f g h 0 (x, μ, ν) ↔ KKT f g h x μ ν := by
  simp only [KKTSystem, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, sub_zero]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, fun h =>
    ⟨h.feasible.1, h.feasible.2, h.nonneg, h.complementary, h.stationarity⟩⟩

def DirectionalKKT (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E)
    (μ : ι → ℝ) (ν : κ → ℝ) (d w : Z) : Prop :=
  (∀ i ∈ activeSet g x, μ i = 0 → ⟪gradient (g i) x, w.1⟫ ≤ d.2.1 i ∧ 0 ≤ w.2.1 i ∧
    w.2.1 i * (⟪gradient (g i) x, w.1⟫ - d.2.1 i) = 0) ∧
  (∀ i, 0 < μ i → ⟪gradient (g i) x, w.1⟫ = d.2.1 i) ∧
  (∀ i ∉ activeSet g x, w.2.1 i = 0) ∧
  (∀ j, ⟪gradient (h j) x, w.1⟫ = d.2.2 j) ∧
  fderiv ℝ (gradient (lagrangian f g h μ ν)) x w.1 + ∑ i, w.2.1 i • gradient (g i) x +
    ∑ j, w.2.2 j • gradient (h j) x = d.1

omit [Fintype ι] [Fintype κ] in
theorem inner_fderiv_gradient (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    ⟪fderiv ℝ (gradient f) x u, v⟫ = fderiv ℝ (fderiv ℝ f) x u v := by
  let R := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : HasFDerivAt (gradient f) (R.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    R.hasFDerivAt.comp x ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  exact InnerProductSpace.toDual_symm_apply

section Rows

variable (A : Set ι) [Fintype A]

local notation "Y" => E × EuclideanSpace ℝ (A ⊕ κ)

private noncomputable def compress : Z →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z.1, WithLp.toLp 2 (Sum.elim (fun i : A => z.2.1 i) z.2.2))
    map_add' := fun _ _ => Prod.ext rfl (PiLp.ext fun i => by cases i <;> rfl)
    map_smul' := fun _ _ => Prod.ext rfl (PiLp.ext fun i => by cases i <;> rfl) }

private noncomputable def expand : Y →L[ℝ] Z := by
  classical
  exact LinearMap.toContinuousLinearMap {
    toFun := fun z => (z.1, fun i => if hi : i ∈ A then z.2 (.inl ⟨i, hi⟩) else 0,
      fun j => z.2 (.inr j))
    map_add' := fun _ _ => Prod.ext rfl (Prod.ext (funext fun i => by
      by_cases hi : i ∈ A <;> simp [hi]) rfl)
    map_smul' := fun _ _ => Prod.ext rfl (Prod.ext (funext fun i => by
      by_cases hi : i ∈ A <;> simp [hi]) rfl) }

private theorem compress_expand : Function.LeftInverse (compress (E := E) (κ := κ) A) (expand A) := by
  intro z
  refine Prod.ext rfl (PiLp.ext fun i => ?_)
  cases i with
  | inl i => simp [compress, expand]
  | inr j => rfl

private theorem expand_compress (z : Z) :
    z = expand A (compress A z) ↔ ∀ i ∉ A, z.2.1 i = 0 := by
  constructor
  · intro he i hi
    simpa [expand, hi] using congrArg (fun w : Z => w.2.1 i) he
  · intro hz
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    by_cases hi : i ∈ A <;> simp [compress, expand, hi, hz]

omit [Fintype κ] in
private theorem sum_active {M : Type*} [AddCommMonoid M] (u : ι → M)
    (hu : ∀ i ∉ A, u i = 0) : ∑ i : A, u i = ∑ i, u i := by
  classical
  let s := Finset.univ.filter fun i => i ∈ A
  rw [← Finset.sum_subtype (p := fun i => i ∈ A) s (by simp [s]) u]
  exact Finset.sum_filter_of_ne fun i _ hi => by_contra fun h => hi (hu i h)

private noncomputable def rows (g : ι → E → ℝ) (h : κ → E → ℝ) (y : E) :
    EuclideanSpace ℝ (A ⊕ κ) := WithLp.toLp 2 (Sum.elim (fun i : A => g i y) (fun j => h j y))

omit [Fintype ι] in
private theorem rows_deriv (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hh : ∀ j, DifferentiableAt ℝ (h j) x) :
    fderiv ℝ (rows A g h) x = rowMap (Sum.elim (fun i : A => gradient (g i) x)
      (fun j => gradient (h j) x)) := by
  let u : A ⊕ κ → E → ℝ := Sum.elim (fun i : A => g i) h
  have he : rows A g h = fun y => WithLp.toLp 2 fun k => u k y := by
    funext y
    exact PiLp.ext fun i => by cases i <;> rfl
  rw [he]
  exact (hasFDerivAt_sqpRows (h := u) (d := Sum.elim (fun i : A => gradient (g i) x)
    (fun j => gradient (h j) x)) (fun i => by
      cases i with
      | inl i => exact (hg i).hasGradientAt
      | inr j => exact (hh j).hasGradientAt)).fderiv

private theorem compressed_stationarity {z : Z} (hg : ∀ i, DifferentiableAt ℝ (g i) z.1)
    (hh : ∀ j, DifferentiableAt ℝ (h j) z.1) (hz : ∀ i ∉ A, z.2.1 i = 0) :
    (sqpResidual f (rows A g h) (compress A z)).1 =
      gradient f z.1 + ∑ i, z.2.1 i • gradient (g i) z.1 + ∑ j, z.2.2 j • gradient (h j) z.1 := by
  change gradient f z.1 + (fderiv ℝ (rows A g h) z.1).adjoint (compress A z).2 = _
  rw [rows_deriv A hg hh, adjoint_rowMap_apply, Fintype.sum_sum_type, add_assoc,
    ← sum_active A (fun i => z.2.1 i • gradient (g i) z.1) (by intro i hi; simp [hz i hi])]
  rfl

private theorem compressed_hessian (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (hz : ∀ i ∉ A, μ i = 0) (d : E) :
    ⟪sqpHessian f (rows A g h) (compress A (x, μ, ν)) d, d⟫ = lagrangianHessian f g h x μ ν d := by
  have he : sqpLagrangian f (rows A g h) (compress A (x, μ, ν)).2 = lagrangian f g h μ ν := by
    funext y
    rw [sqpLagrangian, PiLp.inner_apply, Fintype.sum_sum_type, lagrangian, add_assoc,
      ← sum_active A (fun i => μ i * g i y) (by intro i hi; simp [hz i hi])]
    simp [rows, compress, mul_comm]
  rw [sqpHessian, he]
  exact inner_fderiv_gradient (contDiffAt_lagrangian hf hg hh μ ν) d d

private theorem reduced_iff {r z : Z} (hg : ∀ i, DifferentiableAt ℝ (g i) z.1)
    (hh : ∀ j, DifferentiableAt ℝ (h j) z.1) (hi : ∀ i ∉ A, g i z.1 < r.2.1 i) :
    (z = expand A (compress A z) ∧ PerturbedKKT (range (Sum.inl : A → A ⊕ κ))
      (sqpResidual f (rows A g h)) (compress A r) (compress A z)) ↔ KKTSystem f g h r z := by
  rw [expand_compress, PerturbedKKT]
  constructor
  · rintro ⟨hz, hs, hc⟩
    rw [compressed_stationarity A hg hh hz] at hs
    have ha (i : ι) (hia : i ∈ A) : g i z.1 ≤ r.2.1 i ∧ 0 ≤ z.2.1 i ∧
        z.2.1 i * (g i z.1 - r.2.1 i) = 0 := (hc (.inl ⟨i, hia⟩)).1 ⟨_, rfl⟩
    refine ⟨fun i => ?_, fun j => (hc (.inr j)).2 (by simp), fun i => ?_, fun i => ?_, hs⟩
    · exact (em (i ∈ A)).elim (fun h => (ha i h).1) (fun h => (hi i h).le)
    · by_cases h : i ∈ A
      · exact (ha i h).2.1
      · exact (hz i h).ge
    · by_cases h : i ∈ A
      · exact (ha i h).2.2
      · rw [hz i h, zero_mul]
  · rintro ⟨hb, he, hn, hc, hs⟩
    have hz (i : ι) (h : i ∉ A) : z.2.1 i = 0 :=
      (mul_eq_zero.mp (hc i)).resolve_right (sub_ne_zero.mpr (hi i h).ne)
    refine ⟨hz, (compressed_stationarity A hg hh hz).trans hs, ?_⟩
    rintro (i | j)
    · exact ⟨fun _ => ⟨hb i, hn i, hc i⟩, fun h => (h ⟨_, rfl⟩).elim⟩
    · exact ⟨fun h => (by simp at h), fun _ => he j⟩

end Rows

theorem LICQ.exists_lipschitz_directionalKKT (hq : LICQ g h x) (hk : KKT f g h x μ ν)
    (hf : ContDiffAt ℝ 2 f x) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) (hp : StrongSOSC f g h x μ ν) :
    ∃ S : Z → Z, ∃ K, LipschitzWith K S ∧
      ∀ d w, DirectionalKKT f g h x μ ν d w ↔ w = S d := by
  classical
  let A := activeSet g x
  let P := compress (E := E) (κ := κ) A
  let B := rowMap (Sum.elim (fun i : A => gradient (g i) x) (fun j => gradient (h j) x))
  let H := fderiv ℝ (gradient (lagrangian f g h μ ν)) x
  let W : Set (A ⊕ κ) := {k | Sum.elim (fun i : A => μ i = 0) (fun _ => False) k}
  have ha (i : ι) (hi : 0 < μ i) : i ∈ A :=
    by_contra fun hn => hi.ne' (hk.eq_zero_of_not_active hn)
  have hpos (u : E) (hu : ∀ k ∉ W, B u k = 0) (hne : u ≠ 0) : 0 < ⟪H u, u⟫ := by
    rw [show ⟪H u, u⟫ = lagrangianHessian f g h x μ ν u from
      inner_fderiv_gradient (contDiffAt_lagrangian hf hg hh μ ν) u u]
    exact hp u (fun i hi => hu (.inl ⟨i, ha i hi⟩) hi.ne') (fun j => hu (.inr j) id) hne
  obtain ⟨S, K, hl, he⟩ := exists_lipschitz_perturbedKKT_block (surjective_rowMap_iff.mpr hq) hpos
  refine ⟨expand A ∘ S ∘ P, _, (expand A).lipschitzWith.comp (hl.comp P.lipschitzWith), fun d w => ?_⟩
  have hs (hw : ∀ i ∉ A, w.2.1 i = 0) : (kktBlock B H (P w)).1 =
      H w.1 + ∑ i, w.2.1 i • gradient (g i) x + ∑ j, w.2.2 j • gradient (h j) x := by
    change H w.1 + (rowMap _).adjoint (P w).2 = _
    rw [adjoint_rowMap_apply, Fintype.sum_sum_type, add_assoc,
      ← sum_active A (fun i => w.2.1 i • gradient (g i) x) (by intro i hi; simp [hw i hi])]
    rfl
  constructor
  · rintro ⟨hw, hp, hz, hh, hg⟩
    have hsol : P w = S (P d) := by
      refine (he _ _).mp ⟨(hs hz).trans hg, ?_⟩
      rintro (i | j)
      · exact ⟨hw i i.property, fun hn => hp i (lt_of_le_of_ne (hk.nonneg i) (Ne.symm hn))⟩
      · exact ⟨fun h => False.elim h, fun _ => hh j⟩
    exact ((expand_compress A w).mpr hz).trans (congrArg (expand A) hsol)
  · intro hw
    have hsol : P w = S (P d) := by rw [hw]; exact compress_expand A _
    have hz := (expand_compress A w).mp (hw.trans (congrArg (expand A) hsol.symm))
    obtain ⟨hst, hc⟩ := (he _ _).mpr hsol
    exact ⟨fun i hi => (hc (.inl ⟨i, hi⟩)).1, fun i hi => (hc (.inl ⟨i, ha i hi⟩)).2 hi.ne',
      hz, fun j => (hc (.inr j)).2 id, (hs hz).symm.trans hst⟩

theorem LICQ.strong_regularity (hq : LICQ g h x) (hk : KKT f g h x μ ν)
    (hf : ContDiffAt ℝ 2 f x) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) (hp : StrongSOSC f g h x μ ν) :
    HasLipschitzLocalization (KKTSystem f g h) 0 (x, μ, ν) := by
  classical
  let A := activeSet g x
  let F := rows A g h
  let P := compress (E := E) (κ := κ) A
  let p := P (x, μ, ν)
  let I := range (Sum.inl : A → A ⊕ κ)
  have hF : ContDiffAt ℝ 2 F x := by
    apply (contDiffAt_piLp 2).mpr
    rintro (i | j)
    · exact hg i
    · exact hh j
  have dg (i : ι) := (hg i).differentiableAt two_ne_zero
  have dh (j : κ) := (hh j).differentiableAt two_ne_zero
  have hz (i : ι) (hi : i ∉ A) : μ i = 0 := hk.eq_zero_of_not_active hi
  have he : sqpResidual f F p = 0 := by
    refine Prod.ext ((compressed_stationarity (z := (x, μ, ν)) A dg dh hz).trans hk.stationarity)
      (PiLp.ext ?_)
    rintro (i | j)
    · exact i.property
    · exact hk.feasible.2 j
  have hn : ∀ i ∈ I, 0 ≤ p.2 i := by
    rintro _ ⟨i, rfl⟩
    exact hk.nonneg i
  have hs : Function.Surjective (fderiv ℝ F x) := by
    rw [rows_deriv A dg dh, surjective_rowMap_iff]
    exact hq
  have hpos (d : E) (hd : ∀ i, i ∉ I ∨ 0 < p.2 i → fderiv ℝ F x d i = 0) (hne : d ≠ 0) :
      0 < ⟪sqpHessian f F p d, d⟫ := by
    rw [rows_deriv A dg dh] at hd
    rw [compressed_hessian (ν := ν) A hf hg hh hz]
    refine hp d (fun i hi => ?_) (fun j => hd (.inr j) (.inl (by simp [I]))) hne
    have ha : i ∈ A := by_contra fun ha => hi.ne' (hz i ha)
    exact hd (.inl ⟨i, ha⟩) (.inr hi)
  have hl := lipschitzLocalization_perturbedKKT (p := p) hf hF he hn hs hpos
  have hP : HasLipschitzLocalization (PerturbedKKT I (sqpResidual f F)) (P 0) p := by
    rwa [map_zero]
  have hmain := hP.restrict (R := P) P.lipschitzWith P.continuous (expand A).lipschitzWith
    (compress_expand A) ((expand_compress A (x, μ, ν)).mpr hz).symm
  refine hmain.congr ?_
  have ht : ∀ᶠ rz : Z × Z in 𝓝 (0, (x, μ, ν)), ∀ i ∉ A, g i rz.2.1 < rz.1.2.1 i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i ∈ A
    · exact .of_forall fun _ h => (h hi).elim
    · have hlt : g i x < 0 := lt_of_le_of_ne (hk.feasible.1 i) hi
      exact (((hg i).continuousAt.comp continuousAt_snd.fst).eventually_lt
        ((continuous_apply i).continuousAt.comp continuousAt_fst.snd.fst) hlt).mono fun _ h _ => h
  filter_upwards [ht, continuousAt_snd.fst.eventually (eventually_all.mpr fun i =>
    (hg i).eventually (by simp)), continuousAt_snd.fst.eventually (eventually_all.mpr fun j =>
    (hh j).eventually (by simp))] with rz hi hg' hh'
  exact reduced_iff A (fun i => (hg' i).differentiableAt two_ne_zero)
    (fun j => (hh' j).differentiableAt two_ne_zero) hi

end Optimlib.NLP
