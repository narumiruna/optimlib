module

public import Optimlib.Optimality.StrongRegularity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib.NLP

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] [Fintype κ] {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ}
  {x : E} {μ : ι → ℝ} {ν : κ → ℝ}

local notation "Z" => E × (ι → ℝ) × (κ → ℝ)

variable {d w : E × (ι → ℝ) × (κ → ℝ)}

theorem LICQ.existsUnique_directionalKKT (hq : LICQ g h x) (hk : KKT f g h x μ ν)
    (hf : ContDiffAt ℝ 2 f x) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) (hp : StrongSOSC f g h x μ ν) (d : Z) :
    ∃! w, DirectionalKKT f g h x μ ν d w := by
  obtain ⟨S, _, _, he⟩ := hq.exists_lipschitz_directionalKKT hk hf hg hh hp
  exact ⟨S d, (he _ _).mpr rfl, fun _ hw => (he _ _).mp hw⟩

theorem DirectionalKKT.smul (hw : DirectionalKKT f g h x μ ν d w) {t : ℝ} (ht : 0 ≤ t) :
    DirectionalKKT f g h x μ ν (t • d) (t • w) := by
  rcases hw with ⟨hw, hp, hi, he, hs⟩
  simp only [DirectionalKKT, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    real_inner_smul_right, map_smul]
  refine ⟨fun i hia hz => ?_, fun i h => by rw [hp i h], fun i h => by rw [hi i h, mul_zero],
    fun j => by rw [he j], ?_⟩
  · obtain ⟨hl, hn, hc⟩ := hw i hia hz
    refine ⟨mul_le_mul_of_nonneg_left hl ht, mul_nonneg ht hn, ?_⟩
    rw [← mul_sub, mul_mul_mul_comm, hc, mul_zero]
  · simp only [mul_smul, ← Finset.smul_sum, ← smul_add, hs]

def directionalQPFeasible (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E) (μ : ι → ℝ) (d : Z) : Set E :=
  {u | (∀ i ∈ activeSet g x, μ i = 0 → ⟪gradient (g i) x, u⟫ ≤ d.2.1 i) ∧
    (∀ i, 0 < μ i → ⟪gradient (g i) x, u⟫ = d.2.1 i) ∧
    ∀ j, ⟪gradient (h j) x, u⟫ = d.2.2 j}

private theorem DirectionalKKT.variational (hw : DirectionalKKT f g h x μ ν d w)
    (hk : KKT f g h x μ ν) {y : E} (hy : y ∈ directionalQPFeasible g h x μ d) :
    0 ≤ ⟪fderiv ℝ (gradient (lagrangian f g h μ ν)) x w.1 - d.1, y - w.1⟫ := by
  rw [← hw.2.2.2.2, inner_sub_left, inner_add_left, inner_add_left, sum_inner, sum_inner]
  have h₁ : ∑ i, ⟪w.2.1 i • gradient (g i) x, y - w.1⟫ ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    rw [real_inner_smul_left, inner_sub_right]
    by_cases hi : i ∈ activeSet g x
    · rcases (hk.nonneg i).eq_or_lt with hz | hp
      · obtain ⟨_, hn, hc⟩ := hw.1 i hi hz.symm
        have hl := mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr (hy.1 i hi hz.symm))
        rwa [← sub_sub_sub_cancel_right _ _ (d.2.1 i), mul_sub, hc, sub_zero]
      · rw [hy.2.1 i hp, hw.2.1 i hp, sub_self, mul_zero]
    · rw [hw.2.2.1 i hi, zero_mul]
  have h₂ : ∑ j, ⟪w.2.2 j • gradient (h j) x, y - w.1⟫ = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [real_inner_smul_left, inner_sub_right, hy.2.2 j, hw.2.2.2.1 j, sub_self, mul_zero]
  rw [h₂, add_zero, sub_add_cancel_left, neg_nonneg]
  exact h₁

theorem DirectionalKKT.minimizers (hw : DirectionalKKT f g h x μ ν d w)
    (hk : KKT f g h x μ ν) (hf : ContDiffAt ℝ 2 f x) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) (hp : StrongSOSC f g h x μ ν) :
    minimizers (quadraticObjective (fderiv ℝ (gradient (lagrangian f g h μ ν)) x) d.1)
      (directionalQPFeasible g h x μ d) = {w.1} := by
  let H := fderiv ℝ (gradient (lagrangian f g h μ ν)) x
  have hL := contDiffAt_lagrangian hf hg hh μ ν
  have hs (u v : E) : ⟪H u, v⟫ = ⟪u, H v⟫ := by
    rw [real_inner_comm _ u, inner_fderiv_gradient hL, inner_fderiv_gradient hL]
    exact hL.isSymmSndFDerivAt (by simp) u v
  have hwf : w.1 ∈ directionalQPFeasible g h x μ d :=
    ⟨fun i hi hz => (hw.1 i hi hz).1, hw.2.1, hw.2.2.2.1⟩
  have hlt (y : E) (hy : y ∈ directionalQPFeasible g h x μ d) (hne : y ≠ w.1) :
      quadraticObjective H d.1 w.1 < quadraticObjective H d.1 y := by
    have hpos : 0 < ⟪H (y - w.1), y - w.1⟫ := by
      rw [inner_fderiv_gradient hL]
      refine hp _ (fun i hi => ?_) (fun j => ?_) (sub_ne_zero.mpr hne)
      · rw [inner_sub_right, hy.2.1 i hi, hw.2.1 i hi, sub_self]
      · rw [inner_sub_right, hy.2.2 j, hw.2.2.2.1 j, sub_self]
    have hv : 0 ≤ ⟪H w.1 - d.1, y - w.1⟫ := hw.variational hk hy
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hs y w.1,
      real_inner_comm (H w.1) y] at hpos
    rw [inner_sub_left, inner_sub_right, inner_sub_right] at hv
    unfold quadraticObjective
    linarith only [hpos, hv]
  ext y
  rw [mem_singleton_iff]
  constructor
  · exact fun hy => by_contra fun hn => (hlt y hy.1 hn).not_ge (hy.2 hwf)
  · rintro rfl
    refine ⟨hwf, fun z hz => ?_⟩
    rcases eq_or_ne z w.1 with rfl | hn
    · exact le_rfl
    · exact (hlt z hz hn).le

theorem LICQ.mem_minimizers_iff_directionalKKT (hq : LICQ g h x) (hk : KKT f g h x μ ν)
    (hf : ContDiffAt ℝ 2 f x) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) (hp : StrongSOSC f g h x μ ν) (d : Z) (u : E) :
    u ∈ minimizers (quadraticObjective (fderiv ℝ (gradient (lagrangian f g h μ ν)) x) d.1)
      (directionalQPFeasible g h x μ d) ↔
      ∃! m : (ι → ℝ) × (κ → ℝ), DirectionalKKT f g h x μ ν d (u, m) := by
  obtain ⟨⟨y, m⟩, hy, hu⟩ := hq.existsUnique_directionalKKT hk hf hg hh hp d
  rw [hy.minimizers hk hf hg hh hp, mem_singleton_iff]
  constructor
  · rintro rfl
    exact ⟨m, hy, fun n hn => congrArg Prod.snd (hu (u, n) hn)⟩
  · rintro ⟨n, hn, _⟩
    exact congrArg Prod.fst (hu (u, n) hn)

private theorem gradient_lagrangian (hf : DifferentiableAt ℝ f x)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hh : ∀ j, DifferentiableAt ℝ (h j) x)
    (μ : ι → ℝ) (ν : κ → ℝ) :
    gradient (lagrangian f g h μ ν) x =
      gradient f x + ∑ i, μ i • gradient (g i) x + ∑ j, ν j • gradient (h j) x := by
  have hd : HasFDerivAt (lagrangian f g h μ ν)
      (fderiv ℝ f x + ∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x) x :=
    (hf.hasFDerivAt.fun_add (HasFDerivAt.fun_sum fun i _ =>
      (hg i).hasFDerivAt.const_mul (μ i))).fun_add (HasFDerivAt.fun_sum fun j _ =>
        (hh j).hasFDerivAt.const_mul (ν j))
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, hd.fderiv, map_add, map_add, map_sum, map_sum]
  simp only [map_smul, toDual_gradient]

private theorem DirectionalKKT.stationarity_deriv (hw : DirectionalKKT f g h x μ ν d w)
    (hf : ContDiffAt ℝ 2 f x) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) :
    HasDerivAt (fun t : ℝ => gradient f (x + t • w.1) +
      ∑ i, (μ i + t * w.2.1 i) • gradient (g i) (x + t • w.1) +
      ∑ j, (ν j + t * w.2.2 j) • gradient (h j) (x + t • w.1)) d.1 0 := by
  let L := lagrangian f g h μ ν
  let G := fun y => ∑ i, w.2.1 i • gradient (g i) y + ∑ j, w.2.2 j • gradient (h j) y
  have hd (q : E → ℝ) (hq : ContDiffAt ℝ 2 q x) : DifferentiableAt ℝ (gradient q) x :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt.comp x
      ((hq.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hG : DifferentiableAt ℝ G x :=
    (DifferentiableAt.fun_sum fun i _ => (hd _ (hg i)).fun_const_smul _).fun_add
      (DifferentiableAt.fun_sum fun j _ => (hd _ (hh j)).fun_const_smul _)
  have h₁ : HasDerivAt (fun t : ℝ => gradient L (x + t • w.1))
      (fderiv ℝ (gradient L) x w.1) 0 :=
    (hd _ (contDiffAt_lagrangian hf hg hh μ ν)).hasFDerivAt.hasLineDerivAt w.1
  have h₂ : HasDerivAt (fun t : ℝ => G (x + t • w.1)) (fderiv ℝ G x w.1) 0 :=
    hG.hasFDerivAt.hasLineDerivAt w.1
  have hs : HasDerivAt (fun t : ℝ => gradient L (x + t • w.1) + t • G (x + t • w.1)) d.1 0 := by
    apply (h₁.fun_add ((hasDerivAt_id' _).fun_smul h₂)).congr_deriv
    simpa only [zero_smul, add_zero, zero_add, one_smul, L, G, add_assoc] using hw.2.2.2.2
  have ht : Tendsto (fun t : ℝ => x + t • w.1) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      (tendsto_id.smul (tendsto_const_nhds (x := w.1)) : Tendsto _ (𝓝 (0 : ℝ)) _)
  apply hs.congr_of_eventuallyEq
  filter_upwards [ht.eventually (hf.eventually (by simp)),
    ht.eventually (eventually_all.mpr fun i => (hg i).eventually (by simp)),
    ht.eventually (eventually_all.mpr fun j => (hh j).eventually (by simp))] with t hft hgt hht
  unfold L
  rw [gradient_lagrangian (hft.differentiableAt two_ne_zero)
    (fun i => (hgt i).differentiableAt two_ne_zero) (fun j => (hht j).differentiableAt two_ne_zero)]
  simp only [G, add_smul, mul_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
  abel

private theorem DirectionalKKT.exact_ray (hw : DirectionalKKT f g h x μ ν d w)
    (hk : KKT f g h x μ ν) (hf : ContDiffAt ℝ 2 f x) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) :
    ∃ r : ℝ → Z, r 0 = 0 ∧ HasDerivAt r d 0 ∧
      ∀ᶠ t in 𝓝[>] 0, KKTSystem f g h (r t) ((x, μ, ν) + t • w) := by
  let a := fun i => ⟪gradient (g i) x, w.1⟫ - d.2.1 i
  let b := fun t : ℝ => fun i => g i x + t * a i
  let r := fun t : ℝ => (gradient f (x + t • w.1) +
    ∑ i, (μ i + t * w.2.1 i) • gradient (g i) (x + t • w.1) +
    ∑ j, (ν j + t * w.2.2 j) • gradient (h j) (x + t • w.1),
    fun i => g i (x + t • w.1) - b t i, fun j => h j (x + t • w.1))
  refine ⟨r, ?_, ?_, ?_⟩
  · simp [r, b, hk.stationarity, hk.feasible.2]
    exact ⟨rfl, rfl⟩
  · have hr (i : ι) : HasDerivAt (fun t : ℝ => g i (x + t • w.1) - b t i) (d.2.1 i) 0 := by
      have hd : HasDerivAt (fun t : ℝ => g i (x + t • w.1)) ⟪gradient (g i) x, w.1⟫ 0 := by
        rw [inner_gradient_left]
        exact ((hg i).differentiableAt two_ne_zero).hasFDerivAt.hasLineDerivAt w.1
      apply (hd.fun_sub (((hasDerivAt_id' _).mul_const (a i)).const_add (g i x))).congr_deriv
      simp [a]
    have he (j : κ) : HasDerivAt (fun t : ℝ => h j (x + t • w.1)) (d.2.2 j) 0 := by
      rw [← hw.2.2.2.1 j, inner_gradient_left]
      exact ((hh j).differentiableAt two_ne_zero).hasFDerivAt.hasLineDerivAt w.1
    exact (hw.stationarity_deriv hf hg hh).prodMk
      ((hasDerivAt_pi.mpr hr).prodMk (hasDerivAt_pi.mpr he))
  · have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, b t i ≤ 0 ∧ 0 ≤ μ i + t * w.2.1 i ∧
        (μ i + t * w.2.1 i) * b t i = 0 := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : i ∈ activeSet g x
      · have hx : g i x = 0 := hi
        rcases (hk.nonneg i).eq_or_lt with hz | hp
        · obtain ⟨hl, hn, hc⟩ := hw.1 i hi hz.symm
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          have hb : b t i = t * a i := by simp [b, hx]
          rw [hb, ← hz, zero_add, mul_mul_mul_comm, show w.2.1 i * a i = 0 from hc, mul_zero]
          exact ⟨mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hl),
            mul_nonneg ht.le hn, rfl⟩
        · have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < μ i + t * w.2.1 i :=
            (isOpen_lt continuous_const (continuous_const.add
              (continuous_id.mul continuous_const))).mem_nhds (by simpa using hp)
          filter_upwards [hpos.filter_mono nhdsWithin_le_nhds] with t ht
          have hz : a i = 0 := sub_eq_zero.mpr (hw.2.1 i hp)
          simp [b, hx, hz, ht.le]
      · have hx : g i x < 0 := lt_of_le_of_ne (hk.feasible.1 i) hi
        have hneg : ∀ᶠ t in 𝓝 (0 : ℝ), b t i < 0 :=
          (isOpen_lt (continuous_const.add (continuous_id.mul continuous_const))
            continuous_const).mem_nhds (by simpa using hx)
        filter_upwards [hneg.filter_mono nhdsWithin_le_nhds] with t ht
        simp [hk.eq_zero_of_not_active hi, hw.2.2.1 i hi, ht.le]
    filter_upwards [hall] with t ht
    refine ⟨fun i => ?_, fun _ => rfl, fun i => (ht i).2.1, fun i => ?_, rfl⟩
    · exact (le_sub_self_iff _).mpr (ht i).1
    · change (μ i + t * w.2.1 i) * (g i (x + t • w.1) - (g i (x + t • w.1) - b t i)) = 0
      rw [sub_sub_cancel]
      exact (ht i).2.2

private theorem tendsto_of_exact_ray {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : X → Y} {U : Set X} {K : ℝ≥0}
    {r : ℝ → X} {d : X} {w : Y} (hu : U ∈ 𝓝 0) (hl : LipschitzOnWith K S U)
    (hr : r 0 = 0) (hd : HasDerivAt r d 0) (he : ∀ᶠ t in 𝓝[>] 0, S (r t) = S 0 + t • w) :
    Tendsto (fun p : ℝ × X => p.1⁻¹ • (S (p.1 • p.2) - S 0)) (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 w) := by
  let l := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d
  have ht : Tendsto Prod.fst l (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have hr' : Tendsto (fun p : ℝ × X => r p.1) l (𝓝 0) := hr ▸ hd.continuousAt.tendsto.comp ht
  have hs : Tendsto (fun p : ℝ × X => p.1 • p.2) l (𝓝 0) := by
    simpa using ht.smul (tendsto_snd : Tendsto Prod.snd l (𝓝 d))
  have ha : Tendsto (fun p : ℝ × X => p.1⁻¹ • (S (r p.1) - S 0)) l (𝓝 w) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_fst.eventually he, tendsto_fst.eventually self_mem_nhdsWithin]
      with p hp (htp : 0 < p.1)
    rw [hp, add_sub_cancel_left, inv_smul_smul₀ htp.ne']
  have hb : Tendsto (fun p : ℝ × X => p.1⁻¹ • r p.1) l (𝓝 d) := by
    simpa [hr, Function.comp_def] using hd.tendsto_slope_zero_right.comp
      (tendsto_fst : Tendsto Prod.fst l (𝓝[>] 0))
  have hm : Tendsto (fun p : ℝ × X => (K : ℝ) * dist (p.1⁻¹ • r p.1) p.2) l (𝓝 0) := by
    simpa using (hb.dist tendsto_snd).const_mul (K : ℝ)
  apply ha.congr_dist
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    (.of_forall fun _ => dist_nonneg)
  filter_upwards [hr'.eventually hu, hs.eventually hu, tendsto_fst.eventually self_mem_nhdsWithin]
    with p hrp hsp (htp : 0 < p.1)
  calc
    _ = ‖p.1⁻¹‖ * dist (S (r p.1)) (S (p.1 • p.2)) := by rw [dist_smul₀, dist_sub_right]
    _ ≤ ‖p.1⁻¹‖ * ((K : ℝ) * dist (r p.1) (p.1 • p.2)) :=
      mul_le_mul_of_nonneg_left (hl.dist_le_mul _ hrp _ hsp) (norm_nonneg _)
    _ = _ := by rw [mul_left_comm, ← dist_smul₀, inv_smul_smul₀ htp.ne']

theorem DirectionalKKT.tendsto (hw : DirectionalKKT f g h x μ ν d w)
    (hk : KKT f g h x μ ν) (hf : ContDiffAt ℝ 2 f x) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) {S : Z → Z} (hs : S 0 = (x, μ, ν))
    {K : ℝ≥0} {U V : Set (Z)} (hu : U ∈ 𝓝 0) (hv : V ∈ 𝓝 (x, μ, ν))
    (hl : LipschitzOnWith K S U) (he : ∀ r ∈ U, ∀ z, z ∈ V ∧ KKTSystem f g h r z ↔ z = S r) :
    Tendsto (fun p : ℝ × Z => p.1⁻¹ • (S (p.1 • p.2) - S 0)) (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 w) := by
  obtain ⟨r, hr, hd, hsys⟩ := hw.exact_ray hk hf hg hh
  have ht : Tendsto (fun t : ℝ => (x, μ, ν) + t • w) (𝓝 0) (𝓝 (x, μ, ν)) := by
    simpa using (tendsto_const_nhds (x := (x, μ, ν))).add
      (tendsto_id.smul (tendsto_const_nhds (x := w)) : Tendsto _ (𝓝 (0 : ℝ)) _)
  have ht' : Tendsto r (𝓝 0) (𝓝 0) := hr ▸ hd.continuousAt
  apply tendsto_of_exact_ray hu hl hr hd
  filter_upwards [hsys, (ht.eventually hv).filter_mono nhdsWithin_le_nhds,
    (ht'.eventually hu).filter_mono nhdsWithin_le_nhds] with t hsys' hv' hu'
  rw [hs]
  exact ((he _ hu' _).mp ⟨hv', hsys'⟩).symm

theorem LICQ.exists_directionalKKT_branch (hq : LICQ g h x) (hk : KKT f g h x μ ν)
    (hf : ContDiffAt ℝ 2 f x) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) (hp : StrongSOSC f g h x μ ν) :
    ∃ S : Z → Z, S 0 = (x, μ, ν) ∧
      (∃ K, ∃ U ∈ 𝓝 0, ∃ V ∈ 𝓝 (x, μ, ν), LipschitzOnWith K S U ∧
        ∀ r ∈ U, ∀ z, z ∈ V ∧ KKTSystem f g h r z ↔ z = S r) ∧
      ∀ d w, DirectionalKKT f g h x μ ν d w ↔
        Tendsto (fun p : ℝ × Z => p.1⁻¹ • (S (p.1 • p.2) - S 0)) (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 w) := by
  obtain ⟨S, hs, K, U, hu, V, hv, hl, he⟩ := hq.strong_regularity hk hf hg hh hp
  have ht (d w : Z) (hw : DirectionalKKT f g h x μ ν d w) :=
    hw.tendsto hk hf hg hh hs hu hv hl he
  refine ⟨S, hs, ⟨K, U, hu, V, hv, hl, he⟩, fun d w => ⟨ht d w, fun hw => ?_⟩⟩
  obtain ⟨u, hu, _⟩ := hq.existsUnique_directionalKKT hk hf hg hh hp d
  exact tendsto_nhds_unique (ht _ _ hu) hw ▸ hu

end Optimlib.NLP
