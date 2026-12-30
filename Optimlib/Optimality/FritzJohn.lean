/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Optimality.FirstOrder
import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.NLP

variable {X ι κ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [Fintype ι] [Fintype κ]
variable {f : X → ℝ} {g : ι → X → ℝ} {h : κ → X → ℝ} {x : X}
  {μ : ι → ℝ} {ν : κ → ℝ} {a : ℝ}

structure FritzJohn (f : X → ℝ) (g : ι → X → ℝ) (h : κ → X → ℝ)
    (x : X) (a : ℝ) (μ : ι → ℝ) (ν : κ → ℝ) : Prop where
  feasible : x ∈ feasibleSet g h
  objective_nonneg : 0 ≤ a
  nonneg : ∀ i, 0 ≤ μ i
  complementary : ∀ i, μ i * g i x = 0
  stationarity : a • gradient f x + ∑ i, μ i • gradient (g i) x + ∑ j, ν j • gradient (h j) x = 0
  nontrivial : a ≠ 0 ∨ (μ, ν) ≠ 0

theorem KKT.fritzJohn (hk : KKT f g h x μ ν) : FritzJohn f g h x 1 μ ν :=
  ⟨hk.feasible, zero_le_one, hk.nonneg, hk.complementary, by simpa using hk.stationarity,
    .inl one_ne_zero⟩

theorem FritzJohn.kkt (hp : FritzJohn f g h x a μ ν) (ha : 0 < a) :
    KKT f g h x (a⁻¹ • μ) (a⁻¹ • ν) := by
  refine ⟨hp.feasible, fun i => mul_nonneg (inv_nonneg.mpr ha.le) (hp.nonneg i), ?_, ?_⟩
  · intro i
    simp [mul_assoc, hp.complementary]
  · simpa only [smul_add, Finset.smul_sum, inv_smul_smul₀ ha.ne', Pi.smul_apply, smul_eq_mul,
      mul_smul, smul_zero] using congrArg (fun z => a⁻¹ • z) hp.stationarity

theorem MFCQ.eq_zero_of_homogeneous (hq : MFCQ g h x) (hn : ∀ i, 0 ≤ μ i)
    (hc : ∀ i, μ i * g i x = 0)
    (hs : ∑ i, μ i • gradient (g i) x + ∑ j, ν j • gradient (h j) x = 0) :
    (μ, ν) = 0 := by
  classical
  obtain ⟨hsur, d, hd, he⟩ := hq
  have hz : ∑ i, μ i * ⟪gradient (g i) x, d⟫ = 0 := by
    simpa only [inner_add_left, sum_inner, real_inner_smul_left, he, mul_zero,
      Finset.sum_const_zero, add_zero, inner_zero_left] using congrArg (fun z => ⟪z, d⟫) hs
  have hoff (i : ι) (hi : i ∉ activeSet g x) : μ i = 0 :=
    (mul_eq_zero.mp (hc i)).resolve_right hi
  have hle : ∀ i ∈ Finset.univ, μ i * ⟪gradient (g i) x, d⟫ ≤ 0 := by
    intro i _
    by_cases hi : i ∈ activeSet g x
    · exact mul_nonpos_of_nonneg_of_nonpos (hn i) (hd i hi).le
    · rw [hoff i hi, zero_mul]
  have hμ : μ = 0 := by
    funext i
    by_cases hi : i ∈ activeSet g x
    · exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos hle).mp hz i
        (Finset.mem_univ i))).resolve_right (hd i hi).ne
    · exact hoff i hi
  refine Prod.ext hμ ?_
  funext j
  obtain ⟨v, hv⟩ := hsur (fun k => if k = j then 1 else 0)
  have hv' (k : κ) : ⟪gradient (h k) x, v⟫ = if k = j then 1 else 0 := congr_fun hv k
  simpa [inner_add_left, sum_inner, real_inner_smul_left, hv', hμ, mul_ite] using
    congrArg (fun z => ⟪z, v⟫) hs

theorem FritzJohn.objective_pos (hp : FritzJohn f g h x a μ ν) (hq : MFCQ g h x) : 0 < a := by
  refine lt_of_le_of_ne hp.objective_nonneg fun ha => ?_
  exact (hp.nontrivial.resolve_left (not_not.mpr ha.symm))
    (hq.eq_zero_of_homogeneous hp.nonneg hp.complementary (by simpa [← ha] using hp.stationarity))

theorem mfcq_iff_no_abnormal (hx : x ∈ feasibleSet g h) (f : X → ℝ) :
    MFCQ g h x ↔ ¬ ∃ μ ν, FritzJohn f g h x 0 μ ν := by
  classical
  refine ⟨fun hq ⟨_, _, hp⟩ => (lt_irrefl 0) (hp.objective_pos hq), fun hno => ?_⟩
  constructor
  · have hli : LinearIndependent ℝ (fun j => gradient (h j) x) := by
      apply Fintype.linearIndependent_iff.mpr
      intro b hb j
      by_contra hj
      exact hno ⟨0, b, hx, le_rfl, fun _ => le_rfl, fun _ => zero_mul _, by simp [hb],
        .inr fun he => hj (congr_fun (congrArg Prod.snd he) j)⟩
    intro b
    let B := Module.Basis.span hli
    obtain ⟨l, hl⟩ := (B.constr ℝ b).exists_extend
    refine ⟨(InnerProductSpace.toDual ℝ X).symm l.toContinuousLinearMap, funext fun j => ?_⟩
    dsimp only
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    have hj := LinearMap.congr_fun hl (B j)
    rw [B.constr_basis, show B j = _ from Module.Basis.span_apply hli j] at hj
    exact hj
  · have hdir (i : activeSet g x) : ∃ d ∈ linearizedCone g h x, ⟪gradient (g i) x, d⟫ < 0 := by
      by_contra! hbad
      obtain ⟨u, v, hk⟩ := exists_kkt_of_linearizedCone hx hbad
      let w := fun k => (if k = i.val then (1 : ℝ) else 0) + u k
      apply hno
      refine ⟨w, v, hx, le_rfl, fun k => add_nonneg (ite_nonneg zero_le_one le_rfl)
        (hk.nonneg k), ?_, ?_, .inr ?_⟩
      · intro k
        by_cases he : k = i.val
        · rw [he, show g i x = 0 from i.property, mul_zero]
        · simp [w, he, hk.complementary]
      · simpa [w, add_smul, Finset.sum_add_distrib, ite_smul] using hk.stationarity
      · intro he
        have hz : 1 + u i = 0 := by simpa [w] using congr_fun (congrArg Prod.fst he) i.val
        exact (add_pos_of_pos_of_nonneg one_pos (hk.nonneg i)).ne' hz
    choose d hd hlt using hdir
    refine ⟨∑ i, d i, ?_, ?_⟩
    · intro i hi
      rw [inner_sum]
      exact Finset.sum_neg' (fun j _ => (hd j).1 i hi)
        ⟨⟨i, hi⟩, Finset.mem_univ _, hlt ⟨i, hi⟩⟩
    · intro j
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i _ => (hd i).2 j

theorem exists_fritzJohn (hx : x ∈ feasibleSet g h) (hmin : IsLocalMinOn f (feasibleSet g h) x)
    (hf : DifferentiableAt ℝ f x) (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) x) : ∃ a μ ν, FritzJohn f g h x a μ ν := by
  by_cases hq : MFCQ g h x
  · obtain ⟨μ, ν, hk⟩ := hq.exists_kkt hx hmin hf hg hh
    exact ⟨1, μ, ν, hk.fritzJohn⟩
  · exact ⟨0, not_not.mp (mt (mfcq_iff_no_abnormal hx f).mpr hq)⟩

end Optimlib.NLP
