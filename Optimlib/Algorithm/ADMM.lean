/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Convergence
public import Optimlib.Convex.Biconjugate

import Mathlib.Analysis.InnerProductSpace.Continuous

@[expose] public section

set_option autoImplicit false

open Filter
open scoped RealInnerProductSpace Topology

namespace Optimlib

structure ADMMProblem (X Z Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Y] where
  f : X → EReal
  g : Z → EReal
  A : X →ₗ[ℝ] Y
  B : Z →ₗ[ℝ] Y
  b : Y
  ρ : ℝ
  ρ_pos : 0 < ρ
  proper_f : IsProperFunction f
  proper_g : IsProperFunction g
  closed_f : LowerSemicontinuous f
  closed_g : LowerSemicontinuous g
  convex_f : Convex ℝ (realEpigraph f)
  convex_g : Convex ℝ (realEpigraph g)

structure ADMMState (X Z Y : Type*) where
  x : X
  z : Z
  y : Y

variable {X Z Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

noncomputable def admmBlockObjective (f : X → EReal) (A : X →ₗ[ℝ] Y) (c y : Y) (ρ : ℝ)
    (x : X) : EReal :=
  f x + ↑(⟪y, A x + c⟫ + ρ / 2 * ‖A x + c‖ ^ 2 : ℝ)

theorem admmBlock_optimality {f : X → EReal} {A : X →ₗ[ℝ] Y} {c y : Y} {ρ : ℝ} {p : X}
    (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hp : IsMinOn (admmBlockObjective f A c y ρ) Set.univ p) :
    p ∈ effectiveDomain f ∧ ∀ x ∈ effectiveDomain f,
      (f p).toReal - (f x).toReal ≤ ⟪y + ρ • (A p + c), A x - A p⟫ := by
  rw [isMinOn_univ_iff] at hp
  have hp' : p ∈ effectiveDomain f := by
    obtain ⟨x, hx⟩ := hf.nonempty
    have h := ne_top_of_le_ne_top (EReal.add_ne_top hx (EReal.coe_ne_top _)) (hp x)
    intro he
    exact h (by rw [admmBlockObjective, he, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])
  refine ⟨hp', fun x hx => ?_⟩
  let d := A x - A p
  let r := ⟪y + ρ • (A p + c), d⟫
  have hlim : Tendsto (fun a : ℝ => r + a * (ρ / 2 * ‖d‖ ^ 2)) (𝓝[>] 0) (𝓝 r) := by
    have h : Continuous (fun a : ℝ => r + a * (ρ / 2 * ‖d‖ ^ 2)) := by fun_prop
    simpa only [zero_mul, add_zero] using
      (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with a ha
  have he := hc (x := (p, (f p).toReal)) (hf.coe_toReal hp').ge
    (y := (x, (f x).toReal)) (hf.coe_toReal hx).ge (sub_nonneg.mpr ha.2) ha.1.le
    (sub_add_cancel 1 a)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_realEpigraph] at he
  have h := (hp _).trans (add_le_add_left he _)
  have heq : A ((1 - a) • p + a • x) + c = A p + c + a • d := by
    rw [map_add, map_smul, map_smul, sub_smul, one_smul, show d = A x - A p from rfl,
      smul_sub]
    abel
  rw [admmBlockObjective, ← hf.coe_toReal hp', EReal.toReal_coe, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff, heq, inner_add_right _ _ (a • d),
    real_inner_smul_right, norm_add_sq_real _ (a • d), real_inner_smul_right, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs] at h
  dsimp only [r]
  rw [inner_add_left, real_inner_smul_left]
  apply le_of_mul_le_mul_left _ ha.1
  linarith only [h]

namespace ADMMProblem

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Y]
  (P : ADMMProblem X Z Y)

noncomputable def residual (s : ADMMState X Z Y) : Y := P.A s.x + P.B s.z - P.b

noncomputable def value (s : ADMMState X Z Y) : ℝ := (P.f s.x).toReal + (P.g s.z).toReal

structure IsSaddle (p : ADMMState X Z Y) : Prop where
  x_mem : p.x ∈ effectiveDomain P.f
  z_mem : p.z ∈ effectiveDomain P.g
  feasible : P.residual p = 0
  lower : ∀ s, s.x ∈ effectiveDomain P.f → s.z ∈ effectiveDomain P.g →
    P.value p ≤ P.value s + ⟪p.y, P.residual s⟫

structure Step (s t : ADMMState X Z Y) : Prop where
  x_min : IsMinOn (admmBlockObjective P.f P.A (P.B s.z - P.b) s.y P.ρ) Set.univ t.x
  z_min : IsMinOn (admmBlockObjective P.g P.B (P.A t.x - P.b) s.y P.ρ) Set.univ t.z
  update : t.y = s.y + P.ρ • P.residual t

def Solvable : Prop := ∀ s, ∃ t, P.Step s t

def IsOrbit (u : ℕ → ADMMState X Z Y) : Prop := ∀ i, P.Step (u i) (u (i + 1))

variable {P} {p r s t : ADMMState X Z Y} {u : ℕ → ADMMState X Z Y}

theorem Solvable.exists_orbit (h : P.Solvable) (s : ADMMState X Z Y) :
    ∃ u, u 0 = s ∧ P.IsOrbit u := by
  choose next hnext using h
  exact ⟨Nat.rec s (fun _ t => next t), rfl, fun _ => hnext _⟩

theorem Step.x_optimality (h : P.Step s t) :
    t.x ∈ effectiveDomain P.f ∧ ∀ x ∈ effectiveDomain P.f,
      (P.f t.x).toReal - (P.f x).toReal ≤
        ⟪t.y - P.ρ • (P.B t.z - P.B s.z), P.A x - P.A t.x⟫ := by
  rw [h.update, add_sub_assoc, ← smul_sub,
    show P.residual t - (P.B t.z - P.B s.z) = P.A t.x + (P.B s.z - P.b) by unfold residual; abel]
  exact admmBlock_optimality P.proper_f P.convex_f h.x_min

theorem Step.z_optimality (h : P.Step s t) :
    t.z ∈ effectiveDomain P.g ∧ ∀ z ∈ effectiveDomain P.g,
      (P.g t.z).toReal - (P.g z).toReal ≤ ⟪t.y, P.B z - P.B t.z⟫ := by
  rw [h.update, show P.residual t = P.B t.z + (P.A t.x - P.b) by unfold residual; abel]
  exact admmBlock_optimality P.proper_g P.convex_g h.z_min

variable (P) in
noncomputable def lagrangianGap (p s : ADMMState X Z Y) : ℝ :=
  P.value s + ⟪p.y, P.residual s⟫ - P.value p

theorem Step.gap_nonneg (h : P.Step s t) (hp : P.IsSaddle p) :
    0 ≤ P.lagrangianGap p t :=
  sub_nonneg.mpr (hp.lower t h.x_optimality.1 h.z_optimality.1)

theorem Step.gap_le (h : P.Step s t) (hp : P.IsSaddle p) :
    P.lagrangianGap p t ≤ -⟪t.y - p.y, P.residual t⟫ +
      P.ρ * ⟪P.B t.z - P.B s.z, P.residual t - (P.B t.z - P.B p.z)⟫ := by
  have hx := h.x_optimality.2 p.x hp.x_mem
  have hz := h.z_optimality.2 p.z hp.z_mem
  have hb := sub_eq_zero.mp hp.feasible
  have he : P.A p.x - P.A t.x = P.B t.z - P.B p.z - P.residual t := by
    unfold residual
    rw [← hb]
    abel
  rw [he, inner_sub_left, real_inner_smul_left, inner_sub_right,
    inner_sub_right _ _ (P.residual t)] at hx
  rw [← neg_sub (P.B t.z), inner_neg_right] at hz
  rw [lagrangianGap, inner_sub_left, inner_sub_right]
  unfold value
  linarith only [hx, hz]

theorem Step.inner_residual_nonpos (h : P.Step s t) (hprev : P.Step r s) :
    ⟪P.residual t, P.B t.z - P.B s.z⟫ ≤ 0 := by
  have h₁ := h.z_optimality.2 s.z hprev.z_optimality.1
  have h₂ := hprev.z_optimality.2 t.z h.z_optimality.1
  rw [← neg_sub (P.B t.z), inner_neg_right, h.update, inner_add_left, real_inner_smul_left] at h₁
  apply nonpos_of_mul_nonpos_right _ P.ρ_pos
  linarith only [h₁, h₂]

variable (P) in
noncomputable def potential (p s : ADMMState X Z Y) : ℝ :=
  (‖s.y - p.y‖ ^ 2 + P.ρ ^ 2 * ‖P.B s.z - P.B p.z‖ ^ 2) / P.ρ ^ 2

theorem potential_nonneg (P : ADMMProblem X Z Y) (p s : ADMMState X Z Y) :
    0 ≤ P.potential p s := by
  unfold potential
  positivity

theorem Step.mixed_decrease (h : P.Step s t) (hp : P.IsSaddle p) :
    ‖P.residual t - (P.B t.z - P.B s.z)‖ ^ 2 + 2 * P.lagrangianGap p t / P.ρ ≤
      P.potential p s - P.potential p t := by
  have hy : s.y - p.y = t.y - p.y - P.ρ • P.residual t := by rw [h.update]; abel
  have hz : P.B s.z - P.B p.z = P.B t.z - P.B p.z - (P.B t.z - P.B s.z) := by abel
  have hg := h.gap_le hp
  rw [inner_sub_right, real_inner_comm (P.residual t) (P.B t.z - P.B s.z),
    real_inner_comm (P.B t.z - P.B p.z)] at hg
  rw [potential, potential, hy, hz, norm_sub_sq_real, norm_sub_sq_real _ (P.ρ • _),
    norm_sub_sq_real _ (P.B t.z - P.B s.z), real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg P.ρ_pos.le, mul_pow]
  have hρ := P.ρ_pos
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hg hρ.le]

theorem Step.potential_le (h : P.Step s t) (hp : P.IsSaddle p) :
    P.potential p t ≤ P.potential p s := by
  have hg := h.gap_nonneg hp
  have hρ := P.ρ_pos
  exact sub_nonneg.mp (le_trans (by positivity) (h.mixed_decrease hp))

theorem Step.decrease (h : P.Step s t) (hprev : P.Step r s) (hp : P.IsSaddle p) :
    ‖P.residual t‖ ^ 2 + ‖P.B t.z - P.B s.z‖ ^ 2 + 2 * P.lagrangianGap p t / P.ρ ≤
      P.potential p s - P.potential p t := by
  have hm := h.mixed_decrease hp
  rw [norm_sub_sq_real] at hm
  linarith only [hm, h.inner_residual_nonpos hprev]

theorem IsSaddle.optimal (hp : P.IsSaddle p) {x : X} {z : Z} (h : P.A x + P.B z = P.b) :
    P.f p.x + P.g p.z ≤ P.f x + P.g z := by
  by_cases hx : P.f x = ⊤
  · rw [hx, EReal.top_add_of_ne_bot (P.proper_g.ne_bot _)]
    exact le_top
  by_cases hz : P.g z = ⊤
  · rw [hz, add_comm (P.f x), EReal.top_add_of_ne_bot (P.proper_f.ne_bot _)]
    exact le_top
  rw [← P.proper_f.coe_toReal hp.x_mem, ← P.proper_g.coe_toReal hp.z_mem,
    ← P.proper_f.coe_toReal hx, ← P.proper_g.coe_toReal hz, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  simpa only [value, residual, h, sub_self, inner_zero_right, add_zero] using
    hp.lower ⟨x, z, 0⟩ hx hz

private theorem IsOrbit.residual_decrease (hu : P.IsOrbit u) (hp : P.IsSaddle p) (i : ℕ) :
    ‖P.residual (u (i + 2))‖ ^ 2 ≤
      P.potential p (u (i + 1)) - P.potential p (u (i + 2)) := by
  have hg := (hu (i + 1)).gap_nonneg hp
  have hρ := P.ρ_pos
  exact le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _))
    (by positivity)) ((hu (i + 1)).decrease (hu i) hp)

theorem IsOrbit.exists_residual_sq_le (hu : P.IsOrbit u) (hp : P.IsSaddle p)
    {k : ℕ} (hk : 0 < k) :
    ∃ i < k, ‖P.residual (u (i + 2))‖ ^ 2 ≤ P.potential p (u 0) / k := by
  obtain ⟨i, hi, h⟩ := exists_le_div_of_telescope
    (v := fun i => P.potential p (u (i + 1))) (e := fun i => ‖P.residual (u (i + 2))‖ ^ 2)
    hk (P.potential_nonneg p _) (fun i _ => hu.residual_decrease hp i)
  rw [sub_zero] at h
  exact ⟨i, hi, h.trans (div_le_div_of_nonneg_right ((hu 0).potential_le hp) (by positivity))⟩

theorem IsOrbit.exists_residual_le (hu : P.IsOrbit u) (hp : P.IsSaddle p)
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hcount : P.potential p (u 0) / ε ^ 2 ≤ k) :
    ∃ i < k, ‖P.residual (u (i + 2))‖ ≤ ε := by
  obtain ⟨i, hi, h⟩ := hu.exists_residual_sq_le hp hk
  exact ⟨i, hi, le_of_sq_le_sq (le_epsilon_of_le_div hk (by positivity) h hcount) hε.le⟩

theorem IsOrbit.tendsto_residual (hu : P.IsOrbit u) (hp : P.IsSaddle p) :
    Tendsto (fun i => P.residual (u i)) atTop (𝓝 0) := by
  have ht := tendsto_zero_of_telescope (v := fun i => P.potential p (u (i + 1)))
    (fun _ => P.potential_nonneg p _) (fun _ => sq_nonneg _) (hu.residual_decrease hp)
  rw [tendsto_zero_iff_norm_tendsto_zero, ← tendsto_add_atTop_iff_nat 2]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt

theorem IsOrbit.tendsto_gap (hu : P.IsOrbit u) (hp : P.IsSaddle p) :
    Tendsto (fun i => P.lagrangianGap p (u i)) atTop (𝓝 0) := by
  have hρ := P.ρ_pos
  have ht : Tendsto (fun i => 2 * P.lagrangianGap p (u (i + 2)) / P.ρ) atTop (𝓝 0) := by
    refine tendsto_zero_of_telescope (v := fun i => P.potential p (u (i + 1)))
      (fun _ => P.potential_nonneg p _) (fun i => ?_) (fun i => ?_)
    · have hg := (hu (i + 1)).gap_nonneg hp
      exact div_nonneg (mul_nonneg (by norm_num) hg) hρ.le
    · exact le_trans (le_add_of_nonneg_left (by positivity)) ((hu (i + 1)).decrease (hu i) hp)
  rw [← tendsto_add_atTop_iff_nat 2]
  simpa only [div_mul_cancel₀ _ hρ.ne', mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    zero_mul, zero_div] using (ht.mul_const P.ρ).div_const 2

theorem IsOrbit.tendsto_value (hu : P.IsOrbit u) (hp : P.IsSaddle p) :
    Tendsto (fun i => P.value (u i)) atTop (𝓝 (P.value p)) := by
  have hi := (tendsto_const_nhds (x := p.y)).inner (𝕜 := ℝ) (hu.tendsto_residual hp)
  simpa only [lagrangianGap, sub_add_cancel, add_sub_cancel_right, inner_zero_right,
    zero_add, sub_zero] using ((hu.tendsto_gap hp).add_const (P.value p)).sub hi

theorem IsOrbit.tendsto_objective (hu : P.IsOrbit u) (hp : P.IsSaddle p) :
    Tendsto (fun i => P.f (u i).x + P.g (u i).z) atTop (𝓝 (P.f p.x + P.g p.z)) := by
  rw [← P.proper_f.coe_toReal hp.x_mem, ← P.proper_g.coe_toReal hp.z_mem, ← EReal.coe_add]
  apply (EReal.tendsto_coe.mpr (hu.tendsto_value hp)).congr'
  filter_upwards [eventually_gt_atTop 0] with i hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [value, EReal.coe_add, P.proper_f.coe_toReal (hu j).x_optimality.1,
    P.proper_g.coe_toReal (hu j).z_optimality.1]

end ADMMProblem
end Optimlib
