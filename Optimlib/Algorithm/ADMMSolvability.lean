module

public import Optimlib.Algorithm.ADMM
public import Optimlib.Convex.RecessionFunction
public import Optimlib.Convex.StrongSubdiff

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Continuous

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {X Z Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {f : X → EReal} {c y : Y} {ρ : ℝ}

section Normed

variable [NormedSpace ℝ X] {A : X →ₗ[ℝ] Y}

@[simp] theorem effectiveDomain_admmBlockObjective (f : X → EReal) (A : X →ₗ[ℝ] Y)
    (c y : Y) (ρ : ℝ) : effectiveDomain (admmBlockObjective f A c y ρ) = effectiveDomain f := by
  ext x
  simp only [mem_effectiveDomain, admmBlockObjective, ne_eq, EReal.add_coe_eq_top_iff]

theorem isProperFunction_admmBlockObjective (hf : IsProperFunction f) :
    IsProperFunction (admmBlockObjective f A c y ρ) := by
  refine ⟨fun x => EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot x, EReal.coe_ne_bot _⟩, ?_⟩
  rw [effectiveDomain_admmBlockObjective]
  exact hf.nonempty

theorem lowerSemicontinuous_admmBlockObjective [FiniteDimensional ℝ X]
    (hl : LowerSemicontinuous f) : LowerSemicontinuous (admmBlockObjective f A c y ρ) := by
  have hA := A.continuous_of_finiteDimensional
  unfold admmBlockObjective
  exact hl.add' (EReal.continuous_coe_iff.mpr (by fun_prop)).lowerSemicontinuous
    (fun _ => EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))

theorem convex_realEpigraph_admmBlockObjective (hc : Convex ℝ (realEpigraph f)) (hρ : 0 ≤ ρ) :
    Convex ℝ (realEpigraph (admmBlockObjective f A c y ρ)) := by
  let q := fun x => ⟪y, A x + c⟫ + ρ / 2 * ‖A x + c‖ ^ 2
  have he (x : X) (r : ℝ) : (x, r) ∈ realEpigraph (admmBlockObjective f A c y ρ) ↔
      (x, r - q x) ∈ realEpigraph f := by
    change f x + (q x : EReal) ≤ r ↔ f x ≤ (↑(r - q x) : EReal)
    rw [EReal.coe_sub, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))]
  rintro ⟨x, r⟩ hx ⟨z, s⟩ hz a b ha hb hab
  have h := hc ((he x r).mp hx) ((he z s).mp hz) ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h ⊢
  refine (he _ _).mpr (le_trans h (EReal.coe_le_coe ?_))
  change a * (r - q x) + b * (s - q z) ≤ a * r + b * s - q (a • x + b • z)
  have hs := ((convexOn_univ_norm (E := Y)).pow (fun _ _ => norm_nonneg _) 2).2
    (Set.mem_univ (A x + c)) (Set.mem_univ (A z + c)) ha hb hab
  have heq : A (a • x + b • z) + c = a • (A x + c) + b • (A z + c) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm (a • A x),
      ← add_smul, hab, one_smul]
  simp only [smul_eq_mul, Pi.pow_apply] at hs
  unfold q
  rw [heq, inner_add_right y (a • _), real_inner_smul_right, real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left hs hρ]

theorem recessionFunction_admmBlockObjective_of_map_eq_zero {d : X} (hd : A d = 0) :
    recessionFunction (admmBlockObjective f A c y ρ) d = recessionFunction f d := by
  rw [recessionFunction, effectiveDomain_admmBlockObjective, recessionFunction]
  refine iSup_congr fun x => iSup_congr fun _ => ?_
  rw [admmBlockObjective, admmBlockObjective, map_add, hd, add_zero,
    EReal.add_sub_add_comm (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)),
    EReal.sub_self (EReal.coe_ne_top _) (EReal.coe_ne_bot _), add_zero]

theorem admmBlock_minimizer_eq_of_injective {p q : X} (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hρ : 0 < ρ) (hA : Function.Injective A)
    (hp : IsMinOn (admmBlockObjective f A c y ρ) Set.univ p)
    (hq : IsMinOn (admmBlockObjective f A c y ρ) Set.univ q) : p = q := by
  obtain ⟨hpd, h₁⟩ := admmBlock_optimality hf hc hp
  obtain ⟨hqd, h₂⟩ := admmBlock_optimality hf hc hq
  have h := h₁ q hqd
  rw [← neg_sub (A p), inner_neg_right] at h
  apply hA
  by_contra hne
  have he : ⟪y + ρ • (A p + c), A p - A q⟫ - ⟪y + ρ • (A q + c), A p - A q⟫ =
      ρ * ‖A p - A q‖ ^ 2 := by
    rw [← inner_sub_left, add_sub_add_left_eq_sub, ← smul_sub, add_sub_add_right_eq_sub,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith only [h, h₂ p hpd, he, mul_pos hρ (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))]

end Normed

private theorem exists_quadratic_pos {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ 0 < a * t ^ 2 + b * t + c := by
  obtain ⟨t, ht⟩ := exists_gt (max 1 ((|c| - b) / a))
  obtain ⟨ht₁, ht₂⟩ := max_lt_iff.mp ht
  have ht₀ : 0 < t := zero_lt_one.trans ht₁
  refine ⟨t, ht₀.le, ?_⟩
  linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ ha).mp ht₂) ht₀,
    mul_le_mul_of_nonneg_left ht₁.le (abs_nonneg c), neg_le_abs c]

variable [InnerProductSpace ℝ X] {A : X →ₗ[ℝ] Y}

theorem isStronglyConvex_admmBlockObjective {μ : ℝ} (hs : IsStronglyConvex f μ) (hρ : 0 ≤ ρ) :
    IsStronglyConvex (admmBlockObjective f A c y ρ) μ := by
  unfold IsStronglyConvex
  convert convex_realEpigraph_admmBlockObjective (A := A) (c := c) (y := y) hs hρ using 2
  funext x
  rw [admmBlockObjective, admmBlockObjective, sub_eq_add_neg, sub_eq_add_neg, add_right_comm]

variable [FiniteDimensional ℝ X]

theorem recessionFunction_admmBlockObjective_of_map_ne_zero {d : X} (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) (hρ : 0 < ρ) (hd : A d ≠ 0) :
    recessionFunction (admmBlockObjective f A c y ρ) d = ⊤ := by
  have hF : IsProperFunction (admmBlockObjective f A c y ρ) := isProperFunction_admmBlockObjective hf
  apply top_unique
  refine EReal.le_of_forall_lt_iff_le.mp fun r hr => False.elim ?_
  have hray := (mem_recessionCone_realEpigraph_iff hF (convex_realEpigraph_admmBlockObjective hc hρ.le)
    (lowerSemicontinuous_admmBlockObjective hl) (p := (d, r))).mpr hr.le
  obtain ⟨x, hx⟩ := hF.nonempty
  obtain ⟨a, ha⟩ := mem_effectiveDomain_iff_exists_mem_realEpigraph.mp hx
  obtain ⟨u, hu⟩ := (hf.fenchelConjugate hc hl).nonempty
  obtain ⟨b, hb⟩ := mem_effectiveDomain_iff_exists_mem_realEpigraph.mp hu
  have hq := mul_pos (half_pos hρ) (sq_pos_of_pos (norm_pos_iff.mpr hd))
  obtain ⟨t, ht, hpos⟩ := exists_quadratic_pos hq
    (⟪u, d⟫ + ⟪y, A d⟫ + ρ * ⟪A x + c, A d⟫ - r)
    (⟪u, x⟫ - b + ⟪y, A x + c⟫ + ρ / 2 * ‖A x + c‖ ^ 2 - a)
  have h : admmBlockObjective f A c y ρ (x + t • d) ≤ (↑(a + t * r) : EReal) := hray _ ha t ht
  have hbound := (add_le_add_left (fenchelConjugate_le_coe_iff.mp hb (x + t • d)) _).trans h
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, map_add, map_smul, add_right_comm _ (t • A d),
    inner_add_right, real_inner_smul_right, inner_add_right y _ (t • A d), real_inner_smul_right,
    norm_add_sq_real _ (t • A d), real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at hbound
  linarith only [hpos, hbound]

theorem exists_isMinOn_admmBlockObjective_of_recessionFunction_pos (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) (hρ : 0 < ρ)
    (h : ∀ d ≠ 0, A d = 0 → 0 < recessionFunction f d) :
    ∃ x, IsMinOn (admmBlockObjective f A c y ρ) Set.univ x := by
  have hpos : ∀ d ≠ 0, 0 < recessionFunction (admmBlockObjective f A c y ρ) d := by
    intro d hd
    by_cases hAd : A d = 0
    · rw [recessionFunction_admmBlockObjective_of_map_eq_zero hAd]
      exact h d hd hAd
    rw [recessionFunction_admmBlockObjective_of_map_ne_zero hf hc hl hρ hAd]
    exact EReal.zero_lt_top
  obtain ⟨x, _, hx⟩ := exists_isMinOn_of_recessionFunction_pos (isProperFunction_admmBlockObjective hf)
    (convex_realEpigraph_admmBlockObjective hc hρ.le) (lowerSemicontinuous_admmBlockObjective hl) hpos
  exact ⟨x, hx⟩

theorem existsUnique_isMinOn_admmBlockObjective_of_injective (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) (hρ : 0 < ρ)
    (hA : Function.Injective A) :
    ∃! x, IsMinOn (admmBlockObjective f A c y ρ) Set.univ x := by
  obtain ⟨x, hx⟩ := exists_isMinOn_admmBlockObjective_of_recessionFunction_pos
    (A := A) (c := c) (y := y) hf hc hl hρ fun d hd he => (hd (hA (he.trans (map_zero A).symm))).elim
  exact ⟨x, hx, fun _ hz => admmBlock_minimizer_eq_of_injective hf hc hρ hA hz hx⟩

theorem existsUnique_isMinOn_admmBlockObjective_of_isStronglyConvex {μ : ℝ}
    (hf : IsProperFunction f) (hl : LowerSemicontinuous f) (hρ : 0 ≤ ρ)
    (hs : IsStronglyConvex f μ) (hμ : 0 < μ) :
    ∃! x, IsMinOn (admmBlockObjective f A c y ρ) Set.univ x := by
  have hF : IsProperFunction (admmBlockObjective f A c y ρ) := isProperFunction_admmBlockObjective hf
  have hsF := isStronglyConvex_admmBlockObjective (A := A) (c := c) (y := y) hs hρ
  obtain ⟨x, hx⟩ := hsF.exists_mem_convexSubdiff hF (lowerSemicontinuous_admmBlockObjective hl) hμ 0
  refine ⟨x, (zero_mem_convexSubdiff_iff hF x).mp hx, fun z hz => ?_⟩
  have hle := isMinOn_univ_iff.mp hz x
  have h := hsF.quadratic_support hF hx (ne_top_of_le_ne_top hx.1 hle)
  rw [inner_zero_left, add_zero] at h
  by_contra hne
  linarith only [h, EReal.toReal_le_toReal hle (hF.ne_bot z) hx.1,
    mul_pos (half_pos hμ) (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))]

namespace ADMMProblem

variable [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Y]
  (P : ADMMProblem X Z Y)

theorem solvable_of_recessionFunction_pos
    (hf : ∀ d ≠ 0, P.A d = 0 → 0 < recessionFunction P.f d)
    (hg : ∀ d ≠ 0, P.B d = 0 → 0 < recessionFunction P.g d) : P.Solvable := by
  intro s
  obtain ⟨x, hx⟩ := exists_isMinOn_admmBlockObjective_of_recessionFunction_pos
    (c := P.B s.z - P.b) (y := s.y) P.proper_f P.convex_f P.closed_f P.ρ_pos hf
  obtain ⟨z, hz⟩ := exists_isMinOn_admmBlockObjective_of_recessionFunction_pos
    (c := P.A x - P.b) (y := s.y) P.proper_g P.convex_g P.closed_g P.ρ_pos hg
  exact ⟨⟨x, z, s.y + P.ρ • (P.A x + P.B z - P.b)⟩, hx, hz, rfl⟩

theorem exists_orbit_of_recessionFunction_pos
    (hf : ∀ d ≠ 0, P.A d = 0 → 0 < recessionFunction P.f d)
    (hg : ∀ d ≠ 0, P.B d = 0 → 0 < recessionFunction P.g d) (s : ADMMState X Z Y) :
    ∃ u, u 0 = s ∧ P.IsOrbit u :=
  (P.solvable_of_recessionFunction_pos hf hg).exists_orbit s

private theorem existsUnique_step_of_blocks
    (hf : ∀ c y, ∃! x, IsMinOn (admmBlockObjective P.f P.A c y P.ρ) Set.univ x)
    (hg : ∀ c y, ∃! z, IsMinOn (admmBlockObjective P.g P.B c y P.ρ) Set.univ z)
    (s : ADMMState X Z Y) : ∃! t, P.Step s t := by
  obtain ⟨x, hx, hxu⟩ := hf (P.B s.z - P.b) s.y
  obtain ⟨z, hz, hzu⟩ := hg (P.A x - P.b) s.y
  refine ⟨⟨x, z, s.y + P.ρ • (P.A x + P.B z - P.b)⟩, ⟨hx, hz, rfl⟩, ?_⟩
  rintro ⟨a, b, d⟩ h
  have ha : a = x := hxu a h.x_min
  subst a
  have hb : b = z := hzu b h.z_min
  subst b
  exact congrArg (ADMMState.mk x z) h.update

theorem existsUnique_step_of_injective (hA : Function.Injective P.A) (hB : Function.Injective P.B)
    (s : ADMMState X Z Y) : ∃! t, P.Step s t :=
  P.existsUnique_step_of_blocks
    (fun _ _ => existsUnique_isMinOn_admmBlockObjective_of_injective
      P.proper_f P.convex_f P.closed_f P.ρ_pos hA)
    (fun _ _ => existsUnique_isMinOn_admmBlockObjective_of_injective
      P.proper_g P.convex_g P.closed_g P.ρ_pos hB) s

theorem solvable_of_injective (hA : Function.Injective P.A) (hB : Function.Injective P.B) :
    P.Solvable :=
  fun s => (P.existsUnique_step_of_injective hA hB s).exists

theorem existsUnique_step_of_isStronglyConvex {μ ν : ℝ}
    (hf : IsStronglyConvex P.f μ) (hg : IsStronglyConvex P.g ν) (hμ : 0 < μ) (hν : 0 < ν)
    (s : ADMMState X Z Y) : ∃! t, P.Step s t :=
  P.existsUnique_step_of_blocks
    (fun _ _ => existsUnique_isMinOn_admmBlockObjective_of_isStronglyConvex
      P.proper_f P.closed_f P.ρ_pos.le hf hμ)
    (fun _ _ => existsUnique_isMinOn_admmBlockObjective_of_isStronglyConvex
      P.proper_g P.closed_g P.ρ_pos.le hg hν) s

theorem solvable_of_isStronglyConvex {μ ν : ℝ}
    (hf : IsStronglyConvex P.f μ) (hg : IsStronglyConvex P.g ν) (hμ : 0 < μ) (hν : 0 < ν) :
    P.Solvable :=
  fun s => (P.existsUnique_step_of_isStronglyConvex hf hg hμ hν s).exists

end ADMMProblem

end Optimlib
