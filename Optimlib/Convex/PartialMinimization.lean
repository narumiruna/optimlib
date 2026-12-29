/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Optimlib.Convex.Conjugate
public import Optimlib.Problem.Basic

@[expose] public section

set_option autoImplicit false

namespace Optimlib

variable {X Y : Type*} {F : X × Y → ℝ} {C : Set (X × Y)} {x : X} {y : Y}

/-- Infimum over the second coordinate. The fiber can be empty or unbounded below. -/
noncomputable def partialValue (F : X × Y → ℝ) (C : Set (X × Y)) (x : X) : EReal :=
  optimalValue (fun y => F (x, y)) {y | (x, y) ∈ C}

/-- Strict upper bounds, unlike weak upper bounds, always have feasible witnesses. -/
theorem partialValue_lt_coe_iff {r : ℝ} :
    partialValue F C x < (r : EReal) ↔ ∃ y, (x, y) ∈ C ∧ F (x, y) < r := by
  simp only [partialValue, optimalValue, iInf_lt_iff, Set.mem_ofPred_eq, EReal.coe_lt_coe_iff,
    exists_prop]

theorem partialValue_eq_top_iff : partialValue F C x = ⊤ ↔ ¬ ∃ y, (x, y) ∈ C := by
  simp [partialValue, optimalValue, iInf_eq_top]

theorem partialValue_eq_bot_iff :
    partialValue F C x = ⊥ ↔ ∀ r : ℝ, ∃ y, (x, y) ∈ C ∧ F (x, y) < r := by
  simp only [← partialValue_lt_coe_iff]
  refine ⟨fun h r => h ▸ EReal.bot_lt_coe r, fun h => eq_bot_iff.mpr ?_⟩
  exact EReal.le_of_forall_lt_iff_le.mp fun r _ => (h r).le

/-- The effective domain includes fibers unbounded below. -/
theorem effectiveDomain_partialValue (F : X × Y → ℝ) (C : Set (X × Y)) :
    effectiveDomain (partialValue F C) = Prod.fst '' C := by
  ext x
  rw [mem_effectiveDomain, Ne, partialValue_eq_top_iff, not_not]
  exact ⟨fun ⟨y, hy⟩ => ⟨(x, y), hy, rfl⟩, fun ⟨⟨_, y⟩, hy, rfl⟩ => ⟨y, hy⟩⟩

/-- A joint minimizer solves the outer problem and attains the infimum in its fiber.
An outer minimizer alone need not lift to a joint minimizer. -/
theorem mem_minimizers_iff_partialValue :
    (x, y) ∈ minimizers F C ↔ IsMinOn (partialValue F C) Set.univ x ∧
      y ∈ minimizers (fun z => F (x, z)) {z | (x, z) ∈ C} := by
  rw [isMinOn_univ_iff]
  constructor
  · rintro ⟨hxy, hmin⟩
    refine ⟨fun u => ?_, hxy, fun z hz => hmin hz⟩
    exact (optimalValue_le _ (show y ∈ {z | (x, z) ∈ C} from hxy)).trans
      (le_optimalValue_iff.mpr fun z hz => EReal.coe_le_coe (hmin hz))
  · rintro ⟨hmin, hy⟩
    obtain ⟨hxy, heq⟩ := mem_minimizers_iff_optimalValue.mp hy
    refine ⟨hxy, ?_⟩
    rintro ⟨u, z⟩ huz
    exact EReal.coe_le_coe_iff.mp (heq.ge.trans ((hmin u).trans (optimalValue_le _
      (show z ∈ {v | (u, v) ∈ C} from huz))))

/-- Epigraph membership requires approximate witnesses at every positive tolerance,
not necessarily a witness at height `t` itself. -/
theorem mem_realEpigraph_partialValue_iff {t : ℝ} :
    (x, t) ∈ realEpigraph (partialValue F C) ↔
      ∀ ε : ℝ, 0 < ε → ∃ y, (x, y) ∈ C ∧ F (x, y) < t + ε := by
  simp only [mem_realEpigraph, ← partialValue_lt_coe_iff]
  refine ⟨fun h ε hε => h.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε)), ?_⟩
  intro h
  apply EReal.le_of_forall_lt_iff_le.mp
  intro r hr
  simpa using (h (r - t) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr))).le

variable [AddCommMonoid X] [AddCommMonoid Y] [Module ℝ X] [Module ℝ Y]

/-- Mixing two approximate witnesses proves convexity even for unattained infima. -/
theorem convex_realEpigraph_partialValue (hF : ConvexOn ℝ C F) :
    Convex ℝ (realEpigraph (partialValue F C)) := by
  rintro ⟨x, t⟩ hx ⟨u, s⟩ hu a b ha hb hab
  apply mem_realEpigraph_partialValue_iff.mpr
  intro ε hε
  obtain ⟨y, hxy, ht⟩ := mem_realEpigraph_partialValue_iff.mp hx ε hε
  obtain ⟨z, huz, hs⟩ := mem_realEpigraph_partialValue_iff.mp hu ε hε
  have h := hF.convex_strict_epigraph (x := ((x, y), t + ε)) (y := ((u, z), s + ε))
    ⟨hxy, ht⟩ ⟨huz, hs⟩ ha hb hab
  refine ⟨a • y + b • z, h.1, h.2.trans_eq ?_⟩
  change a • (t + ε) + b • (s + ε) = a • t + b • s + ε
  rw [smul_add, smul_add, add_add_add_comm, Convex.combo_self hab]

/-- Real-valued convexity on the projection requires a lower bound on each nonempty
fiber. The bound can depend on `x` and need not be attained. -/
theorem convexOn_partialValue_toReal (hF : ConvexOn ℝ C F)
    (hbound : ∀ x ∈ Prod.fst '' C, ∃ r : ℝ, ∀ y, (x, y) ∈ C → r ≤ F (x, y)) :
    ConvexOn ℝ (effectiveDomain (partialValue F C)) (fun x => (partialValue F C x).toReal) := by
  have hdom : Convex ℝ (effectiveDomain (partialValue F C)) := by
    rw [effectiveDomain_partialValue]
    exact hF.1.linear_image (LinearMap.fst ℝ X Y)
  refine ⟨hdom, ?_⟩
  intro x hx u hu a b ha hb hab
  have hmem := hdom hx hu ha hb hab
  rw [effectiveDomain_partialValue] at hmem
  obtain ⟨r, hr⟩ := hbound _ hmem
  have hne : partialValue F C (a • x + b • u) ≠ ⊥ := by
    intro h
    obtain ⟨y, hy, hlt⟩ := partialValue_eq_bot_iff.mp h r
    exact hlt.not_ge (hr y hy)
  have h := convex_realEpigraph_partialValue hF
    (x := (x, (partialValue F C x).toReal)) (y := (u, (partialValue F C u).toReal))
    (EReal.le_coe_toReal hx) (EReal.le_coe_toReal hu) ha hb hab
  exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal_le hne).trans h)

end Optimlib
