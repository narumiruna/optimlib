import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

noncomputable section

namespace Optimlib.Examples.SeparableProx

theorem empty_blocks (g : Fin 0 → ℝ → EReal) (x u : EuclideanSpace ℝ (Fin 0)) :
    separableSum g x = 0 ∧ IsProperFunction (separableSum g) ∧
    Convex ℝ (realEpigraph (separableSum g)) ∧ LowerSemicontinuous (separableSum g) ∧
    u ∈ convexSubdiff (separableSum g) x ∧ prox (separableSum g) 1 x = x := by
  have hg : ∀ i, IsProperFunction (g i) := fun i => Fin.elim0 i
  exact ⟨by simp [separableSum], isProperFunction_separableSum hg,
    convex_realEpigraph_separableSum hg (fun i => Fin.elim0 i),
    lowerSemicontinuous_separableSum hg (fun i => Fin.elim0 i),
    (mem_convexSubdiff_separableSum_iff hg).mpr (fun i => Fin.elim0 i),
    PiLp.ext fun i => Fin.elim0 i⟩

theorem improper_block :
    ¬IsProperFunction (separableSum (fun i : Bool => fun _ : ℝ =>
      if i then (⊤ : EReal) else 0)) := by
  intro h
  obtain ⟨z, hz⟩ := (isProperFunction_separableSum_iff.mp h true).nonempty
  exact hz rfl

theorem conjugate_cross_check {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {g : ∀ i, E i → EReal} (hg : ∀ i, IsProperFunction (g i)) (x u : PiLp 2 E) :
    (⟪u, x⟫ : EReal) = separableSum g x + ∑ i, fenchelConjugate (g i) (u i) ↔
      ∀ i, u i ∈ convexSubdiff (g i) (x i) := by
  rw [← fenchelConjugate_separable_sum hg, ← mem_convexSubdiff_separableSum_iff hg,
    ← fenchelYoung_eq_iff (isProperFunction_separableSum hg)]
  rfl

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

abbrev Block : Bool → Type
  | false => ℝ
  | true => Plane

local instance : ∀ i, NormedAddCommGroup (Block i)
  | false => inferInstanceAs (NormedAddCommGroup ℝ)
  | true => inferInstanceAs (NormedAddCommGroup Plane)

local instance : ∀ i, InnerProductSpace ℝ (Block i)
  | false => inferInstanceAs (InnerProductSpace ℝ ℝ)
  | true => inferInstanceAs (InnerProductSpace ℝ Plane)

local instance : ∀ i, FiniteDimensional ℝ (Block i)
  | false => inferInstanceAs (FiniteDimensional ℝ ℝ)
  | true => inferInstanceAs (FiniteDimensional ℝ Plane)

local notation "Mixed" => PiLp 2 Block

def point (a : ℝ) (v : Plane) : Mixed := WithLp.toLp 2 fun
  | false => a
  | true => v

theorem replace_mixed (a b : ℝ) (v w : Plane) :
    blockReplace (point a v) false b = point b v ∧
    blockReplace (point a v) true w = point a w ∧
    ⟪point b w, blockReplace (point a v) false b - point a v⟫ = ⟪b, b - a⟫ ∧
    ‖blockReplace (point a v) true w‖ ^ 2 - ‖point a v‖ ^ 2 = ‖w‖ ^ 2 - ‖v‖ ^ 2 := by
  refine ⟨?_, ?_, inner_blockReplace_sub (point b w) (point a v) false b, ?_⟩
  · apply PiLp.ext
    rintro (_ | _) <;> simp <;> rfl
  · apply PiLp.ext
    rintro (_ | _) <;> simp <;> rfl
  · have h := norm_sub_sq_blockReplace_sub (point a v) 0 true w
    rw [sub_zero, sub_zero] at h
    change _ = ‖w - (0 : Plane)‖ ^ 2 - ‖v - (0 : Plane)‖ ^ 2 at h
    simpa using h

def penalty : ∀ i, Block i → EReal
  | false => fun a : ℝ => ↑|a|
  | true => convexIndicator {(0 : Plane)}

private theorem proper : ∀ i, IsProperFunction (penalty i)
  | false => isProperFunction_coe (fun a : ℝ => |a|)
  | true => isProperFunction_convexIndicator_iff.mpr (Set.singleton_nonempty _)

private theorem convex : ∀ i, Convex ℝ (realEpigraph (penalty i))
  | false => convex_realEpigraph_coe_iff.mpr
    ((convexOn_norm convex_univ).congr fun a _ => Real.norm_eq_abs a)
  | true => convex_realEpigraph_convexIndicator (convex_singleton _)

private theorem closed : ∀ i, LowerSemicontinuous (penalty i)
  | false => (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
  | true => by
    change LowerSemicontinuous (convexIndicator {(0 : Plane)})
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
    exact isClosed_singleton.prod isClosed_Ici

theorem mixed_prox (v : Plane) :
    prox (separableSum penalty) 2 (point 3 v) = point 1 0 := by
  apply PiLp.ext
  intro i
  rw [prox_separableSum_apply proper convex closed (by norm_num)]
  cases i
  · change prox (fun a : ℝ => (↑|a| : EReal)) 2 3 = 1
    norm_num [prox_abs (by norm_num : (0 : ℝ) < 2), softThreshold]
  · change prox (convexIndicator {(0 : Plane)}) 2 v = 0
    rw [prox_convexIndicator_eq_iff (Set.singleton_nonempty _) isClosed_singleton
      (convex_singleton _) (by norm_num), mem_minimizers_iff, isMinOn_iff]
    simp

theorem infeasible_input (v : Plane) (hv : v ≠ 0) :
    point 3 v ∉ effectiveDomain (separableSum penalty) ∧
    convexSubdiff (separableSum penalty) (point 3 v) = ∅ ∧
    prox (separableSum penalty) 2 (point 3 v) ∈ effectiveDomain (separableSum penalty) := by
  have h : point 3 v ∉ effectiveDomain (separableSum penalty) := by
    intro hx
    have hmem := (mem_effectiveDomain_separableSum_iff proper).mp hx true
    change v ∈ effectiveDomain (convexIndicator {(0 : Plane)}) at hmem
    rw [effectiveDomain_convexIndicator] at hmem
    exact hv hmem
  refine ⟨h, Set.eq_empty_iff_forall_notMem.mpr (fun _ hu => h hu.1), ?_⟩
  rw [mixed_prox, mem_effectiveDomain_separableSum_iff proper]
  rintro (_ | _)
  · exact EReal.coe_ne_top _
  · change (0 : Plane) ∈ effectiveDomain (convexIndicator {(0 : Plane)})
    simp

theorem infeasible_example :
    let x := point 3 !₂[3, 4]
    separableSum penalty x = ⊤ ∧ prox (separableSum penalty) 2 x = point 1 0 ∧
    prox (separableSum penalty) 2 x ≠ x := by
  have hv : (!₂[3, 4] : Plane) ≠ 0 := by
    intro h
    have h₀ := congrArg (fun v : Plane => v 0) h
    norm_num at h₀
  obtain ⟨h, _, hprox⟩ := infeasible_input _ hv
  exact ⟨not_ne_iff.mp h, mixed_prox _, fun he => h (he ▸ hprox)⟩

end Optimlib.Examples.SeparableProx

#print axioms Optimlib.blockReplace
#print axioms Optimlib.blockReplace_apply_same
#print axioms Optimlib.blockReplace_apply_of_ne
#print axioms Optimlib.sum_blockReplace_sub
#print axioms Optimlib.norm_blockReplace_sub
#print axioms Optimlib.norm_sub_sq_blockReplace_sub
#print axioms Optimlib.inner_blockReplace_sub
#print axioms Optimlib.separableSum
#print axioms Optimlib.mem_effectiveDomain_separableSum_iff
#print axioms Optimlib.isProperFunction_separableSum_iff
#print axioms Optimlib.isProperFunction_separableSum
#print axioms Optimlib.toReal_separableSum
#print axioms Optimlib.lowerSemicontinuous_separableSum_iff
#print axioms Optimlib.lowerSemicontinuous_separableSum
#print axioms Optimlib.blockReplace_mem_effectiveDomain
#print axioms Optimlib.toReal_separableSum_blockReplace_sub
#print axioms Optimlib.convex_realEpigraph_separableSum_iff
#print axioms Optimlib.convex_realEpigraph_separableSum
#print axioms Optimlib.mem_convexSubdiff_separableSum_iff
#print axioms Optimlib.prox_separableSum_apply
#print axioms Optimlib.Examples.SeparableProx.empty_blocks
#print axioms Optimlib.Examples.SeparableProx.improper_block
#print axioms Optimlib.Examples.SeparableProx.conjugate_cross_check
#print axioms Optimlib.Examples.SeparableProx.Block
#print axioms Optimlib.Examples.SeparableProx.point
#print axioms Optimlib.Examples.SeparableProx.replace_mixed
#print axioms Optimlib.Examples.SeparableProx.penalty
#print axioms Optimlib.Examples.SeparableProx.mixed_prox
#print axioms Optimlib.Examples.SeparableProx.infeasible_input
#print axioms Optimlib.Examples.SeparableProx.infeasible_example
