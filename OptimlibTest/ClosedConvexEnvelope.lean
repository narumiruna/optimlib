import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples.ClosedConvexEnvelope

private theorem indicator_epigraph (s : Set ℝ) :
    realEpigraph (convexIndicator s) = s ×ˢ Ici 0 := by
  ext ⟨x, t⟩
  by_cases hx : x ∈ s <;> simp [mem_realEpigraph, hx, EReal.coe_nonneg, EReal.coe_ne_top]

private theorem indicator_minorant (s : Set ℝ) :
    ∃ a : ℝ →ᴬ[ℝ] ℝ, ∀ y, (a y : EReal) ≤ convexIndicator s y := by
  refine ⟨0, fun y => ?_⟩
  by_cases hy : y ∈ s <;> simp [hy]

private theorem indicator_envelope {s : Set ℝ} (hs : s.Nonempty) :
    fenchelConjugate (fenchelConjugate (convexIndicator s)) =
      convexIndicator (closure (convexHull ℝ s)) := by
  have he := realEpigraph_biconjugate (isProperFunction_convexIndicator_iff.mpr hs)
    (indicator_minorant s)
  rw [indicator_epigraph, convexHull_prod, (convex_Ici _).convexHull_eq, closure_prod_eq,
    isClosed_Ici.closure_eq, ← indicator_epigraph] at he
  funext x
  apply le_antisymm
  · apply EReal.le_of_forall_lt_iff_le.mp
    intro t ht
    change (x, t) ∈ realEpigraph _
    rw [he]
    exact ht.le
  apply EReal.le_of_forall_lt_iff_le.mp
  intro t ht
  change (x, t) ∈ realEpigraph _
  rw [← he]
  exact ht.le

theorem twoPoint_biconjugate :
    fenchelConjugate (fenchelConjugate (convexIndicator ({-1, 1} : Set ℝ))) =
      convexIndicator (Icc (-1) 1) := by
  rw [indicator_envelope (insert_nonempty _ _), convexHull_pair, segment_eq_Icc (by norm_num),
    isClosed_Icc.closure_eq]

theorem twoPoint_closure_insufficient :
    let f := convexIndicator ({-1, 1} : Set ℝ)
    (0, 0) ∈ realEpigraph (fenchelConjugate (fenchelConjugate f)) ∧
      (0, 0) ∉ closure (realEpigraph f) := by
  have hc : IsClosed ({-1, 1} : Set ℝ) := isClosed_singleton.insert _
  dsimp only
  rw [twoPoint_biconjugate, indicator_epigraph, indicator_epigraph,
    (hc.prod isClosed_Ici).closure_eq]
  norm_num

theorem twoPoint_greatest :
    let f := convexIndicator ({-1, 1} : Set ℝ)
    IsGreatest {g : ℝ → EReal | g ≤ f ∧ LowerSemicontinuous g ∧ Convex ℝ (realEpigraph g)}
      (convexIndicator (Icc (-1) 1)) := by
  rw [← twoPoint_biconjugate]
  exact isGreatest_biconjugate (isProperFunction_convexIndicator_iff.mpr (insert_nonempty _ _))
    (indicator_minorant _)

theorem openInterval_biconjugate :
    fenchelConjugate (fenchelConjugate (convexIndicator (Ioo (-1 : ℝ) 1))) =
      convexIndicator (Icc (-1) 1) := by
  rw [indicator_envelope (nonempty_Ioo.mpr (by norm_num)), (convex_Ioo _ _).convexHull_eq,
    closure_Ioo (by norm_num)]

theorem openInterval_hull_insufficient :
    let f := convexIndicator (Ioo (-1 : ℝ) 1)
    (1, 0) ∈ realEpigraph (fenchelConjugate (fenchelConjugate f)) ∧
      (1, 0) ∉ convexHull ℝ (realEpigraph f) := by
  dsimp only
  rw [openInterval_biconjugate, indicator_epigraph, indicator_epigraph,
    ((convex_Ioo _ _).prod (convex_Ici _)).convexHull_eq]
  norm_num

theorem closedInterval_recovery :
    let f := convexIndicator (Icc (-1 : ℝ) 1)
    fenchelConjugate (fenchelConjugate f) = f := by
  dsimp only
  apply fenchelMoreau
  · exact isProperFunction_convexIndicator_iff.mpr (nonempty_Icc.mpr (by norm_num))
  · rw [indicator_epigraph]
    exact (convex_Icc _ _).prod (convex_Ici _)
  · rw [lowerSemicontinuous_iff_isClosed_realEpigraph, indicator_epigraph]
    exact isClosed_Icc.prod isClosed_Ici

theorem twoPoint_idempotence :
    let f := convexIndicator ({-1, 1} : Set ℝ)
    let g := fenchelConjugate (fenchelConjugate f)
    IsProperFunction g ∧ fenchelConjugate (fenchelConjugate g) = g := by
  intro f g
  have hf : IsProperFunction f := isProperFunction_convexIndicator_iff.mpr (insert_nonempty _ _)
  exact ⟨hf.biconjugate (indicator_minorant _), biconjugate_idempotent hf (indicator_minorant _)⟩

theorem monotone_not_strict :
    let f := convexIndicator (Icc (-1 : ℝ) 1)
    let g := convexIndicator ({-1, 1} : Set ℝ)
    f < g ∧ fenchelConjugate (fenchelConjugate f) = fenchelConjugate (fenchelConjugate g) := by
  intro f g
  have hfg : f ≤ g := twoPoint_greatest.1.1
  refine ⟨lt_of_le_not_ge hfg (fun h => ?_), le_antisymm (biconjugate_mono hfg) ?_⟩
  · have h0 := h 0
    norm_num [f, g, convexIndicator] at h0
  · unfold f g
    rw [twoPoint_biconjugate, closedInterval_recovery]

theorem negSquare_no_minorant :
    let f := fun x : ℝ => (↑(-(x ^ 2)) : EReal)
    IsProperFunction f ∧ (¬ ∃ a : ℝ →ᴬ[ℝ] ℝ, ∀ y, (a y : EReal) ≤ f y) ∧
      fenchelConjugate (fenchelConjugate f) = ⊥ ∧
      ¬ IsProperFunction (fenchelConjugate (fenchelConjugate f)) := by
  intro f
  have hf : IsProperFunction f := ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hn : ¬ ∃ a : ℝ →ᴬ[ℝ] ℝ, ∀ y, (a y : EReal) ≤ f y := by
    rintro ⟨a, ha⟩
    let t := 1 - a 0
    have h (y : ℝ) : a.contLinear y = a y - a 0 := by
      simpa using a.contLinear_apply_vsub y 0
    have hneg := h (-t)
    rw [map_neg, h] at hneg
    have hb (y : ℝ) : a y ≤ -(y ^ 2) := EReal.coe_le_coe_iff.mp (ha y)
    have h0 : a 0 ≤ -(t ^ 2) := by linarith only [hneg, hb t, hb (-t)]
    unfold t at h0
    nlinarith [sq_nonneg (a 0 - 1 / 2)]
  have hbot : fenchelConjugate (fenchelConjugate f) = ⊥ := by
    funext x
    rw [biconjugate_eq_iSup_affine_minorants hf]
    exact bot_unique (iSup₂_le fun a ha => (hn ⟨a, ha⟩).elim)
  exact ⟨hf, hn, hbot, fun hp => hp.ne_bot 0 (congrFun hbot 0)⟩

end Optimlib.Examples.ClosedConvexEnvelope

#print axioms Optimlib.biconjugate_mono
#print axioms Optimlib.biconjugate_eq_iSup_affine_minorants
#print axioms Optimlib.IsProperFunction.biconjugate
#print axioms Optimlib.biconjugate_idempotent
#print axioms Optimlib.realEpigraph_biconjugate
#print axioms Optimlib.isGreatest_biconjugate
#print axioms Optimlib.fenchelMoreau
#print axioms Optimlib.Examples.ClosedConvexEnvelope.twoPoint_biconjugate
#print axioms Optimlib.Examples.ClosedConvexEnvelope.twoPoint_closure_insufficient
#print axioms Optimlib.Examples.ClosedConvexEnvelope.twoPoint_greatest
#print axioms Optimlib.Examples.ClosedConvexEnvelope.openInterval_biconjugate
#print axioms Optimlib.Examples.ClosedConvexEnvelope.openInterval_hull_insufficient
#print axioms Optimlib.Examples.ClosedConvexEnvelope.closedInterval_recovery
#print axioms Optimlib.Examples.ClosedConvexEnvelope.twoPoint_idempotence
#print axioms Optimlib.Examples.ClosedConvexEnvelope.monotone_not_strict
#print axioms Optimlib.Examples.ClosedConvexEnvelope.negSquare_no_minorant
