module

public import Optimlib.Convex.CompactHull
public import Optimlib.Convex.DirectionalMax
public import Optimlib.Convex.PointwiseSup
public import Optimlib.Convex.SupportFunction

public section

set_option autoImplicit false

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem convexSubdiff_subset_of_le_of_eq {f g : H → ℝ} {x : H}
    (hle : f ≤ g) (he : f x = g x) :
    convexSubdiff (fun y => (f y : EReal)) x ⊆ convexSubdiff (fun y => (g y : EReal)) x := by
  intro u hu
  rw [mem_convexSubdiff_coe_iff, ← he]
  exact fun y => (mem_convexSubdiff_coe_iff.mp hu y).trans (hle y)

variable [Finite ι] [Nonempty ι] [FiniteDimensional ℝ H] {f : ι → H → ℝ}

theorem exists_active_convexDirectionalDeriv_eq (hc : ∀ i, ConvexOn ℝ univ (f i)) (x d : H) :
    ∃ i, f i x = ⨆ j, f j x ∧
      convexDirectionalDeriv (fun y => (f i y : EReal)) x d =
        convexDirectionalDeriv (fun y => ((⨆ j, f j y : ℝ) : EReal)) x d := by
  let F := fun x => ⨆ i, f i x
  have hF : ConvexOn ℝ univ F := convexOn_ciSup_of_bddAbove hc fun _ => Finite.bddAbove_range _
  have he : ∃ᶠ t : ℝ in 𝓝[>] 0, ∃ i, f i (x + t • d) = F (x + t • d) :=
    (Eventually.of_forall fun _ => exists_eq_ciSup_of_finite).frequently
  obtain ⟨i, hi⟩ := frequently_exists.mp he
  have ht : Tendsto (fun t : ℝ => x + t • d) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous (fun t : ℝ => x + t • d) := by fun_prop
    simpa only [zero_smul, add_zero] using h.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have heq : f i x = F x := tendsto_nhds_unique_of_frequently_eq
    (((hc i).continuousOn isOpen_univ).continuousAt univ_mem |>.tendsto.comp ht)
    ((hF.continuousOn isOpen_univ).continuousAt univ_mem |>.tendsto.comp ht) hi
  refine ⟨i, heq, tendsto_nhds_unique_of_frequently_eq
    (tendsto_convexDirectionalDeriv (isProperFunction_coe (f i))
      (convex_realEpigraph_coe_iff.mpr (hc i)) (EReal.coe_ne_top _) d)
    (tendsto_convexDirectionalDeriv (isProperFunction_coe F)
      (convex_realEpigraph_coe_iff.mpr hF) (EReal.coe_ne_top _) d) ?_⟩
  exact hi.mono fun t h => by rw [heq, h]

theorem convexDirectionalDeriv_finite_iSup (hc : ∀ i, ConvexOn ℝ univ (f i)) (x d : H) :
    convexDirectionalDeriv (fun y => ((⨆ i, f i y : ℝ) : EReal)) x d =
      ⨆ i, ⨆ (_ : f i x = ⨆ j, f j x), convexDirectionalDeriv (fun y => (f i y : EReal)) x d := by
  obtain ⟨i, hi, he⟩ := exists_active_convexDirectionalDeriv_eq hc x d
  refine le_antisymm (he.ge.trans (le_iSup₂ (f := fun j _ =>
    convexDirectionalDeriv (fun y => (f j y : EReal)) x d) i hi)) (iSup₂_le fun j hj => ?_)
  obtain ⟨u, hu, hu'⟩ := exists_mem_convexSubdiff_eq_convexDirectionalDeriv
    (isProperFunction_coe (f j)) (convex_realEpigraph_coe_iff.mpr (hc j)) (x := x) (by simp) d
  rw [← hu']
  exact (mem_convexSubdiff_iff_le_convexDirectionalDeriv
    (isProperFunction_coe (fun y => ⨆ i, f i y)) (EReal.coe_ne_top _)).mp
    (convexSubdiff_subset_of_le_of_eq (fun z => le_ciSup (Finite.bddAbove_range fun i => f i z) j) hj hu) d

theorem convexSubdiff_finite_iSup (hc : ∀ i, ConvexOn ℝ univ (f i)) (x : H) :
    convexSubdiff (fun y => ((⨆ i, f i y : ℝ) : EReal)) x =
      convexHull ℝ (⋃ i, ⋃ (_ : f i x = ⨆ j, f j x),
        convexSubdiff (fun y => (f i y : EReal)) x) := by
  let S := ⋃ i, ⋃ (_ : f i x = ⨆ j, f j x), convexSubdiff (fun y => (f i y : EReal)) x
  have hS : IsCompact S := isCompact_iUnion fun i => isCompact_iUnion fun _ =>
    isCompact_convexSubdiff (isProperFunction_coe (f i)) (convex_realEpigraph_coe_iff.mpr (hc i))
      (by simp)
  have hne : S.Nonempty := by
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => f i x)
    obtain ⟨u, hu⟩ := convexSubdiff_coe_nonempty (hc i) x
    exact ⟨u, mem_iUnion₂.mpr ⟨i, hi, hu⟩⟩
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_convexSubdiff _ _))
  · intro u hu
    apply (mem_iff_forall_inner_le_supportFunction (convexHull_nonempty_iff.mpr hne)
      (convex_convexHull ℝ S) (isCompact_convexHull hS).isClosed).mpr
    intro d
    rw [real_inner_comm]
    refine ((mem_convexSubdiff_iff_le_convexDirectionalDeriv
      (isProperFunction_coe (fun y => ⨆ i, f i y)) (EReal.coe_ne_top _)).mp hu d).trans ?_
    rw [convexDirectionalDeriv_finite_iSup hc]
    refine iSup₂_le fun i hi => ?_
    rw [convexDirectionalDeriv_eq_supportFunction (isProperFunction_coe (f i))
      (convex_realEpigraph_coe_iff.mpr (hc i)) (by simp)]
    exact iSup₂_le fun v hv => inner_le_supportFunction
      (subset_convexHull ℝ S (mem_iUnion₂.mpr ⟨i, hi, hv⟩)) d
  · exact iUnion₂_subset fun i hi => convexSubdiff_subset_of_le_of_eq
      (fun z => le_ciSup (Finite.bddAbove_range fun j => f j z) i) hi

theorem convexSubdiff_max {g h : H → ℝ} (hg : ConvexOn ℝ univ g) (hh : ConvexOn ℝ univ h)
    (x : H) :
    convexSubdiff (fun y => ↑(max (g y) (h y))) x =
      if g x < h x then convexSubdiff (fun y => (h y : EReal)) x
      else if h x < g x then convexSubdiff (fun y => (g y : EReal)) x
      else convexHull ℝ (convexSubdiff (fun y => (g y : EReal)) x ∪
        convexSubdiff (fun y => (h y : EReal)) x) := by
  let F (b : Bool) := if b then g else h
  have hc : ∀ b, ConvexOn ℝ univ (F b) := by rintro (_ | _) <;> simp [F, hg, hh]
  have hF (y : H) : (⨆ b, F b y) = max (g y) (h y) := by
    refine le_antisymm (ciSup_le ?_) (max_le
      (le_ciSup (Finite.bddAbove_range fun b => F b y) true)
      (le_ciSup (Finite.bddAbove_range fun b => F b y) false))
    rintro (_ | _) <;> simp [F]
  simp_rw [← hF]
  rw [convexSubdiff_finite_iSup hc]
  have hsplit : (⋃ i, ⋃ (_ : F i x = ⨆ j, F j x), convexSubdiff (fun y => (F i y : EReal)) x) =
      (if h x ≤ g x then convexSubdiff (fun y => (g y : EReal)) x else ∅) ∪
      (if g x ≤ h x then convexSubdiff (fun y => (h y : EReal)) x else ∅) := by
    ext u
    simp only [mem_iUnion₂, Bool.exists_bool, hF, mem_union, mem_ite_empty_right]
    simp [F, eq_comm (a := h x), eq_comm (a := g x), or_comm]
  rw [hsplit]
  rcases lt_trichotomy (g x) (h x) with hlt | he | hgt
  · simp [hlt, hlt.not_ge, hlt.le, (convex_convexSubdiff _ _).convexHull_eq]
  · simp [he]
  · simp [hgt, hgt.not_ge, hgt.le, hgt.not_gt, (convex_convexSubdiff _ _).convexHull_eq]

end Optimlib
