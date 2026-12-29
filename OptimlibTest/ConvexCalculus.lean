/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples

noncomputable def oppositeLines (b : Bool) : ℝ →ₗ[ℝ] ℝ :=
  if b then LinearMap.id else -LinearMap.id

theorem oppositeLines_iSup (x : ℝ) :
    (⨆ b, (oppositeLines b x : EReal)) = (↑|x| : EReal) := by
  rw [iSup_bool_eq, abs_eq_max_neg, EReal.coe_strictMono.monotone.map_max]
  simp [oppositeLines]

theorem convexOn_abs_of_oppositeLines : ConvexOn ℝ univ (fun x : ℝ => |x|) :=
  convexOn_of_iSup_eq_coe (f := fun b => oppositeLines b) convex_univ
    (fun b => (oppositeLines b).convexOn convex_univ) (fun x _ => oppositeLines_iSup x)

theorem oppositeLines_convex_realEpigraph (b : Bool) :
    Convex ℝ (realEpigraph (fun x => (oppositeLines b x : EReal))) := by
  simpa [realEpigraph] using ((oppositeLines b).convexOn convex_univ).convex_epigraph

theorem oppositeLines_iSup_convex :
    Convex ℝ (realEpigraph (fun x => ⨆ b, (oppositeLines b x : EReal))) :=
  convex_realEpigraph_iSup oppositeLines_convex_realEpigraph

theorem emptyFamily_iSup (f : Empty → ℝ → EReal) (x : ℝ) : (⨆ i, f i x) = ⊥ := by
  simp

/-- These constant functions have no real upper bound at any point. -/
theorem unboundedConstants_iSup (x : ℝ) :
    (⨆ r : ℝ, ((fun _ : ℝ => r) x : EReal)) = ⊤ := by
  apply iSup_eq_top.mpr
  intro b hb
  obtain ⟨r, hr, _⟩ := EReal.lt_iff_exists_real_btwn.mp hb
  exact ⟨r, hr⟩

theorem oppositeLines_iInf (x : ℝ) :
    (⨅ b, (oppositeLines b x : EReal)) = (↑(-|x|) : EReal) := by
  have h : min x (-x) = -|x| := by
    rw [abs_eq_max_neg]
    rcases le_total x (-x) with hx | hx
    · rw [min_eq_left hx, max_eq_right hx, neg_neg]
    · rw [min_eq_right hx, max_eq_left hx]
  rw [iInf_bool_eq, ← h, EReal.coe_strictMono.monotone.map_min]
  simp [oppositeLines]

/-- Both lines are convex, but their minimum violates the midpoint inequality. -/
theorem oppositeLines_iInf_not_convex :
    ¬ Convex ℝ (realEpigraph (fun x => ⨅ b, (oppositeLines b x : EReal))) := by
  intro h
  have hmin : ConvexOn ℝ univ (fun x : ℝ => -|x|) := by
    apply convexOn_of_convex_epigraph
    simpa only [realEpigraph, oppositeLines_iInf, EReal.coe_le_coe_iff, mem_univ, true_and] using h
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have := hmin.2 (mem_univ (-1)) (mem_univ 1) hhalf hhalf (by norm_num)
  norm_num at this

end Optimlib.Examples

#print axioms Optimlib.realEpigraph_iSup
#print axioms Optimlib.convex_realEpigraph_iSup
#print axioms Optimlib.convexOn_of_iSup_eq_coe
#print axioms Optimlib.Examples.oppositeLines
#print axioms Optimlib.Examples.oppositeLines_iSup
#print axioms Optimlib.Examples.convexOn_abs_of_oppositeLines
#print axioms Optimlib.Examples.oppositeLines_convex_realEpigraph
#print axioms Optimlib.Examples.oppositeLines_iSup_convex
#print axioms Optimlib.Examples.emptyFamily_iSup
#print axioms Optimlib.Examples.unboundedConstants_iSup
#print axioms Optimlib.Examples.oppositeLines_iInf
#print axioms Optimlib.Examples.oppositeLines_iInf_not_convex
