import Optimlib

open Finset
open scoped BigOperators RealInnerProductSpace

namespace OptimlibTest.BlockCoordinateModel

open Optimlib

abbrev H := EuclideanSpace ℝ (Fin 2)

theorem mean_distance (x : H) :
    (𝔼 i, ‖blockReplace x i 0‖ ^ 2) = ‖x‖ ^ 2 / 2 := by
  have h := expect_norm_sub_sq_blockReplace x 0 0
  simp only [sub_zero, PiLp.zero_apply, norm_zero, Fintype.card_fin] at h
  rw [h]
  norm_num
  ring

theorem sum_model_changes (x : H) :
    ∑ i, (proximalModel (halfSquaredDist 0) (fun _ => 0) 1 x (blockReplace x i 0) -
        compositeValue (halfSquaredDist 0) (fun _ => 0) x) = -(‖x‖ ^ 2 / 2) := by
  have hg : ∀ _ : Fin 2, IsProperFunction (fun _ : ℝ => (0 : EReal)) :=
    fun _ => isProperFunction_coe (fun _ => 0)
  have he : separableSum (fun _ : Fin 2 => fun _ : ℝ => (0 : EReal)) = fun _ => 0 := by
    funext y
    simp [separableSum]
  have hx (y : H) : y ∈ effectiveDomain (separableSum (fun _ : Fin 2 => fun _ : ℝ => 0)) := by
    simp [he, mem_effectiveDomain]
  have h := sum_proximalModel_blockReplace_sub (f := halfSquaredDist 0) (t := 1) hg (hx x) (hx 0)
  rw [he] at h
  refine h.trans ?_
  rw [proximalModel, compositeValue, (hasGradientAt_halfSquaredDist _ _).gradient]
  simp only [sub_zero, zero_sub, inner_neg_right, norm_neg, real_inner_self_eq_norm_sq]
  ring

#print axioms Optimlib.expect_norm_sub_sq_blockReplace
#print axioms Optimlib.sum_proximalModel_blockReplace_sub
#print axioms Optimlib.expect_compositeValue_blockReplace_le
#print axioms mean_distance
#print axioms sum_model_changes

end OptimlibTest.BlockCoordinateModel
