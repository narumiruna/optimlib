module

public import Optimlib.Cone.PositiveSemidefinite.TranslationFrame

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open InnerProductSpace
open scoped RealInnerProductSpace

variable {n m : ℕ} {E : Submodule ℝ (Fin m → ℝ)}
  {F : Submodule ℝ (Sym2 (Fin n) → ℝ)}

local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "Y" => EuclideanSpace ℝ (Sym2 (Fin n))

private theorem rankOne_shift {e : X} {f : Y} {R : ℝ}
    (he : Direction E R e) (hf : Direction F R f) :
    ∃ z : Shift n m, shiftMap z = rankOne ℝ e f := by
  choose a ha using he.1
  choose b hb using hf.1
  refine ⟨fun k => a k.1 * b k.2, ?_⟩
  ext y i
  simp [shiftMap_apply, PiLp.inner_apply, ha, hb, Finset.mul_sum, mul_comm, mul_assoc]

/-- Tang and Lim, arXiv:2612.27844, Appendix C.2, (33). -/
theorem tensor_shift {S : Set X} {T : Set Y} {N H q : ℝ}
    (u : Frame E S N H q) (v : Frame F T N H q)
    (b : Fin m → Sym2 (Fin n) → ℤ) :
    ∃ z : Shift n m, shiftMap z ∈ annihilator E F ∧
      shiftMap z = ∑ i, ∑ j, (b i j : ℝ) • rankOne ℝ (u.vec i) (v.vec j) := by
  choose z hz using fun i j => rankOne_shift (u.bound i) (v.bound j)
  refine ⟨∑ i, ∑ j, b i j • z i j, ?_⟩
  simp only [map_sum, map_zsmul, hz, Int.cast_smul_eq_zsmul, and_true]
  refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.sum_mem _ fun j _ =>
    AddSubgroup.zsmul_mem _ ?_ _
  exact ⟨fun x hx => by simp [(u.bound i).2.2 x hx], fun y hy => by simp [(v.bound j).2.2 y hy]⟩

end Optimlib.TranslationCount
