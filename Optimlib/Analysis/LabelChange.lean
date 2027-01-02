module

public import Optimlib.Analysis.LabelForm

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Module

theorem labels_of_basis_change {ι : Type*} [Fintype ι] {e : ℕ} {E : Submodule ℝ (ι → ℝ)}
    (b c : Basis (Fin e) ℤ (integerLattice E)) (p : Fin e → ι)
    (hb : ∀ k : ι, IsLabel b p (fun i => (b i).val k)) :
    ∀ k : ι, IsLabel c p (fun i => (c i).val k) := by
  intro k
  obtain ⟨t, ht, h⟩ := hb k
  let f := ((Int.castAddHom ℝ).toIntLinearMap.compLeft ι).comp (integerLattice E).subtype
  let coord (j : ι) := (LinearMap.proj j).comp f
  have he : coord k = ∑ j, t j • coord (p j) := by
    apply b.ext
    intro i
    simpa only [LinearMap.sum_apply] using! h i
  refine ⟨t, ht, fun i => ?_⟩
  simpa only [LinearMap.sum_apply] using! LinearMap.congr_fun he (c i)

/-- Tang and Lim, arXiv:2612.27844, proof of Lemma 9, after (123). -/
theorem eq_of_label_table {ι : Type*} [Fintype ι] {e : ℕ}
    {E F : Submodule ℝ (ι → ℝ)} (hE : IsRational E) (hF : IsRational F)
    (b : Basis (Fin e) ℤ (integerLattice E)) (c : Basis (Fin e) ℤ (integerLattice F))
    (h : ∀ k i, (b i).val k = (c i).val k) : E = F := by
  have he (i) : (b i).val = (c i).val := funext fun k => h k i
  simpa only [he, hF.span_basis c] using (hE.span_basis b).symm

end Optimlib.RationalSubspace
