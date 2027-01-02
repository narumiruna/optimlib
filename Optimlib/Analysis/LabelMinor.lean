module

public import Optimlib.Analysis.LabelForm
import Optimlib.Convex.PolyhedralVertex

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Matrix Module

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {E : Submodule ℝ (ι → ℝ)}

/-- Tang and Lim, arXiv:2612.27844, Lemma 9, (123). -/
theorem exists_label_minor (b : Basis κ ℤ (integerLattice E)) :
    ∃ p : κ → ι, (of fun i j => (b i).val (p j)).det ≠ 0 ∧
      ∀ k : ι, IsLabel b p (fun i => (b i).val k) := by
  let M (p : κ → ι) := of fun i j => integerPoint (b i).val (p j)
  obtain ⟨r, _, hr⟩ := exists_nonsingular_block_of_trivial_ker
    (Basis.span (basis_linearIndependent b))
    (fun k : ι => (LinearMap.proj k).comp (Submodule.subtype _))
    (fun v hv => Subtype.ext (funext hv))
  have hr' : (M r).det ≠ 0 := by
    rw [← det_transpose]
    simpa only [M, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply,
      Basis.coe_span_apply] using! hr
  have : Nonempty (κ → ι) := ⟨r⟩
  obtain ⟨p, hp⟩ := Finite.exists_max fun p => |(M p).det|
  have hd : (M p).det ≠ 0 := abs_pos.mp ((abs_pos.mpr hr').trans_le (hp r))
  refine ⟨p, ?_, ?_⟩
  · intro h
    apply hd
    change ((Int.castRingHom ℝ).mapMatrix (of fun i j => (b i).val (p j))).det = 0
    rw [← RingHom.map_det, h, map_zero]
  intro k
  let q := fun i => integerPoint (b i).val k
  refine ⟨(M p).det⁻¹ • (M p).cramer q, ?_, ?_⟩
  · intro j
    have he : (M p).updateCol j q = M (Function.update p j k) := by
      ext i l
      by_cases h : l = j <;> simp [M, q, h]
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hd),
      mul_one, cramer_apply, he]
    exact hp _
  · intro i
    have hq : M p *ᵥ ((M p).det⁻¹ • (M p).cramer q) = q := by
      rw [mulVec_smul, mulVec_cramer, inv_smul_smul₀ hd]
    exact (congrFun hq i).symm.trans (dotProduct_comm _ _)

end Optimlib.RationalSubspace
