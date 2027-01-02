module

public import Optimlib.Analysis.LabelForm
import Optimlib.Analysis.HeightMinor
import Optimlib.Analysis.TotallyUnimodular

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Matrix Module

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ] {E : Submodule ℝ (ι → ℝ)}
variable (b : Basis κ ℤ (integerLattice E)) (p : κ → ι)

omit [DecidableEq κ] in
private theorem isLabel_iff_mulVec (q : κ → ℤ) :
    IsLabel b p q ↔ ∃ t : κ → ℝ, (∀ j, |t j| ≤ 1) ∧
      integerPoint q = (of fun i j => (b i).val (p j)).map (Int.castRingHom ℝ) *ᵥ t := by
  simp only [IsLabel, funext_iff, mulVec, dotProduct, integerPoint, Matrix.map_apply,
    Int.coe_castRingHom, of_apply, mul_comm]

variable (hp : (of fun i j => (b i).val (p j)).det ≠ 0)

include hp

private theorem eq_of_label_congr {q q' : κ → ℤ} (hq : IsLabel b p q) (hq' : IsLabel b p q')
    (z : κ → ℤ) (hz : ((3 : ℤ) • of fun i j => (b i).val (p j)) *ᵥ z = q - q') :
    q = q' := by
  obtain ⟨t, ht, hq⟩ := (isLabel_iff_mulVec b p q).mp hq
  obtain ⟨t', ht', hq'⟩ := (isLabel_iff_mulVec b p q').mp hq'
  have he : t - t' = integerPoint ((3 : ℤ) • z) := by
    apply mulVec_injective_of_det_ne_zero (det_intCast_ne_zero hp)
    rw [mulVec_sub, ← hq, ← hq', ← integerPoint_mulVec, mulVec_smul, ← smul_mulVec, hz]
    ext i
    simp [integerPoint]
  have hz0 : z = 0 := by
    funext i
    have hi := (abs_sub (t i) (t' i)).trans (add_le_add (ht i) (ht' i))
    rw [← Pi.sub_apply, he] at hi
    change |((3 * z i : ℤ) : ℝ)| ≤ 1 + 1 at hi
    have hi' : |3 * z i| ≤ 1 + 1 := by exact_mod_cast hi
    rw [abs_le] at hi'
    change z i = 0
    omega
  rw [hz0, mulVec_zero] at hz
  exact sub_eq_zero.mp hz.symm

private theorem labels_finite_ncard_le :
    {q : κ → ℤ | IsLabel b p q}.Finite ∧
      {q : κ → ℤ | IsLabel b p q}.ncard ≤
        3 ^ Fintype.card κ * (of fun i j => (b i).val (p j)).det.natAbs := by
  let A := (3 : ℤ) • of fun i j => (b i).val (p j)
  have hA : A.det ≠ 0 := by
    simp only [A, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) hp
  let N := A.mulVecLin.range
  let e := LinearEquiv.ofInjective A.mulVecLin (mulVec_injective_of_det_ne_zero hA)
  have hcard : A.det.natAbs = Nat.card ((κ → ℤ) ⧸ N) := by
    rw [← det_mulVecLin]
    exact Submodule.natAbs_det_equiv N e
  have : Finite ((κ → ℤ) ⧸ N) :=
    Nat.finite_of_card_ne_zero (hcard ▸ Int.natAbs_ne_zero.mpr hA)
  have hinj : Set.InjOn N.mkQ {q : κ → ℤ | IsLabel b p q} := by
    intro q hq q' hq' he
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq N).mp he
    exact eq_of_label_congr b p hp hq hq' z hz
  have hm := Set.mapsTo_univ N.mkQ {q : κ → ℤ | IsLabel b p q}
  refine ⟨Set.Finite.of_injOn hm hinj Set.finite_univ, ?_⟩
  simpa only [Set.ncard_univ, ← hcard, A, det_smul, Int.natAbs_mul, Int.natAbs_pow] using!
    Set.ncard_le_ncard_of_injOn _ hm hinj

theorem finite_labels : {q : κ → ℤ | IsLabel b p q}.Finite :=
  (labels_finite_ncard_le b p hp).1

/-- Tang and Lim, arXiv:2612.27844, Lemma 9, (124). -/
theorem ncard_labels_le [Fintype ι] :
    ({q : κ → ℤ | IsLabel b p q}.ncard : ℝ) ≤ 3 ^ Fintype.card κ * height E := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (abs_minor_le_height b p) (by positivity))
  simpa using (Nat.cast_le (α := ℝ)).mpr (labels_finite_ncard_le b p hp).2

theorem three_le_ncard_labels [Nonempty κ] : 3 ≤ {q : κ → ℤ | IsLabel b p q}.ncard := by
  have hcard : (Set.Icc (-1 : ℤ) 1).ncard = 3 := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    rfl
  rw [← hcard]
  let K := of fun i j => (b i).val (p j)
  refine Set.ncard_le_ncard_of_injOn (fun a => K *ᵥ fun _ => a) ?_ ?_ (finite_labels b p hp)
  · intro a ha
    refine (isLabel_iff_mulVec b p _).mpr ⟨integerPoint (fun _ => a), ?_, integerPoint_mulVec _ _⟩
    intro i
    change |(a : ℝ)| ≤ 1
    exact_mod_cast abs_le.mpr ha
  · intro a _ a' _ ha
    exact congrFun (mulVec_injective_of_det_ne_zero hp ha) (Classical.arbitrary κ)

end Optimlib.RationalSubspace
