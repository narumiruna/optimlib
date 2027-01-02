module

public import Optimlib.Analysis.PenalizedMinimizer
import Optimlib.Analysis.GramExtension
import Optimlib.Analysis.HeightGram
import Optimlib.Analysis.HeightRange
import Optimlib.Analysis.IntegerBasisExtension
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.PenalizedMinimizer

open Matrix Module RationalSubspace Real

variable {ι α β : Type*} [Fintype ι]

local notation "Space" => Submodule ℝ (ι → ℝ)
local notation "Aug" => WithLp 2 (ℝ × EuclideanSpace ℝ ι)

private def embed : (ι → ℝ) →ₗ[ℝ] Aug :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    ((LinearMap.inr ℝ ℝ _).comp (EuclideanSpace.equiv ι ℝ).symm.toLinearMap)

private theorem dist_embed_sq (v : EuclideanSpace ℝ ι) (y : ι → ℝ) :
    dist (WithLp.toLp 2 (1, v) : Aug) (embed y) ^ 2 = 1 + ‖v - WithLp.toLp 2 y‖ ^ 2 := by
  rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
  change ‖(1 : ℝ) - 0‖ ^ 2 + _ = _
  rw [sub_zero, norm_one, one_pow]
  rfl

private theorem infDist_embed_sq (v : EuclideanSpace ℝ ι) (E : Space) :
    Metric.infDist (WithLp.toLp 2 (1, v) : Aug) (E.map embed : Set Aug) ^ 2 =
      1 + distance v E ^ 2 := by
  have hd : 0 ≤ distance v E := Metric.infDist_nonneg
  apply le_antisymm
  · obtain ⟨y, hy, h⟩ := HeightRange.approximates_iff_distance_le.mpr
      (le_rfl : distance v E ≤ distance v E)
    have hm : embed y ∈ E.map embed := ⟨y, hy, rfl⟩
    refine (pow_le_pow_left₀ Metric.infDist_nonneg
      (Metric.infDist_le_dist_of_mem (SetLike.mem_coe.mpr hm)) 2).trans ?_
    rw [dist_embed_sq]
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) h 2) _
  · obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := (E.map embed).isClosed_of_finiteDimensional.exists_infDist_eq_dist
      ⟨0, (E.map embed).zero_mem⟩ (WithLp.toLp 2 (1, v) : Aug)
    rw [he, dist_embed_sq]
    exact add_le_add_right (pow_le_pow_left₀ hd
      (HeightRange.approximates_iff_distance_le.mp ⟨y, hy, le_rfl⟩) 2) _

private theorem distance_smul_sq (r : ℝ) (v : EuclideanSpace ℝ ι) (E : Space) :
    distance (r • v) E ^ 2 = r ^ 2 * distance v E ^ 2 := by
  have le (a : ℝ) (x : EuclideanSpace ℝ ι) : distance (a • x) E ≤ |a| * distance x E := by
    obtain ⟨y, hy, h⟩ := HeightRange.approximates_iff_distance_le.mpr
      (le_rfl : distance x E ≤ distance x E)
    apply HeightRange.approximates_iff_distance_le.mp
    refine ⟨a • y, E.smul_mem a hy, ?_⟩
    rw [WithLp.toLp_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have he : distance (r • v) E = |r| * distance v E := by
    apply le_antisymm (le r v)
    by_cases hr : r = 0
    · rw [hr, abs_zero, zero_mul]
      exact Metric.infDist_nonneg
    have h := le r⁻¹ (r • v)
    rwa [inv_smul_smul₀ hr, abs_inv, le_inv_mul_iff₀ (abs_pos.mpr hr)] at h
  rw [he, mul_pow, sq_abs]

private def augmented (x : EuclideanSpace ℝ ι) (z : α → ι → ℤ) : α ⊕ Unit → Aug :=
  Sum.elim (embed ∘ integerPoint ∘ z) (fun _ => WithLp.toLp 2 (1, x))

private theorem gram_embed (z : α → ι → ℤ) :
    gram ℝ (embed ∘ integerPoint ∘ z) = (columnGram z).map (Int.castRingHom ℝ) := by
  ext i j
  rw [gram_apply]
  change inner ℝ (WithLp.toLp 2 ((0 : ℝ), WithLp.toLp 2 (integerPoint (z i))) : Aug)
    (WithLp.toLp 2 ((0 : ℝ), WithLp.toLp 2 (integerPoint (z j))) : Aug) = _
  simp [WithLp.prod_inner_apply, PiLp.inner_apply, columnGram, Function.swap,
    Matrix.mul_apply, integerPoint, mul_comm]

omit [Fintype ι] in
private theorem span_augmented {E : Space} (x : EuclideanSpace ℝ ι) {z : α → ι → ℤ}
    (hz : Submodule.span ℝ (Set.range (integerPoint ∘ z)) = E) :
    Submodule.span ℝ (Set.range (augmented x z)) =
      E.map embed ⊔ Submodule.span ℝ {(WithLp.toLp 2 (1, x) : Aug)} := by
  rw [augmented, Set.Sum.elim_range, Submodule.span_union, Set.range_comp, ← Submodule.map_span,
    hz, Set.range_const]

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

private theorem det_augmented_append (x : EuclideanSpace ℝ ι) (u : α → ι → ℤ) (w : β → ι → ℤ) :
    (gram ℝ (Sum.elim (augmented x u) (embed ∘ integerPoint ∘ w))).det =
      (gram ℝ (augmented x (Sum.elim u w))).det := by
  let e := (Equiv.sumAssoc α Unit β).trans
    ((Equiv.sumCongr (Equiv.refl α) (Equiv.sumComm Unit β)).trans (Equiv.sumAssoc α β Unit).symm)
  rw [← det_submatrix_equiv_self e (gram ℝ (augmented x (Sum.elim u w))), submatrix_gram]
  congr 2
  funext i
  rcases i with (i | i) | i <;> rfl

private theorem det_augmented {E : Space} (x : EuclideanSpace ℝ ι) {z : α → ι → ℤ}
    (hz : Submodule.span ℝ (Set.range (integerPoint ∘ z)) = E) :
    (gram ℝ (augmented x z)).det = (columnGram z).det * (1 + distance x E ^ 2) := by
  rw [augmented, gram_det_append, gram_embed, Set.range_comp, ← Submodule.map_span, hz,
    infDist_embed_sq, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Int.coe_castRingHom]

private def columns {E : Space} (b : Basis α ℤ (integerLattice E)) (i : α) : ι → ℤ := (b i).val

private def mass (x : EuclideanSpace ℝ ι) (E : Space) : ℝ :=
  height E ^ 2 * (1 + distance x E ^ 2)

private theorem mass_pos (x : EuclideanSpace ℝ ι) (E : Space) : 0 < mass x E := by
  have hh := zero_lt_one.trans_le (one_le_height E)
  unfold mass
  positivity

private theorem det_augmented_basis {E : Space} (x : EuclideanSpace ℝ ι) (hE : IsRational E)
    (b : Basis α ℤ (integerLattice E)) : (gram ℝ (augmented x (columns b))).det = mass x E := by
  rw [det_augmented x (show Submodule.span ℝ (Set.range (integerPoint ∘ columns b)) = E
    from hE.span_basis b), mass, height_sq b]
  rfl

omit [Fintype ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private theorem span_append (u : α → ι → ℤ) (w : β → ι → ℤ) :
    Submodule.span ℝ (Set.range (integerPoint ∘ Sum.elim u w)) =
      Submodule.span ℝ (Set.range (integerPoint ∘ u)) ⊔
        Submodule.span ℝ (Set.range (integerPoint ∘ w)) := by
  rw [Set.range_comp, Set.Sum.elim_range, Set.image_union, Submodule.span_union,
    Set.range_comp, Set.range_comp]

private theorem mass_mul_le (x : EuclideanSpace ℝ ι) {U V : Space}
    (hU : IsRational U) (hV : IsRational V) :
    mass x (U ⊓ V) * mass x (U ⊔ V) ≤ mass x U * mass x V := by
  obtain ⟨hi, -⟩ := rational_inf_sup hU hV
  let b := finBasis ℤ (integerLattice (U ⊓ V))
  let c := finBasis ℤ (integerLattice U)
  obtain ⟨k, d, hd⟩ := exists_basis_extension (U := U ⊓ V) inf_le_right b
  let w := fun j : Fin k => (d (Sum.inr j)).val
  have hd' : Sum.elim (columns b) w = columns d := by
    funext j
    exact Sum.casesOn j (fun i => (hd i).symm) (fun _ => rfl)
  have hb : Submodule.span ℝ (Set.range (integerPoint ∘ columns b)) = U ⊓ V := hi.span_basis b
  have hc : Submodule.span ℝ (Set.range (integerPoint ∘ columns c)) = U := hU.span_basis c
  have hs : Submodule.span ℝ (Set.range (integerPoint ∘ Sum.elim (columns c) w)) = U ⊔ V := by
    have hv : Submodule.span ℝ (Set.range (integerPoint ∘ Sum.elim (columns b) w)) = V := by
      rw [hd']
      exact hV.span_basis d
    rw [span_append, hb] at hv
    rw [span_append, hc, ← hv, ← sup_assoc, sup_inf_self]
  have hn : Fintype.card (Fin (finrank ℤ (integerLattice U)) ⊕ Fin k) = finrank ℝ ↥(U ⊔ V) := by
    have hv := finrank_eq_card_basis d
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hi.finrank_integerLattice,
      hV.finrank_integerLattice] at hv
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hU.finrank_integerLattice]
    have h := Submodule.finrank_sup_add_finrank_inf_eq U V
    omega
  have h := gram_det_extension_le (augmented x (columns b)) (augmented x (columns c))
    (embed ∘ integerPoint ∘ w) (by
      rw [span_augmented x hb, span_augmented x hc]
      exact sup_le_sup_right (Submodule.map_mono inf_le_left) _)
  rw [det_augmented_append, det_augmented_append, hd', det_augmented_basis x hi,
    det_augmented_basis x hU, det_augmented_basis x hV, det_augmented x hs] at h
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (height_sq_le_det_columnGram _ hs hn) (by positivity)) (mass_pos x _).le) h

private theorem log_mass_eq (W R : ℝ) (v : EuclideanSpace ℝ ι) (s : ℕ) (U : Space) :
    logb W (mass (R ^ s • v) U) = 2 * (value W R v s U - 0.03 * finrank ℝ U) := by
  have hh := zero_lt_one.trans_le (one_le_height U)
  rw [mass, logb_mul (by positivity) (by positivity), logb_pow, Nat.cast_ofNat,
    distance_smul_sq, value, objective, cost, pow_mul']
  ring

theorem isSubmodular {W : ℝ} (hW : 1 < W) (R : ℝ) (v : EuclideanSpace ℝ ι) (s : ℕ) :
    IsSubmodular W R v s := by
  intro U V hU hV
  have h := logb_le_logb_of_le hW (mul_pos (mass_pos _ _) (mass_pos _ _))
    (mass_mul_le (R ^ s • v) hU hV)
  rw [logb_mul (mass_pos _ _).ne' (mass_pos _ _).ne',
    logb_mul (mass_pos _ _).ne' (mass_pos _ _).ne'] at h
  simp only [log_mass_eq] at h
  have he : (finrank ℝ ↥(U ⊔ V) : ℝ) + finrank ℝ ↥(U ⊓ V) = finrank ℝ U + finrank ℝ V := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U V
  linarith only [h, he]

end Optimlib.PenalizedMinimizer
