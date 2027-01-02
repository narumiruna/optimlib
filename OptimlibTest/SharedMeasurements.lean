import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.SharedMeasurements

open Optimlib.SharedMeasurements LeadingFactor RecordPrecision Matrix MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {n H : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

theorem affine_coordinates {U : Submodule ℝ V} {r : ℕ}
    (C : (Fin r → ℝ) ≃L[ℝ] U) (G : V →L[ℝ] (Fin r → ℝ))
    (A : U ≃L[ℝ] (Fin r → ℝ)) (ha : ∀ x : U, A x = G x) (z₀ z : V) :
    let z' := z₀ + (C ((C.trans A).symm (G z - G z₀)) : V)
    z' - z₀ ∈ U ∧ G z' = G z ∧ (∀ x, x - z₀ ∈ U → G x = G z → x = z') ∧
      ‖z' - z‖ ≤ (1 + ‖(A.symm : (Fin r → ℝ) →L[ℝ] U)‖ * ‖G‖) *
        Metric.infDist z {x | x - z₀ ∈ U} := by
  simpa only [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.apply_symm_apply]
    using affine_error G A ha z₀ z

theorem no_rows (G : Grid n H) (z₀ z : V) :
    Valid G ⊥ ∧ observe G ⊥ z₀ = observe G ⊥ z := by
  have : IsEmpty (Fin (Module.finrank ℝ (⊥ : Submodule ℝ V))) := by simp
  exact ⟨valid_of_columns (fun i => isEmptyElim i), Subsingleton.elim _ _⟩

theorem exact_recovery {G : Grid n H} (h : Valid G ⊤) {x z : V}
    (he : observe G ⊤ x = observe G ⊤ z) : x = z := by
  obtain ⟨y, _, _, hu, _⟩ := h.reconstruct 0 z
  exact (hu x (by simp) he).trans (hu z (by simp) rfl).symm

theorem simultaneous {Ω : Type*} (hn : 2 ≤ n) (S : Finset Ω)
    (U : Ω → Fin n → Fin n → Submodule ℝ V) :
    ∃ (G : Grid n (n ^ 5)) (T : Finset Ω), T ⊆ S ∧ S.card ≤ 2 * T.card ∧
      ∀ w ∈ T, ∀ i k (z₀ z : V), ∃ y, y - z₀ ∈ U w i k ∧
        observe G (U w i k) y = observe G (U w i k) z ∧
        ‖y - z‖ ≤ (n : ℝ) ^ 10 * Metric.infDist z {x | x - z₀ ∈ U w i k} := by
  obtain ⟨G, T, hs, ht, h⟩ := exists_recovery (J := fun _ => Fin n × Fin n) hn S
    (fun w p => U w p.1 p.2) (by
      intro w _
      rw [Fintype.card_prod, Fintype.card_fin, ← sq]
      exact Nat.pow_le_pow_right (by omega) (by decide))
  refine ⟨G, T, hs, ht, fun w hw i k z₀ z => ?_⟩
  obtain ⟨y, hm, he, _, hl⟩ := (h w hw (i, k)).2 z₀ z
  exact ⟨y, hm, he, hl⟩

theorem two_pivots (a b c : ℝ) :
    let A := !![a, b; b, c]
    pivot A 0 = a ∧ pivot A 1 = (a * c - b * b) / a ∧ lower A 1 0 = b / a := by
  simp [pivot, leading, lower, columnMinor, insertLast, Matrix.det_fin_two, Fin.castLE]
  rfl

theorem shared_record {m ℓ L : ℕ} [NeZero m] {B C ξ : ℝ} (P : DenseSDP n m)
    {Ω : Type*} (hn : 400 ≤ n) (hd : m < n * (n + 1) / 2)
    (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ) (hp : Parameters m B C ξ)
    (hL : (L : ℝ) ≤ 150 * Real.log m) {r : ℕ} (hr : 1 ≤ r)
    (S : Finset Ω) {A : Ω → Fin L → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ w ∈ S, ∀ i, (A w i).PosDef) :
    let R := ((2 : ℝ) ^ bits m (P.inputBits .full ℓ) C) ^ r
    ∃ (G : Matrix (Fin n) (Fin n) ℝ) (T : Finset Ω), IsUnit G ∧ ∃ hT : T ⊆ S,
      S.card ≤ 2 * T.card ∧ ∀ w, ∀ h : w ∈ T, ∀ i,
        let M := factor G (A w i)
        let t := pivot (Gᵀ * A w i * G)
        let s := spectrumDesc (hA w (hT h) i).posSemidef
        M * diagonal t * Mᵀ = A w i ∧ ‖M‖ ≤ R ∧ ‖M⁻¹‖ ≤ R ∧
        ∀ k, R⁻¹ * s k ≤ t k ∧ t k ≤ R * s k := by
  obtain ⟨G, T, hu, hT, ht, hf⟩ := P.exists_record_factorization hn hd hw hp hL hr S hA
  exact ⟨G, T, hu, hT, ht, fun w h i => by
    have he := hf w h i
    exact ⟨he.eq, he.norm, he.inv, he.bounds⟩⟩

theorem rational_column {σ : Type} (G : Matrix (Fin n) (Fin n) ℝ) (hg : IsUnit G)
    (U : Finset σ) (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℝ))
    (hA : ∀ i k, (A i k).totalDegree ≤ 1) (hu : ∀ i k, (A i k).vars ⊆ U) (k : Fin n) :
    ∃ (q : MvPolynomial σ ℝ) (p : Fin n → MvPolynomial σ ℝ),
      q.totalDegree ≤ n ∧ q.vars ⊆ U ∧ (∀ i, (p i).totalDegree ≤ n ∧ (p i).vars ⊆ U) ∧
      ∀ x : σ → ℝ, (A.map (eval x)).PosDef →
        0 < eval x q ∧ ∀ i, factor G (A.map (eval x)) i k = eval x (p i) / eval x q := by
  obtain ⟨q, p, hd, hv, hdeg, he⟩ := column_polynomials G U A hA hu k
  exact ⟨q, p, hd.trans k.isLt, hv, fun i => ⟨(hdeg i).1.trans k.isLt, (hdeg i).2⟩,
    fun x hx => ⟨(he x).2.1 hg hx, (he x).2.2⟩⟩

end Optimlib.Examples.SharedMeasurements

#print axioms Optimlib.SharedMeasurements.affine_error
#print axioms Optimlib.LeadingFactor.column_polynomials
#print axioms Optimlib.norm_matrix_le_of_entries
#print axioms Optimlib.norm_inverse_le_of_det
#print axioms Optimlib.LeadingFactor.leading
#print axioms Optimlib.LeadingFactor.insertLast
#print axioms Optimlib.LeadingFactor.columnMinor
#print axioms Optimlib.LeadingFactor.leading_eq
#print axioms Optimlib.LeadingFactor.leading_succ
#print axioms Optimlib.LeadingFactor.columnMinor_eq
#print axioms Optimlib.SharedMeasurements.exists_recovery
#print axioms Optimlib.SharedMeasurements.flag_budget
#print axioms Optimlib.SharedMeasurements.exists_flags
#print axioms Optimlib.det_mul_sum_minors
#print axioms Optimlib.SharedMeasurements.pivot_ratio
#print axioms Optimlib.SharedMeasurements.column_ratio
#print axioms Optimlib.SharedMeasurements.Grid
#print axioms Optimlib.SharedMeasurements.pick
#print axioms Optimlib.SharedMeasurements.row
#print axioms Optimlib.SharedMeasurements.row_apply
#print axioms Optimlib.SharedMeasurements.observe
#print axioms Optimlib.SharedMeasurements.norm_observe_le
#print axioms Optimlib.SharedMeasurements.Valid
#print axioms Optimlib.SharedMeasurements.HasColumn
#print axioms Optimlib.SharedMeasurements.valid_of_columns
#print axioms Optimlib.SharedMeasurements.Valid.reconstruct
#print axioms Optimlib.SharedMeasurements.normalized
#print axioms Optimlib.SharedMeasurements.projected
#print axioms Optimlib.SharedMeasurements.norm_normalized
#print axioms Optimlib.SharedMeasurements.Valid.projected_det
#print axioms Optimlib.LeadingFactor.lower
#print axioms Optimlib.LeadingFactor.pivot
#print axioms Optimlib.LeadingFactor.factor
#print axioms Optimlib.LeadingFactor.leading_pos
#print axioms Optimlib.LeadingFactor.pivot_pos
#print axioms Optimlib.LeadingFactor.det_lower
#print axioms Optimlib.LeadingFactor.lower_eq
#print axioms Optimlib.LeadingFactor.posDef_change
#print axioms Optimlib.LeadingFactor.factor_eq
#print axioms Optimlib.SharedMeasurements.MinorBounds.pivot_le
#print axioms Optimlib.SharedMeasurements.MinorBounds.lower_le
#print axioms Optimlib.SharedMeasurements.MinorBounds.factor_le
#print axioms Optimlib.SharedMeasurements.IsFactorization
#print axioms Optimlib.SharedMeasurements.exists_factorization
#print axioms Optimlib.SharedMeasurements.column_failure
#print axioms Optimlib.SharedMeasurements.failure_le
#print axioms Optimlib.SharedMeasurements.exists_shared
#print axioms Optimlib.SharedMeasurements.spectrumDesc
#print axioms Optimlib.SharedMeasurements.frame
#print axioms Optimlib.SharedMeasurements.spectrumDesc_antitone
#print axioms Optimlib.SharedMeasurements.spectrumDesc_nonneg
#print axioms Optimlib.SharedMeasurements.MinorBounds
#print axioms Optimlib.SharedMeasurements.minorBounds_of_projected
#print axioms Optimlib.SharedMeasurements.exists_minor_bounds
#print axioms Optimlib.ldl_lower_one
#print axioms Optimlib.det_weighted_minors
#print axioms Optimlib.leading_minor_le
#print axioms Optimlib.abs_det_weighted_le
#print axioms Optimlib.DenseSDP.factor_scale
#print axioms Optimlib.DenseSDP.exists_record_factorization
#print axioms Optimlib.Examples.SharedMeasurements.affine_coordinates
#print axioms Optimlib.Examples.SharedMeasurements.no_rows
#print axioms Optimlib.Examples.SharedMeasurements.exact_recovery
#print axioms Optimlib.Examples.SharedMeasurements.simultaneous
#print axioms Optimlib.Examples.SharedMeasurements.two_pivots
#print axioms Optimlib.Examples.SharedMeasurements.shared_record
#print axioms Optimlib.Examples.SharedMeasurements.rational_column
