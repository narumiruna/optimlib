import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.StageMatrix

open Optimlib.DenseSDP RecordPrecision SymmetricMatrix SharedMeasurements
open scoped Matrix.Norms.Frobenius

variable {n m ℓ L r : ℕ} [NeZero n] [NeZero m] {B C ξ : ℝ} (P : DenseSDP n m)

local notation "Ω" => Draw GridNoise.full n m ℓ
local notation "N" => inputBits P GridNoise.full ℓ
local notation "ε" => ((2 : ℝ) ^ precision m N B C ξ)⁻¹
local notation "a" => bits m N C
local notation "R" => (2 : ℝ) ^ (a * r)
local notation "τ" => (((2 : ℝ) ^ a) ^ horizon m B ξ)⁻¹
local notation "A[" u "]" => rowMap (sample P GridNoise.full u)

theorem primal_family (hn : 400 ≤ n) (hd : m < n * (n + 1) / 2)
    (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ) (hp : Parameters m B C ξ) (hb : P.b ≠ 0)
    (hL : (L : ℝ) ≤ 150 * Real.log m) (hr : 1 ≤ r)
    (s : Finset Ω) (hf : ∀ u ∈ s, |sdpPrimalMargin A[u] P.rhs| ≤ ε)
    (g : Ω → Fin L → ℝ) (hg : ∀ u ∈ s, ∀ i, 0 ≤ g u i) :
    ∃ (G : Matrix (Fin n) (Fin n) ℝ) (T : Finset Ω), IsUnit G ∧ T ⊆ s ∧
      s.card ≤ 2 * T.card ∧ ∀ u ∈ T, ∃ x Y, PrimalMarginPair A[u] P.rhs x Y ∧
        ‖(A[u].adjoint x).toMatrix * Y.toMatrix‖ ≤ 2 * τ ∧
        ∀ i, ∃ h : (P.stageMatrix (a * r) (g u i) 0 x).toMatrix.PosDef,
          IsFactorization h G (R) := by
  choose! x Y hxy _ _ using
    fun u hu => P.primal_record (by omega) hd hw hp hb u (hf u hu)
  have hq := (P.record_bounds ℓ hp).budget hp
  have hs := fun u hu => P.primal_slack hq hb (hf u hu) (hxy u hu)
  obtain ⟨G, T, hu, ht, hc, H⟩ := P.exists_stage_factorization hn hd hw hp hL hr s hg
    (fun u h => (hxy u h).norm_eq_one) hs
  refine ⟨G, T, hu, ht, hc, fun u h => ⟨x u, Y u, hxy u (ht h), ?_, ?_⟩⟩
  · simpa only [slack, zero_smul, zero_add] using (hs u (ht h)).product
  simpa only [pow_mul (2 : ℝ) a r] using H u h

theorem dual_stage (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2)
    (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ) (hp : Parameters m B C ξ)
    (hc : ¬ P.cost.toMatrix.PosSemidef) (hr : 1 ≤ r)
    {u : Ω} (hf : |sdpDualMargin A[u] P.cost| ≤ ε) :
    ∃ x Y t, DualMarginPair A[u] P.cost x Y ∧ 0 ≤ t ∧
      let Z := P.slack u t x;
      -τ ≤ Z.minEigenvalue ∧ ‖Z.toMatrix * Y.toMatrix‖ ≤ 2 * τ ∧
      ∀ g : ℝ, 0 ≤ g →
        let M := P.stageMatrix (a * r) g t x
        M.toMatrix.PosDef ∧ ‖M - Z‖ ≤ (R) ^ (g + 6) ∧
        ‖M - P.stageMatrix (a * r) 0 t x‖ ≤ (R) ^ (g + 7) := by
  obtain ⟨x, Y, h, _, _⟩ := P.dual_record hn hd hw hp hc u hf
  obtain ⟨t, hs⟩ := P.dual_slack ((P.record_bounds ℓ hp).budget hp) hc hf h
  refine ⟨x, Y, t, h, hs.nonneg, hs.lower, hs.product, fun g hg => ?_⟩
  simpa only [pow_mul (2 : ℝ) a r] using P.record_stage_bounds hn hd hw hp hr hg h.norm_eq_one hs

omit [NeZero m] in
theorem zero_cutoff (i : Fin m) (hr : 0 < r) :
    some i ∈ P.stageVars r 0 ↔ ∃ j k, (2 : ℝ) ^ r < |(P.A i j k : ℝ)| := by
  simp only [stageVars, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image, Option.some.injEq,
    exists_eq_right, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi
    obtain ⟨j, k, _, he⟩ := P.exists_upper_matrixWeight r i
    rw [he, entryWeight] at hi
    exact ⟨j, k, by split at hi <;> simp_all⟩
  rintro ⟨j, k, hj⟩
  refine lt_of_lt_of_le ?_ (P.entryWeight_le_matrixWeight r i j k)
  rw [entryWeight, ite_eq_left hj]
  have hR := one_lt_pow₀ (one_lt_two : (1 : ℝ) < 2) hr.ne'
  exact Real.logb_pos hR (hR.trans hj)

omit [NeZero m] in
theorem column_support (r : ℕ) (g : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    ∃ (q : MvPolynomial (Option (Fin m)) ℝ)
      (p : Fin n → MvPolynomial (Option (Fin m)) ℝ),
        (q.vars ∪ Finset.univ.biUnion fun i => (p i).vars).card ≤ P.largeMatrixCount r g + 1 ∧
        ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin m)), let M := (P.stageMatrix r g t x).toMatrix
          IsUnit G → M.PosDef → 0 < MvPolynomial.eval (stagePoint t x) q ∧
          ∀ i, LeadingFactor.factor G M i k =
            MvPolynomial.eval (stagePoint t x) (p i) / MvPolynomial.eval (stagePoint t x) q := by
  obtain ⟨q, p, _, hq, hp, H⟩ := P.stage_column r g G k
  refine ⟨q, p, ?_, fun t x hG hM => ⟨(H t x).1 hG hM, (H t x).2⟩⟩
  rw [← card_stageVars]
  exact Finset.card_le_card (Finset.union_subset hq (Finset.biUnion_subset.mpr
    fun i _ => (hp i).2))

end Optimlib.Examples.StageMatrix

#print axioms Optimlib.frobenius_sq_le_opNorm_mul_trace
#print axioms Optimlib.SymmetricMatrix.norm_product_le_of_shift
#print axioms Optimlib.PrimalMarginPair.slack_le
#print axioms Optimlib.DualMarginPair.exists_slack
#print axioms Optimlib.DenseSDP.retained
#print axioms Optimlib.DenseSDP.stageMatrix
#print axioms Optimlib.DenseSDP.slack
#print axioms Optimlib.DenseSDP.retained_error
#print axioms Optimlib.DenseSDP.stage_bounds
#print axioms Optimlib.RecordPrecision.Budget.product
#print axioms Optimlib.DenseSDP.SlackBounds
#print axioms Optimlib.DenseSDP.primal_slack
#print axioms Optimlib.DenseSDP.dual_slack
#print axioms Optimlib.DenseSDP.record_stage_bounds
#print axioms Optimlib.DenseSDP.exists_stage_factorization
#print axioms Optimlib.DenseSDP.stageVars
#print axioms Optimlib.DenseSDP.stagePoint
#print axioms Optimlib.DenseSDP.card_stageVars
#print axioms Optimlib.DenseSDP.stageVars_antitone
#print axioms Optimlib.DenseSDP.stage_polynomials
#print axioms Optimlib.DenseSDP.stage_column
#print axioms Optimlib.DenseSDP.cost_opNorm_le
#print axioms Optimlib.Examples.StageMatrix.primal_family
#print axioms Optimlib.Examples.StageMatrix.dual_stage
#print axioms Optimlib.Examples.StageMatrix.zero_cutoff
#print axioms Optimlib.Examples.StageMatrix.column_support
