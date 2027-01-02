import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.PairedPivot

open DenseSDP RecordPrecision SymmetricMatrix Optimlib.PairedPivot
open SharedMeasurements Matrix ProfileRecord
open scoped Matrix.Norms.Frobenius

variable {n m ℓ A L b r : ℕ} [NeZero n] [NeZero m] {B C ξ : ℝ} (P : DenseSDP n m)

local notation "a" => bits m (inputBits P GridNoise.full ℓ) C
local notation "R" => ((2 : ℝ) ^ a) ^ r
local notation "T" => horizon m B ξ

theorem all_stages (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2)
    (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ) (hp : Parameters m B C ξ)
    {s g : ℕ → ℝ} (hsch : Schedule L b s g) (hr : 1 ≤ r) (hT : r * b ≤ T)
    {u : Draw .full n m ℓ} {t : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    {Y Y₀ : SymmetricMatrix (Fin n)} (hx : ‖x.ofLp‖ = 1) (hy : Y.toMatrix.PosSemidef)
    (ht : Y.toMatrix.trace = 1) (hs : P.SlackBounds u x Y t a (T))
    (he : ‖Y₀ - Y‖ ≤ ((R) ^ b)⁻¹)
    {G : Matrix (Fin n) (Fin n) ℝ} (hg : ∀ i ∈ Set.Icc 1 L, ∃ h :
      (P.stageMatrix (a * r) (g i) t x).toMatrix.PosDef, IsFactorization h G (R)) :
    let H := (Y₀ + (2 * ((R) ^ b)⁻¹) • (1 : SymmetricMatrix (Fin n))).toMatrix
    ∃ h₀ : (P.stageMatrix (a * r) 0 t x).toMatrix.PosDef,
    ∃ (σ : Equiv.Perm (Fin n)) (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      let spectrum := spectrumDesc h₀.posSemidef
      Factors H U σ d (R) ∧ 1 / (n : ℝ) ≤ d 0 ∧
      let D := fun i => positions spectrum d (R) ((R) ^ g i) ((R) ^ s i)⁻¹
      MonotoneOn D (Set.Icc 1 L) ∧ ∀ i ∈ Set.Icc 1 L,
        let I := kept d ((R) ^ s i)⁻¹
        I.Nonempty ∧ I.card * (I.card + 1) / 2 ≤ D i ∧ D i ≤ n ^ 2 ∧
        ∃ V : Matrix (Fin n) (Fin n) ℝ,
          (∀ j ∈ I, ∀ k ∈ large spectrum (R) ((R) ^ g i) ((R) ^ s i)⁻¹ (d j),
            ((LeadingFactor.factor G (P.stageMatrix (a * r) (g i) t x).toMatrix)ᵀ * V) k j = 0) ∧
          ‖(∑ j ∈ I, d j • vecMulVec (V.col j) (V.col j)) - H‖ ≤ ((R) ^ s i)⁻¹ * (R) ^ 4 := by
  obtain ⟨_, htr, h₀, σ, U, d, hf, hh⟩ := P.exists_record_pivots hn hd hw hp hsch hr hT hx hy ht hs he
  have h₁ : 1 ≤ (R) := one_le_pow₀ (one_le_pow₀ one_le_two)
  refine ⟨h₀, σ, U, d, hf, hf.first htr,
    hsch.positions_monoOn _ hf.pos h₁, fun i hi => ?_⟩
  obtain ⟨hi', _, hst⟩ := hh i hi
  obtain ⟨h, hg'⟩ := hg i hi
  obtain ⟨hl, hu, _⟩ := hst.position_bounds h₀.posSemidef hg' hf
  obtain ⟨V, hV, hfit⟩ := hst.fitted h₀.posSemidef hg' hf
  exact ⟨hi', hl, hu, V, fun j hj => (hV j hj).2.1, hfit⟩

variable {Y : SymmetricMatrix (Fin n)} {F G : ℕ → ℝ}
  {E : Submodule ℝ (Sym2 (Fin n) → ℝ)}

local notation "R₀" => (2 : ℝ) ^ a
local notation "W" => (2 : ℝ) ^ ℓ

omit [NeZero n] in
theorem schedule_for_record
    (hp : Parameters m B C ξ)
    (h : Scheduled (W) (R₀) B (Real.log (Real.log m)) (Real.log m) (exponent m) (ξ * m)
      (T) A F G (coef Y) E) :
    ∃ Y₀ : SymmetricMatrix (Fin n), (coef Y₀).ofLp ∈ E ∧
      ∃ (l r b : ℕ) (s g : ℕ → ℝ), 1 ≤ l ∧ 1 ≤ r ∧ r * b ≤ (T) ∧ Schedule l b s g ∧
        ‖Y₀ - Y‖ ≤ (((R₀) ^ r) ^ b)⁻¹ := by
  obtain ⟨y, hy, he⟩ := HeightRange.approximates_iff_distance_le.mpr h.approx
  let Y₀ := coef.symm (WithLp.toLp 2 y)
  have hY₀ : coef Y₀ = WithLp.toLp 2 y := coef.apply_symm_apply _
  have hclose : ‖Y₀ - Y‖ ≤ ((R₀) ^ (A - 1))⁻¹ := by
    rw [norm_sub_rev]
    refine (norm_le_norm_coef _).trans ?_
    rwa [map_sub, hY₀]
  refine ⟨Y₀, by rw [hY₀]; exact hy, ?_⟩
  have hT := (Nat.sub_le A 1).trans (Finset.mem_Ioc.mp h.mem).2
  rcases lt_or_ge (Module.finrank ℝ E : ℝ) (Real.log m / Real.log (Real.log m)) with he | he
  · have grid := h.small he
    exact ⟨_, _, _, _, _, grid.stages_pos, grid.step_pos, grid.precision_le.trans hT,
      small_schedule grid, hclose.trans (grid.error_le (one_le_pow₀ one_le_two))⟩
  obtain ⟨l, u, grid⟩ := h.large he
  exact ⟨l, 1, A - 1, _, _, le_trans (by decide) grid.grid.length, le_rfl, by simpa only [one_mul] using hT,
    power_schedule grid (P.record_bounds ℓ hp).exponent_gt_one, by simpa using hclose⟩

theorem cutoff_equal {n : ℕ} (d : Fin n → ℝ) (k : Fin n) :
    k ∈ kept d (d k) ∧ k ∉ large d 1 1 1 (d k) := by
  simp [kept, large]

end Optimlib.Examples.PairedPivot


#print axioms Optimlib.PairedPivot.correct_column
#print axioms Optimlib.PairedPivot.corrected_sum
#print axioms Optimlib.SchurPivot.exists_ordered
#print axioms Optimlib.PairedPivot.large
#print axioms Optimlib.PairedPivot.Stage
#print axioms Optimlib.PairedPivot.Stage.pivot
#print axioms Optimlib.PairedPivot.Stage.overlap
#print axioms Optimlib.PairedPivot.Stage.right_inverse
#print axioms Optimlib.PairedPivot.Stage.column
#print axioms Optimlib.PairedPivot.Stage.fitted
#print axioms Optimlib.PairedPivot.kept
#print axioms Optimlib.PairedPivot.Factors
#print axioms Optimlib.PairedPivot.exists_factors
#print axioms Optimlib.PairedPivot.cutoff_nonempty
#print axioms Optimlib.PairedPivot.Factors.first
#print axioms Optimlib.PairedPivot.overlap_bound
#print axioms Optimlib.PairedPivot.positions
#print axioms Optimlib.PairedPivot.kept_subset
#print axioms Optimlib.PairedPivot.large_subset
#print axioms Optimlib.PairedPivot.large_initial
#print axioms Optimlib.PairedPivot.positions_mono
#print axioms Optimlib.PairedPivot.positions_le
#print axioms Optimlib.PairedPivot.positions_lower
#print axioms Optimlib.PairedPivot.Stage.position_bounds
#print axioms Optimlib.PairedPivot.Schedule
#print axioms Optimlib.PairedPivot.power_schedule
#print axioms Optimlib.PairedPivot.small_schedule
#print axioms Optimlib.PairedPivot.Schedule.positions_monoOn
#print axioms Optimlib.PairedPivot.pivot_lower
#print axioms Optimlib.PairedPivot.tolerance
#print axioms Optimlib.SharedMeasurements.spectrumDesc_le
#print axioms Optimlib.PairedPivot.exists_correction
#print axioms Optimlib.PairedPivot.regularization
#print axioms Optimlib.DenseSDP.exists_record_pivots
#print axioms Optimlib.Examples.PairedPivot.all_stages
#print axioms Optimlib.Examples.PairedPivot.schedule_for_record
#print axioms Optimlib.Examples.PairedPivot.cutoff_equal
