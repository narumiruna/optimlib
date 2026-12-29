/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Entropy Mirror-Prox in a diagonal game

This example uses the two steps from a common center in Nemirovski's 2004
prox-method. The particular game and constants are chosen here. The row player
minimizes, the column player maximizes, and the rate is for the prediction average.
-/

set_option autoImplicit false

open scoped Matrix RealInnerProductSpace

namespace Optimlib.Examples.Nemirovski2004

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "Z" => WithLp 2 (V × V)
local notation "C" => simplexPair (Fin 2) (Fin 2)
local notation "Δ" => mixedStrategies (Fin 2)

/-- The two pure matches pay two and one, respectively. -/
noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]

/-- Row gradient and negative column gradient. -/
noncomputable def F (z : Z) : Z :=
  WithLp.toLp 2 (WithLp.toLp 2 (A *ᵥ z.snd.ofLp), WithLp.toLp 2 (-(Aᵀ *ᵥ z.fst.ofLp)))

/-- The payoff in coordinates, with no feasibility assumptions. -/
theorem payoff (p q : Fin 2 → ℝ) : mixedPayoff A p q = 2 * p 0 * q 0 + p 1 * q 1 := by
  norm_num [A, mixedPayoff, Fin.sum_univ_two, Matrix.diagonal_apply]
  ring

/-- The two self-payments at a test pair cancel. -/
theorem pairing (z u : Z) : ⟪F u, z - u⟫ =
    mixedPayoff A z.fst.ofLp u.snd.ofLp - mixedPayoff A u.fst.ofLp z.snd.ofLp := by
  rw [payoff, payoff]
  norm_num [F, A, WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.mulVec_diagonal, Matrix.diagonal_transpose]
  ring

/-- The operator is skew: the monotonicity inequality is always tight. -/
theorem skew (z u : Z) : ⟪F z - F u, z - u⟫ = 0 := by
  rw [inner_sub_left, pairing, ← neg_sub u z, inner_neg_right, pairing, neg_sub, sub_self]

theorem monotone_F : IsStronglyMonotoneOn C F 0 := by
  intro z _ u _
  rw [zero_mul, skew]

/-- Both blocks have operator norm at most two in the Euclidean product. -/
theorem lipschitz_F : LipschitzWith 2 F := by
  refine LipschitzWith.of_dist_le_mul fun z u => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  norm_num [F, A, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Matrix.mulVec_diagonal,
    Matrix.diagonal_transpose, Real.norm_eq_abs, sq_abs]
  linarith only [sq_nonneg (z.fst 1 - u.fst 1), sq_nonneg (z.snd 1 - u.snd 1)]

/-- A maximizing column response can be taken pure. -/
theorem bestColumn (p : Fin 2 → ℝ) :
    IsGreatest (mixedPayoff A p '' Δ) (max (2 * p 0) (p 1)) := by
  constructor
  · rcases le_total (2 * p 0) (p 1) with h | h
    · refine ⟨![0, 1], ?_, by simp [payoff, max_eq_right h]⟩
      norm_num [mixedStrategies, Fin.sum_univ_two, Fin.forall_fin_two]
    · refine ⟨![1, 0], ?_, by simp [payoff, max_eq_left h]⟩
      norm_num [mixedStrategies, Fin.sum_univ_two, Fin.forall_fin_two]
  · rintro _ ⟨q, hq, rfl⟩
    have h : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
    rw [payoff]
    calc
      _ ≤ max (2 * p 0) (p 1) * q 0 + max (2 * p 0) (p 1) * q 1 :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (hq.1 0))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (hq.1 1))
      _ = _ := by rw [← mul_add, h, mul_one]

/-- A minimizing row response can also be taken pure. -/
theorem bestRow (q : Fin 2 → ℝ) :
    IsLeast ((fun p => mixedPayoff A p q) '' Δ) (min (2 * q 0) (q 1)) := by
  constructor
  · rcases le_total (2 * q 0) (q 1) with h | h
    · refine ⟨![1, 0], ?_, by simp [payoff, min_eq_left h]⟩
      norm_num [mixedStrategies, Fin.sum_univ_two, Fin.forall_fin_two]
    · refine ⟨![0, 1], ?_, by simp [payoff, min_eq_right h]⟩
      norm_num [mixedStrategies, Fin.sum_univ_two, Fin.forall_fin_two]
  · rintro _ ⟨p, hp, rfl⟩
    have h : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
    simp only [payoff]
    calc
      _ = min (2 * q 0) (q 1) * p 0 + min (2 * q 0) (q 1) * p 1 := by rw [← mul_add, h, mul_one]
      _ ≤ 2 * q 0 * p 0 + q 1 * p 1 :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (hp.1 0))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (hp.1 1))
      _ = _ := by ring

/-- Maximum over column strategies minus minimum over row strategies. -/
noncomputable def saddleGap (z : Z) : ℝ :=
  sSup (mixedPayoff A z.fst.ofLp '' Δ) - sInf ((fun p => mixedPayoff A p z.snd.ofLp) '' Δ)

/-- Both extrema are attained, and their strategies combine into a single VI test pair. -/
theorem weakVIGap_eq_saddleGap (z : Z) : weakVIGap C F z = saddleGap z := by
  have hmax := bestColumn z.fst.ofLp
  have hmin := bestRow z.snd.ofLp
  rw [saddleGap, hmax.csSup_eq, hmin.csInf_eq, weakVIGap]
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨q, hq, heq⟩ := hmax.1
    obtain ⟨p, hp, hep⟩ := hmin.1
    let u : Z := WithLp.toLp 2 (WithLp.toLp 2 p, WithLp.toLp 2 q)
    have hu : u ∈ C := ⟨mem_probabilitySimplex_iff_mem_mixedStrategies.mpr hp,
      mem_probabilitySimplex_iff_mem_mixedStrategies.mpr hq⟩
    exact ⟨u, hu, (pairing z u).trans (congrArg₂ (· - ·) heq hep)⟩
  · rintro _ ⟨u, hu, rfl⟩
    simp only [pairing]
    exact sub_le_sub
      (hmax.2 ⟨_, mem_probabilitySimplex_iff_mem_mixedStrategies.mp hu.2, rfl⟩)
      (hmin.2 ⟨_, mem_probabilitySimplex_iff_mem_mixedStrategies.mp hu.1, rfl⟩)

/-- Each player starts at the fair coin. -/
noncomputable def uniform : V := !₂[1 / 2, 1 / 2]

noncomputable def start : Z := WithLp.toLp 2 (uniform, uniform)

theorem uniform_eq_softmax_zero : uniform = softmax 0 := by
  apply PiLp.ext
  norm_num [uniform, softmax, Fin.sum_univ_two, Fin.forall_fin_two]

theorem start_mem : start ∈ positiveSimplexPair (Fin 2) (Fin 2) := by
  have h : uniform ∈ positiveSimplex (Fin 2) := uniform_eq_softmax_zero.symm ▸
    softmax_mem_positiveSimplex 0
  exact ⟨h, h⟩

/-- Unlike matching pennies, this game does not start in equilibrium. -/
theorem initial_gap : weakVIGap C F start = 1 / 2 := by
  rw [weakVIGap_eq_saddleGap, saddleGap, (bestColumn _).csSup_eq, (bestRow _).csInf_eq]
  norm_num [start, uniform]

/-- The positive gap rules out the uniform pair as a solution of the VI. -/
theorem start_not_solution : ¬ IsVISolution C F start := by
  intro hs
  have h : weakVIGap C F start ≤ 0 := by
    unfold weakVIGap
    refine csSup_le ⟨_, start, hs.1, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    change ⟪F u, start - u⟫ ≤ 0
    have he := skew u start
    rw [inner_sub_left, sub_eq_zero] at he
    rw [← neg_sub u start, inner_neg_right, neg_nonpos, he]
    exact hs.2 u hu
  norm_num [initial_gap] at h

/-- The radius relative to the uniform center is sharp at a pair of point masses. -/
theorem initial_radius :
    IsGreatest ((fun u => bregman pairNegEntropy pairNegEntropyGrad u start) '' C)
      (2 * Real.log 2) := by
  constructor
  · let e : V := !₂[1, 0]
    have he : e ∈ probabilitySimplex (Fin 2) := by
      norm_num [e, mem_probabilitySimplex, Fin.forall_fin_two, Fin.sum_univ_two]
    have hu : WithLp.toLp 2 (e, e) ∈ C := ⟨he, he⟩
    refine ⟨_, hu, ?_⟩
    simp only [bregman_pairNegEntropy hu start_mem]
    norm_num [relativeEntropy, start, uniform, e, Fin.sum_univ_two, two_mul]
  · rintro _ ⟨u, hu, rfl⟩
    simp only [bregman_pairNegEntropy hu start_mem]
    rw [start, uniform_eq_softmax_zero, two_mul]
    simpa using add_le_add (relativeEntropy_softmax_zero_le hu.1)
      (relativeEntropy_softmax_zero_le hu.2)

/-- Each step corrects from the current center, not from the predictor. -/
noncomputable def center (k : ℕ) : Z := (mirrorProx pairEntropyProx F (1 / 2))^[k] start

/-- The point used to evaluate the second field in step `k`. -/
noncomputable def prediction (k : ℕ) : Z := mirrorPredict pairEntropyProx F (1 / 2) (center k)

/-- Neither sequence ever loses a positive coordinate. -/
theorem iterates_positive (k : ℕ) : center k ∈ positiveSimplexPair (Fin 2) (Fin 2) ∧
    prediction k ∈ positiveSimplexPair (Fin 2) (Fin 2) := by
  have hp := isBregmanProx_pairEntropyProx (Fin 2) (Fin 2)
  have hx : center k ∈ positiveSimplexPair (Fin 2) (Fin 2) :=
    mirrorProx_mem hp F _ start_mem k
  exact ⟨hx, (hp _ hx _).1⟩

/-- At equal initial weights a higher cost gives a strictly smaller new weight. -/
theorem tilt_lt {i j : Fin 2} (v : V) (h : v j < v i) :
    entropyProx uniform v i < entropyProx uniform v j := by
  have hu : uniform i = uniform j := by
    rw [uniform_eq_softmax_zero]
    simp [softmax]
  unfold entropyProx
  rw [← Real.log_lt_log_iff (softmax_pos _ _) (softmax_pos _ _), log_softmax, log_softmax,
    sub_lt_sub_iff_right]
  change Real.log (uniform i) - v i < Real.log (uniform j) - v j
  rw [hu]
  exact sub_lt_sub_left h _

/-- The first prediction is nonuniform in both blocks, in opposite directions. -/
theorem first_prediction_nonuniform :
    (prediction 0).fst 0 < (prediction 0).fst 1 ∧
    (prediction 0).snd 1 < (prediction 0).snd 0 := by
  constructor
  · apply tilt_lt ((1 / 2 : ℝ) • F start).fst
    norm_num [start, uniform, F, A, Matrix.mulVec_diagonal]
  · apply tilt_lt ((1 / 2 : ℝ) • F start).snd
    norm_num [start, uniform, F, A, Matrix.diagonal_transpose, Matrix.mulVec_diagonal]

/-- The first correction also moves, since the column prediction favors action zero. -/
theorem first_correction_moves : center 1 ≠ start := by
  have h : (center 1).fst 0 < (center 1).fst 1 := by
    apply tilt_lt ((1 / 2 : ℝ) • F (prediction 0)).fst
    norm_num [F, A, Matrix.mulVec_diagonal]
    linarith only [first_prediction_nonuniform.2, (iterates_positive 0).2.2.2 1]
  intro he
  rw [he] at h
  exact lt_irrefl (1 / 2 : ℝ) h

/-- Average of the predictions, beginning at the nonuniform prediction above. -/
noncomputable def average (N : ℕ) : Z := mirrorProxAverage pairEntropyProx F (1 / 2) start N

theorem average_one : average 1 = prediction 0 := by
  simp [average, mirrorProxAverage, iterateAverage, prediction, center]

/-- The endpoint step size `t L = 1` gives the stated saddle gap for every positive horizon. -/
theorem average_gap_bound (N : ℕ) (hN : 0 < N) :
    average N ∈ C ∧ 0 ≤ saddleGap (average N) ∧ saddleGap (average N) ≤ 4 * Real.log 2 / N := by
  have h := mirrorProx_gap_le (convex_simplexPair _ _) (isBregmanOn_pairNegEntropy _ _)
    (isBregmanProx_pairEntropyProx _ _) monotone_F lipschitz_F.lipschitzOnWith
    (t := 1 / 2) (by norm_num) (by norm_num) start_mem (Ω := 2 * Real.log 2)
    (fun u hu => initial_radius.2 ⟨u, hu, rfl⟩) hN
  rw [weakVIGap_eq_saddleGap, show 2 * Real.log 2 / (N * (1 / 2 : ℝ)) =
    4 * Real.log 2 / N by ring] at h
  exact h

end Optimlib.Examples.Nemirovski2004

#print axioms Optimlib.Examples.Nemirovski2004.A
#print axioms Optimlib.Examples.Nemirovski2004.F
#print axioms Optimlib.Examples.Nemirovski2004.payoff
#print axioms Optimlib.Examples.Nemirovski2004.pairing
#print axioms Optimlib.Examples.Nemirovski2004.skew
#print axioms Optimlib.Examples.Nemirovski2004.monotone_F
#print axioms Optimlib.Examples.Nemirovski2004.lipschitz_F
#print axioms Optimlib.Examples.Nemirovski2004.bestColumn
#print axioms Optimlib.Examples.Nemirovski2004.bestRow
#print axioms Optimlib.Examples.Nemirovski2004.saddleGap
#print axioms Optimlib.Examples.Nemirovski2004.weakVIGap_eq_saddleGap
#print axioms Optimlib.Examples.Nemirovski2004.uniform
#print axioms Optimlib.Examples.Nemirovski2004.start
#print axioms Optimlib.Examples.Nemirovski2004.uniform_eq_softmax_zero
#print axioms Optimlib.Examples.Nemirovski2004.start_mem
#print axioms Optimlib.Examples.Nemirovski2004.initial_gap
#print axioms Optimlib.Examples.Nemirovski2004.start_not_solution
#print axioms Optimlib.Examples.Nemirovski2004.initial_radius
#print axioms Optimlib.Examples.Nemirovski2004.center
#print axioms Optimlib.Examples.Nemirovski2004.prediction
#print axioms Optimlib.Examples.Nemirovski2004.iterates_positive
#print axioms Optimlib.Examples.Nemirovski2004.tilt_lt
#print axioms Optimlib.Examples.Nemirovski2004.first_prediction_nonuniform
#print axioms Optimlib.Examples.Nemirovski2004.first_correction_moves
#print axioms Optimlib.Examples.Nemirovski2004.average
#print axioms Optimlib.Examples.Nemirovski2004.average_one
#print axioms Optimlib.Examples.Nemirovski2004.average_gap_bound
