import Optimlib

/-! Tang and Lim (2026), *Semidefinite programming is almost always polynomial time*,
https://arxiv.org/abs/2612.27844, Sections 1–2 and Appendix F.1. -/

set_option autoImplicit false

open Finset
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace Optimlib.Examples.TangLim2026

variable {n m ℓ : ℕ}

local notation "S" => SymmetricMatrix (Fin n)
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "K" => positiveSemidefiniteCone (Fin n)

open SymmetricGrid

abbrev Grid (n m ℓ : ℕ) := SymmetricGrid n m (2 ^ ℓ)

theorem primal_iff (a : Fin m → S) (b : E) :
    (conicFeasible K (rowMap a) b).Nonempty ↔
      ∃ X : S, X.toMatrix.PosSemidef ∧ ∀ i, ((a i).toMatrix * X.toMatrix).trace = b i := by
  simp only [Set.nonempty_def, mem_sdpFeasible_iff, PiLp.ext_iff, rowMap_apply,
    SymmetricMatrix.inner_eq_trace, and_comm]

theorem dual_iff (a : Fin m → S) (c : S) :
    (conicDualFeasible K (rowMap a) c).Nonempty ↔
      ∃ x : E, (c + ∑ i, x i • a i).toMatrix.PosSemidef := by
  rw [Set.nonempty_def]
  apply (Equiv.neg E).exists_congr
  intro y
  rw [mem_sdpDualFeasible_iff, adjoint_rowMap_apply, Equiv.neg_apply]
  simp [sub_eq_add_neg]

theorem primal_sign [NeZero n] [NeZero m] (a : Fin m → S) (b : E) {estimate ε : ℝ}
    (he : |estimate - sdpPrimalMargin (rowMap a) b| ≤ ε / 2) (hs : ε / 2 < |estimate|) :
    (∃ X : S, X.toMatrix.PosSemidef ∧ ∀ i, ((a i).toMatrix * X.toMatrix).trace = b i) ↔
      estimate < 0 := by
  rw [← primal_iff]
  obtain ⟨hp, hn, _⟩ := sdpPrimalMargin_test he
  have hε := (abs_nonneg _).trans he
  rcases lt_abs.mp hs with h | h
  · exact iff_of_false (Set.not_nonempty_iff_eq_empty.mpr (hp h)) (hε.trans h.le).not_gt
  · exact iff_of_true (hn (by linarith)) (by linarith)

theorem dual_test [NeZero n] (a : Fin m → S) (c : S) {estimate ε : ℝ}
    (he : |estimate - sdpDualMargin (rowMap a) c| ≤ ε / 2) :
    (∃ x : E, (c + ∑ i, x i • a i).toMatrix.PosSemidef) ↔
      if |estimate| ≤ ε / 2 then
        ∃ x : E, ∀ k < n, 0 ≤ (-(c + ∑ i, x i • a i).toMatrix).charpoly.coeff k
      else 0 < estimate := by
  split
  · simp only [SymmetricMatrix.posSemidef_iff_charpoly_neg_coeff_nonneg, Fintype.card_fin]
  · rename_i hs
    rw [← dual_iff]
    obtain ⟨hp, hn, _⟩ := sdpDualMargin_test he
    have hε := (abs_nonneg _).trans he
    rcases lt_abs.mp (not_le.mp hs) with h | h
    · exact iff_of_true (hp h) (hε.trans_lt h)
    · exact iff_of_false (Set.not_nonempty_iff_eq_empty.mpr (hn (by linarith))) (by linarith)

/-- Tang and Lim (2026), arXiv:2612.27844, equations (5) and (9). -/
theorem grid_cost (base : Fin m → S) (f : (Fin m → S) → ℝ) (estimate : Grid n m ℓ → ℝ)
    (τ : Grid n m ℓ → ℕ) (s t : ℕ) {ε p : ℝ}
    (he : ∀ u, |estimate u - f (perturb base u)| ≤ ε / 2)
    (hfast : ∀ u, ε / 2 < |estimate u| → τ u ≤ s)
    (htotal : ∀ u, τ u ≤ s + t)
    (hsmall : (𝔼 u : Grid n m ℓ, if |f (perturb base u)| ≤ ε then (1 : ℝ) else 0) ≤ p) :
    (𝔼 u, if s < τ u then (1 : ℝ) else 0) ≤ p ∧ (𝔼 u, (τ u : ℝ)) ≤ s + t * p := by
  have htail : (𝔼 u, if s < τ u then (1 : ℝ) else 0) ≤ p := by
    refine le_trans (expect_le_expect fun u _ => ?_) hsmall
    by_cases hu : s < τ u
    · have hf : |estimate u| ≤ ε / 2 := le_of_not_gt fun h => hu.not_ge (hfast u h)
      have hd := abs_sub_abs_le_abs_sub (f (perturb base u)) (estimate u)
      rw [abs_sub_comm] at hd
      have hm : |f (perturb base u)| ≤ ε := by linarith [he u]
      simp [hu, hm]
    · rw [ite_eq_right hu]
      split <;> norm_num
  refine ⟨htail, ?_⟩
  calc
    (𝔼 u, (τ u : ℝ)) ≤ 𝔼 u, ((s : ℝ) + t * (if s < τ u then (1 : ℝ) else 0)) := by
      apply expect_le_expect
      intro u _
      split
      · rw [mul_one]
        exact_mod_cast htotal u
      · rename_i h
        rw [mul_zero, add_zero]
        exact_mod_cast le_of_not_gt h
    _ ≤ s + t * p := by
      rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
      exact add_le_add_right (mul_le_mul_of_nonneg_left htail (by positivity)) _

theorem adaptive_primal [NeZero n] [NeZero m] (a : Fin m → S) (b : E) (t : AdaptiveSign)
    (ha : t.Accurate (-sdpPrimalMargin (rowMap a) b))
    (he : (t.fallback ()).1 = true ↔
      ∃ X : S, X.toMatrix.PosSemidef ∧ ∀ i, ((a i).toMatrix * X.toMatrix).trace = b i) :
    (t.run ((2 * n) ^ m)).1 = true ↔ (conicFeasible K (rowMap a) b).Nonempty := by
  rw [← primal_iff] at he
  refine AdaptiveSign.run_correct ha ?_ ?_ he _
  · exact fun h => conicFeasible_nonempty_of_sdpPrimalMargin_neg (neg_pos.mp h)
  · exact fun h => Set.not_nonempty_iff_eq_empty.mpr
      (conicFeasible_eq_empty_of_sdpPrimalMargin_pos (neg_neg_iff_pos.mp h))

theorem adaptive_dual [NeZero n] (a : Fin m → S) (c : S) (t : AdaptiveSign)
    (ha : t.Accurate (sdpDualMargin (rowMap a) c))
    (he : (t.fallback ()).1 = true ↔
      ∃ x : E, ∀ j < n, 0 ≤ (-(c + ∑ i, x i • a i).toMatrix).charpoly.coeff j) :
    (t.run ((2 * n) ^ m)).1 = true ↔ (conicDualFeasible K (rowMap a) c).Nonempty := by
  refine AdaptiveSign.run_correct ha conicDualFeasible_nonempty_of_sdpDualMargin_pos
    (fun h => Set.not_nonempty_iff_eq_empty.mpr (conicDualFeasible_eq_empty_of_sdpDualMargin_neg h)) ?_ _
  rw [dual_iff]
  simpa only [SymmetricMatrix.posSemidef_iff_charpoly_neg_coeff_nonneg, Fintype.card_fin] using he

section Uniform

variable {d : ℕ} [NeZero n]

def UniformCost (τ : Grid d m ℓ → ℕ) (s D : ℕ) : Prop :=
  let p := 2 * (m : ℝ) * d / 2 ^ ℓ
  (𝔼 u, if s < τ u then (1 : ℝ) else 0) ≤ p ∧
    ∀ r : ℕ, (𝔼 u, (τ u : ℝ) ^ r) ≤ (1 + p * (D : ℝ) ^ r) * (s : ℝ) ^ r

private theorem adaptive_tail (sample : Grid d m ℓ → Fin m → S) (f : (Fin m → S) → ℝ)
    (test : (Fin m → S) → AdaptiveSign) {A k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (ha : ∀ u : Grid d m ℓ, (test (sample u)).Accurate (f (sample u)))
    (hc : ∀ u : Grid d m ℓ, (test (sample u)).CostBound A k ((2 * n) ^ m))
    (hsmall : (𝔼 u : Grid d m ℓ, if |f (sample u)| ≤ 1 / 2 ^ q then (1 : ℝ) else 0) ≤
      2 * (m : ℝ) * d / 2 ^ ℓ) :
    UniformCost (fun u => ((test (sample u)).run ((2 * n) ^ m)).2)
      (AdaptiveSign.budget A k q) (((2 * n) ^ m) ^ k) := by
  let τ := fun u => ((test (sample u)).run ((2 * n) ^ m)).2
  let s := AdaptiveSign.budget A k q
  let D := ((2 * n) ^ m) ^ k
  have ht : (𝔼 u, if s < τ u then (1 : ℝ) else 0) ≤ 2 * (m : ℝ) * d / 2 ^ ℓ := by
    refine le_trans (expect_le_expect fun u _ => ?_) hsmall
    by_cases h : |f (sample u)| ≤ 1 / 2 ^ q
    · rw [ite_eq_left h]
      split <;> norm_num
    · have hb := AdaptiveSign.run_cost_le (ha u) (hc u) hk hq (.inr (lt_of_not_ge h))
      rw [ite_eq_right h, ite_eq_right hb.not_gt]
  refine ⟨ht, fun r => ?_⟩
  calc
    _ ≤ 𝔼 u, (1 + (if s < τ u then (1 : ℝ) else 0) * (D : ℝ) ^ r) * (s : ℝ) ^ r := by
      refine expect_le_expect fun u _ => ?_
      change (τ u : ℝ) ^ r ≤ _
      split
      · have hn := NeZero.pos n
        have hu : τ u ≤ s * D := (AdaptiveSign.run_cost_bounds (ha u) (hc u) hk (by positivity) hq).1
        rw [one_mul]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (pow_nonneg (Nat.cast_nonneg _) _))
        rw [← mul_pow, mul_comm]
        exact_mod_cast Nat.pow_le_pow_left hu r
      · rename_i h
        rw [zero_mul, add_zero, one_mul]
        exact_mod_cast Nat.pow_le_pow_left (le_of_not_gt h) r
    _ ≤ _ := by
      rw [← expect_mul, expect_add_distrib, Fintype.expect_const, ← expect_mul]
      gcongr

theorem UniformCost.moment_le_two {τ : Grid d m ℓ → ℕ} {s D r : ℕ}
    (h : UniformCost τ s D) (hbits : 2 * m * d * D ^ r ≤ 2 ^ ℓ) :
    (𝔼 u, (τ u : ℝ) ^ r) ≤ 2 * (s : ℝ) ^ r := by
  have hp : 2 * (m : ℝ) * d / 2 ^ ℓ * D ^ r ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    exact_mod_cast hbits
  exact (h.2 r).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

variable [NeZero d]

theorem adaptive_primal_tail [NeZero m] {sample : Grid d m ℓ → Fin m → S}
    (hs : RespectsShifts sample) (b : E)
    (test : (Fin m → S) → AdaptiveSign) {A k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (ha : ∀ u : Grid d m ℓ, (test (sample u)).Accurate
      (-sdpPrimalMargin (rowMap (sample u)) b))
    (hc : ∀ u : Grid d m ℓ, (test (sample u)).CostBound A k ((2 * n) ^ m))
    (hε : 1 / (2 : ℝ) ^ q < 1 / 6) (hb : ∀ v : Grid d m ℓ,
      3 * (1 / 2 ^ q) * (1 + ‖b.ofLp‖ +
        2 * |((rowMap (sample v)).adjoint (-b)).minEigenvalue|) < ‖b‖ ^ 2) :
    UniformCost (fun u => ((test (sample u)).run ((2 * n) ^ m)).2)
      (AdaptiveSign.budget A k q) (((2 * n) ^ m) ^ k) := by
  refine adaptive_tail sample (fun a => -sdpPrimalMargin (rowMap a) b) test hk hq ha hc ?_
  simpa only [abs_neg, Nat.cast_pow, Nat.cast_ofNat] using primal_margin_small hs b hε hb

theorem adaptive_dual_tail {sample : Grid d m ℓ → Fin m → S}
    (hs : RespectsShifts sample) (c : S)
    (test : (Fin m → S) → AdaptiveSign) {A k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (ha : ∀ u : Grid d m ℓ, (test (sample u)).Accurate
      (sdpDualMargin (rowMap (sample u)) c))
    (hc : ∀ u : Grid d m ℓ, (test (sample u)).CostBound A k ((2 * n) ^ m))
    (hε : 1 / (2 : ℝ) ^ q < 1 / 2) (hy : ∀ u : Grid d m ℓ, ∃ Y : S, Y.toMatrix.PosSemidef ∧
      ⟪c, Y⟫ + 1 / 2 ^ q * ⟪(1 : S), Y⟫ +
        2 * (1 / 2 ^ q) * ∑ i, |rowMap (sample u) Y i| < 0) :
    UniformCost (fun u => ((test (sample u)).run ((2 * n) ^ m)).2)
      (AdaptiveSign.budget A k q) (((2 * n) ^ m) ^ k) := by
  refine adaptive_tail sample (fun a => sdpDualMargin (rowMap a) c) test hk hq ha hc ?_
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using dual_margin_small hs c hε hy

omit [NeZero n] in
theorem UniformCost.identity {k s : ℕ} {τ : Grid 1 m (GridWidth.identityBits n m k) → ℕ}
    (h : UniformCost τ s (((2 * n) ^ m) ^ k))
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m < n * (n + 1) / 2) (hk : 1 ≤ k) :
    (𝔼 u, if s < τ u then (1 : ℝ) else 0) ≤ 1 / (n : ℝ) ^ m ∧
      (𝔼 u, (τ u : ℝ)) ≤ 2 * s := by
  constructor
  · exact h.1.trans (by simpa using GridWidth.identity_tail_le hn hm hmn hk)
  · have hw : 2 * m * 1 * (((2 * n) ^ m) ^ k) ^ 1 ≤ 2 ^ GridWidth.identityBits n m k := by
      simpa using GridWidth.identity_cost_le hn hm hmn k
    simpa using h.moment_le_two hw

variable [NeZero m]

theorem dense_primal_cost (P : DenseSDP n m) (g : GridNoise) (hb : P.b ≠ 0)
    (test : (Fin m → S) → AdaptiveSign) {A k : ℕ} (hk : 0 < k)
    (ha : ∀ u : DenseSDP.Draw g n m ℓ, (test (P.sample g u)).Accurate
      (-sdpPrimalMargin (rowMap (P.sample g u)) P.rhs))
    (hc : ∀ u : DenseSDP.Draw g n m ℓ, (test (P.sample g u)).CostBound A k ((2 * n) ^ m)) :
    UniformCost (fun u : DenseSDP.Draw g n m ℓ => ((test (P.sample g u)).run ((2 * n) ^ m)).2)
      (AdaptiveSign.budget A k (16 * P.inputBits g ℓ)) (((2 * n) ^ m) ^ k) :=
  adaptive_primal_tail (P.respectsShifts g ℓ) P.rhs test hk
    (Nat.mul_pos (by decide) (P.inputBits_pos g ℓ)) ha hc (P.tolerance_lt g ℓ)
    (P.primal_condition g hb)

theorem dense_dual_cost (P : DenseSDP n m) (g : GridNoise) (hneg : ¬ P.cost.toMatrix.PosSemidef)
    (test : (Fin m → S) → AdaptiveSign) {A k : ℕ} (hk : 0 < k)
    (ha : ∀ u : DenseSDP.Draw g n m ℓ, (test (P.sample g u)).Accurate
      (sdpDualMargin (rowMap (P.sample g u)) P.cost))
    (hc : ∀ u : DenseSDP.Draw g n m ℓ, (test (P.sample g u)).CostBound A k ((2 * n) ^ m)) :
    UniformCost (fun u : DenseSDP.Draw g n m ℓ => ((test (P.sample g u)).run ((2 * n) ^ m)).2)
      (AdaptiveSign.budget A k (16 * P.inputBits g ℓ)) (((2 * n) ^ m) ^ k) :=
  adaptive_dual_tail (P.respectsShifts g ℓ) P.cost test hk
    (Nat.mul_pos (by decide) (P.inputBits_pos g ℓ)) ha hc
    ((P.tolerance_lt g ℓ).trans (by norm_num)) (P.dual_condition g hneg)

end Uniform

theorem adaptive_grid [NeZero n] (base : Fin m → S) (f : (Fin m → S) → ℝ)
    (test : (Fin m → S) → AdaptiveSign) (w : Grid n m ℓ → ℝ) {A k q r : ℕ} {γ : ℝ}
    (hk : 0 < k) (hq : 0 < q)
    (ha : ∀ u : Grid n m ℓ, (test (perturb base u)).Accurate (f (perturb base u)))
    (hc : ∀ u : Grid n m ℓ, (test (perturb base u)).CostBound A k ((2 * n) ^ m))
    (hbits : (2 * (n : ℝ)) ^ (k * r) ≤ 2 ^ (γ * ℓ))
    (hw : ∀ u, 0 ≤ w u) (hm : (𝔼 u, w u) = 1)
    (h₂ : (𝔼 u, (w u) ^ 2) ≤ (2 : ℝ) ^ (4 * γ * ℓ * m))
    (hsmall : (𝔼 u : Grid n m ℓ, if |f (perturb base u)| ≤ 1 / 2 ^ q then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ (-(8 * γ * ℓ * m))) :
    let τ := fun u : Grid n m ℓ => ((test (perturb base u)).run ((2 * n) ^ m)).2
    let s := AdaptiveSign.budget A k q
    (𝔼 u, if s < τ u then w u else 0) ≤ (2 : ℝ) ^ (-(2 * γ * ℓ * m)) ∧
    (𝔼 u, w u * (τ u : ℝ) ^ r) ≤ (1 + (2 : ℝ) ^ (-(γ * ℓ * m))) * (s : ℝ) ^ r := by
  intro τ s
  let B := (2 * n) ^ m
  let H := (2 : ℝ) ^ (γ * ℓ * m)
  have hscale (j : ℕ) : (2 : ℝ) ^ ((j : ℝ) * γ * ℓ * m) = H ^ j := by
    rw [show (j : ℝ) * γ * ℓ * m = (γ * ℓ * m) * j by ring, Real.rpow_mul_natCast (by norm_num)]
  have hD : ((B ^ k : ℕ) : ℝ) ^ r ≤ H := by
    unfold B H
    push_cast
    rw [← pow_mul, ← pow_mul, Nat.mul_comm m, pow_mul, Real.rpow_mul_natCast (by norm_num)]
    exact pow_le_pow_left₀ (by positivity) hbits _
  have hfast (u : Grid n m ℓ) (hu : ¬ |f (perturb base u)| ≤ 1 / 2 ^ q) : τ u ≤ s :=
    AdaptiveSign.run_cost_le (ha u) (hc u) hk hq (.inr (lt_of_not_ge hu))
  have hmax (u : Grid n m ℓ) : τ u ≤ s * B ^ k := by
    have hn := NeZero.pos n
    have hB : 0 < B := by unfold B; positivity
    exact (AdaptiveSign.run_cost_bounds (ha u) (hc u) hk hB hq).1
  rw [show (2 : ℝ) ^ (4 * γ * ℓ * m) = H ^ 4 by simpa using hscale 4] at h₂
  rw [Real.rpow_neg (by norm_num),
    show (2 : ℝ) ^ (8 * γ * ℓ * m) = H ^ 8 by simpa using hscale 8] at hsmall
  have h := weighted_tail_moment_le τ w (fun u => |f (perturb base u)| ≤ 1 / 2 ^ q)
    (by unfold H; positivity) hw hm h₂ hsmall hfast hmax hD
  rw [← hscale 2] at h
  simpa only [Nat.cast_ofNat, H, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] using h

theorem adaptive_grid_conditioned [NeZero n] (base : Fin m → S) (f : (Fin m → S) → ℝ)
    (test : (Fin m → S) → AdaptiveSign) (event : Finset (Grid n m ℓ)) {A k q r : ℕ} {γ : ℝ}
    (hk : 0 < k) (hq : 0 < q)
    (ha : ∀ u : Grid n m ℓ, (test (perturb base u)).Accurate (f (perturb base u)))
    (hc : ∀ u : Grid n m ℓ, (test (perturb base u)).CostBound A k ((2 * n) ^ m))
    (hn : 2 ≤ n) (hγ : 0 < γ) (hℓ : 2 * (k : ℝ) / γ * r * Real.logb 2 n ≤ ℓ)
    (hp : (2 : ℝ) ^ (-(4 * γ * ℓ * m)) ≤ (event.dens : ℝ))
    (hsmall : (𝔼 u : Grid n m ℓ, if |f (perturb base u)| ≤ 1 / 2 ^ q then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ (-(8 * γ * ℓ * m))) :
    let τ := fun u : Grid n m ℓ => ((test (perturb base u)).run ((2 * n) ^ m)).2
    let s := AdaptiveSign.budget A k q
    (𝔼 u ∈ event, if s < τ u then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(2 * γ * ℓ * m)) ∧
    (𝔼 u ∈ event, (τ u : ℝ) ^ r) ≤ (1 + (2 : ℝ) ^ (-(γ * ℓ * m))) * (s : ℝ) ^ r := by
  intro τ s
  rw [Real.rpow_neg (by norm_num)] at hp
  have hE : event.Nonempty := dens_pos.mp (NNRat.cast_pos.mp (lt_of_lt_of_le (by positivity) hp))
  have h₂ := (expect_conditionalWeight_sq hE).le.trans (inv_le_of_inv_le₀ (by positivity) hp)
  have h := adaptive_grid base f test (conditionalWeight event) hk hq ha hc
    (GridWidth.pow_le_of_logb_le hn hγ hℓ) (conditionalWeight_nonneg event)
    (expect_conditionalWeight hE) h₂ hsmall
  rw [← expect_conditionalWeight_mul hE, ← expect_conditionalWeight_mul hE (fun u => (τ u : ℝ) ^ r)]
  simpa only [mul_ite, mul_one, mul_zero] using h

theorem adaptive_grid_fixed_bits [NeZero n] (base : Fin m → S) (f : (Fin m → S) → ℝ)
    (test : (Fin m → S) → AdaptiveSign) (bits : Finset (BitIndex n m ℓ))
    (values : BitIndex n m ℓ → Bool) {A k q r : ℕ} {γ : ℝ}
    (hk : 0 < k) (hq : 0 < q)
    (ha : ∀ u : Grid n m ℓ, (test (perturb base u)).Accurate (f (perturb base u)))
    (hc : ∀ u : Grid n m ℓ, (test (perturb base u)).CostBound A k ((2 * n) ^ m))
    (hn : 2 ≤ n) (hγ : 0 < γ) (hℓ : 2 * (k : ℝ) / γ * r * Real.logb 2 n ≤ ℓ)
    (hcard : bits.card ≤ ⌊4 * γ * ℓ * m⌋₊)
    (hsmall : (𝔼 u : Grid n m ℓ, if |f (perturb base u)| ≤ 1 / 2 ^ q then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ (-(8 * γ * ℓ * m))) :
    let τ := fun u : Grid n m ℓ => ((test (perturb base u)).run ((2 * n) ^ m)).2
    let s := AdaptiveSign.budget A k q
    (𝔼 u ∈ fixedBits (bitEquiv n m ℓ) bits values, if s < τ u then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-(2 * γ * ℓ * m)) ∧
    (𝔼 u ∈ fixedBits (bitEquiv n m ℓ) bits values, (τ u : ℝ) ^ r) ≤ (1 + (2 : ℝ) ^ (-(γ * ℓ * m))) * (s : ℝ) ^ r := by
  refine adaptive_grid_conditioned base f test _ hk hq ha hc hn hγ hℓ ?_ hsmall
  rw [dens_fixedBits, one_div, Real.rpow_neg (by norm_num)]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    ((Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity)))

def paperPrecision (n N : ℕ) : ℕ := 100 * n ^ 160 * (N + 2) ^ 100

def polynomialBudget (d k m₀ N : ℕ) : ℕ :=
  AdaptiveSign.budget ((4 * N + 2) ^ d) k (paperPrecision N N) * ((2 * N) ^ m₀) ^ k

open Polynomial in
theorem polynomialBudget_eq (d k m₀ : ℕ) :
    ∃ p : Polynomial ℕ, ∀ N, polynomialBudget d k m₀ N = p.eval N := by
  refine ⟨2 * ((4 * X + 2) ^ d * (2 * (100 * X ^ 160 * (X + 2) ^ 100)) ^ k) *
    ((2 * X) ^ m₀) ^ k, fun N => ?_⟩
  simp [polynomialBudget, AdaptiveSign.budget, paperPrecision]

theorem dense_grid_moment [NeZero n] (P : DenseSDP n m) (f : (Fin m → S) → ℝ)
    (test : (Fin m → S) → AdaptiveSign) (w : Grid n m ℓ → ℝ)
    {d k m₀ r : ℕ} {γ : ℝ} (hn : 2 ≤ n) (hk : 0 < k) (hγ : 0 < γ)
    (hℓ : 2 * (k : ℝ) / γ * r * Real.logb 2 n ≤ ℓ)
    (ha : ∀ u : Grid n m ℓ, (test (perturb P.rows u)).Accurate (f (perturb P.rows u)))
    (hc : ∀ u : Grid n m ℓ, (test (perturb P.rows u)).CostBound
      (((P.realized .full u).denseBits + 2) ^ d) k ((2 * n) ^ m))
    (hw : ∀ u, 0 ≤ w u) (hm : (𝔼 u, w u) = 1)
    (h₂ : (𝔼 u, (w u) ^ 2) ≤ (2 : ℝ) ^ (4 * γ * ℓ * m))
    (hsmall : m₀ ≤ m → (𝔼 u : Grid n m ℓ, if |f (perturb P.rows u)| ≤
      1 / 2 ^ paperPrecision n (P.inputBits .full ℓ) then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ (-(8 * γ * ℓ * m))) :
    let τ := fun u : Grid n m ℓ => ((test (perturb P.rows u)).run ((2 * n) ^ m)).2
    let s := polynomialBudget d k m₀ (P.inputBits .full ℓ)
    (𝔼 u, if s < τ u then w u else 0) ≤ (2 : ℝ) ^ (-(2 * γ * ℓ * m)) ∧
    (𝔼 u, w u * (τ u : ℝ) ^ r) ≤ (1 + (2 : ℝ) ^ (-(γ * ℓ * m))) * (s : ℝ) ^ r := by
  intro τ s
  let N := P.inputBits .full ℓ
  let A := (4 * N + 2) ^ d
  let q := paperPrecision n N
  let s₀ := AdaptiveSign.budget A k q
  have hnN : n ≤ N := (Nat.le_mul_of_pos_right n (NeZero.pos n)).trans
    (P.dimensions_le.1.trans (P.denseBits_le .full ℓ))
  have hn' := NeZero.pos n
  have hN := P.inputBits_pos .full ℓ
  have hq : 0 < q := by unfold q paperPrecision; positivity
  have hc' (u : Grid n m ℓ) : (test (perturb P.rows u)).CostBound A k ((2 * n) ^ m) := by
    have hA : ((P.realized .full u).denseBits + 2) ^ d ≤ A :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (P.realized_denseBits_full_le u) _) _
    exact ⟨fun p hp => ((hc u).1 p hp).trans (Nat.mul_le_mul_right _ hA),
      (hc u).2.trans (Nat.mul_le_mul_right _ hA)⟩
  have hbudget : s₀ ≤ AdaptiveSign.budget A k (paperPrecision N N) := by
    unfold s₀ q AdaptiveSign.budget paperPrecision
    gcongr
  have hs : s₀ ≤ s := hbudget.trans (Nat.le_mul_of_pos_right _ (by positivity))
  by_cases h : m₀ ≤ m
  · obtain ⟨ht, he⟩ := adaptive_grid P.rows f test w hk hq ha hc'
      (GridWidth.pow_le_of_logb_le hn hγ hℓ) hw hm h₂ (hsmall h)
    refine ⟨le_trans (expect_le_expect fun u _ => ?_) ht, he.trans ?_⟩
    · by_cases hu : s < τ u
      · exact le_of_eq ((ite_eq_left hu).trans (ite_eq_left (hs.trans_lt hu)).symm)
      · rw [ite_eq_right hu]
        split <;> simp [hw]
    · gcongr
  have ht (u : Grid n m ℓ) : τ u ≤ s := by
    have hl : (2 * n) ^ m ≤ (2 * N) ^ m₀ := by
      have hle := le_of_not_ge h
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hnN) _).trans
        (Nat.pow_le_pow_right (by unfold N; positivity) hle)
    exact (AdaptiveSign.run_cost_bounds (ha u) (hc' u) hk (by positivity) hq).1.trans
      (Nat.mul_le_mul hbudget (Nat.pow_le_pow_left hl k))
  constructor
  · refine le_trans (b := 𝔼 _u : Grid n m ℓ, (0 : ℝ)) (expect_le_expect fun u _ => ?_) ?_
    · exact le_of_eq (ite_eq_right (ht u).not_gt)
    · rw [Fintype.expect_const]
      positivity
  calc
    _ ≤ 𝔼 u, w u * (s : ℝ) ^ r := by
      refine expect_le_expect fun u _ => ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (ht u)) _) (hw u)
    _ = (s : ℝ) ^ r := by rw [← expect_mul, hm, one_mul]
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))

namespace HigherMoments

open scoped Classical

def early (P : DenseSDP n m) : Bool → Prop
  | true => P.cost.toMatrix.PosSemidef
  | false => P.b = 0

def feasible (P : DenseSDP n m) (dual : Bool) (a : Fin m → S) : Prop :=
  if dual then (conicDualFeasible K (rowMap a) P.cost).Nonempty
  else (conicFeasible K (rowMap a) P.rhs).Nonempty

def score [NeZero n] (P : DenseSDP n m) (dual : Bool) (a : Fin m → S) : ℝ :=
  if early P dual then 1 else if dual then sdpDualMargin (rowMap a) P.cost
    else -sdpPrimalMargin (rowMap a) P.rhs

def checked (P : DenseSDP n m) (dual : Bool) (fee : ℕ) (t : AdaptiveSign) : AdaptiveSign :=
  if early P dual then ⟨fun _ => (1, fee), fun _ => (true, fee)⟩
  else ⟨fun q => ((t.probe q).1, (t.probe q).2 + if q = 1 then fee else 0), t.fallback⟩

structure Costs [NeZero n] (P : DenseSDP n m) (dual : Bool) (a : Fin m → S)
    (t : AdaptiveSign) (fee d k size : ℕ) : Prop where
  check : fee ≤ (size + 2) ^ d
  accurate : ¬ early P dual → t.Accurate (score P dual a)
  cost : ¬ early P dual → t.CostBound ((size + 2) ^ d) k ((2 * n) ^ m)
  fallback : ¬ early P dual → ((t.fallback ()).1 = true ↔ feasible P dual a)

variable [NeZero n] {P : DenseSDP n m} {dual : Bool} {a : Fin m → SymmetricMatrix (Fin n)} {t : AdaptiveSign}
  {fee d k size : ℕ}

omit [NeZero n] in
theorem run_checked {B : ℕ} (hB : 1 < B) :
    (checked P dual fee t).run B =
      if early P dual then (true, fee) else ((t.run B).1, (t.run B).2 + fee) := by
  obtain ⟨fuel, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.clog_pos one_lt_two hB).ne'
  by_cases he : early P dual
  · norm_num [checked, he, AdaptiveSign.run, hf, AdaptiveSign.runFrom, AdaptiveSign.radius]
  have hrest (k i : ℕ) (hi : i ≠ 0) :
      (checked P dual fee t).runFrom k i = t.runFrom k i := by
    induction k generalizing i with
    | zero => simp [checked, he, AdaptiveSign.runFrom]
    | succ k ih =>
      rw [AdaptiveSign.runFrom, AdaptiveSign.runFrom]
      simp only [ih (i + 1) (Nat.succ_ne_zero _)]
      simp [checked, he, hi]
  rw [ite_eq_right he, AdaptiveSign.run, AdaptiveSign.run, hf, AdaptiveSign.runFrom,
    AdaptiveSign.runFrom]
  simp only [hrest fuel 1 one_ne_zero]
  simp only [checked, ite_eq_right he, pow_zero, ite_true]
  split <;> simp [Nat.add_right_comm]

theorem Costs.accurate_checked (h : Costs P dual a t fee d k size) :
    (checked P dual fee t).Accurate (score P dual a) := by
  by_cases he : early P dual
  · intro q _
    simp only [checked, score, ite_eq_left he, Rat.cast_one, sub_self, abs_zero]
    positivity
  · simpa only [checked, ite_eq_right he, AdaptiveSign.Accurate] using h.accurate he

theorem Costs.cost_checked (h : Costs P dual a t fee d k size) :
    (checked P dual fee t).CostBound ((size + 2) ^ (d + 1)) k ((2 * n) ^ m) := by
  have hle {q : ℕ} (hq : 0 < q) :
      (size + 2) ^ d * q ^ k + fee ≤ (size + 2) ^ (d + 1) * q ^ k := by
    rw [pow_succ, mul_right_comm]
    have hh := h.check.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n := k) hq))
    exact (Nat.add_le_add_left hh _).trans (by rw [← Nat.mul_two]; gcongr; omega)
  have hn := NeZero.pos n
  have hb := hle (q := (2 * n) ^ m) (by positivity)
  rw [checked]
  split
  · exact ⟨fun q hq => (Nat.le_add_left _ _).trans (hle hq), (Nat.le_add_left _ _).trans hb⟩
  · rename_i he
    obtain ⟨hp, hf⟩ := h.cost he
    refine ⟨fun q hq => (Nat.add_le_add (hp q hq) ?_).trans (hle hq),
      hf.trans ((Nat.le_add_right _ _).trans hb)⟩
    split <;> simp

omit [NeZero n] in
private theorem early_feasible (he : early P dual) : feasible P dual a := by
  cases dual
  · change P.b = 0 at he
    have hz : P.rhs = 0 := by ext; simp [DenseSDP.rhs_apply, he]
    exact ⟨0, mem_sdpFeasible_iff.mpr ⟨by rw [map_zero, hz], Matrix.PosSemidef.zero⟩⟩
  · exact ⟨0, mem_sdpDualFeasible_iff.mpr (by rw [map_zero, sub_zero]; exact he)⟩

theorem Costs.correct [NeZero m] (h : Costs P dual a t fee d k size) :
    ((checked P dual fee t).run ((2 * n) ^ m)).1 = true ↔ feasible P dual a := by
  apply AdaptiveSign.run_correct h.accurate_checked
  · intro hf
    by_cases he : early P dual
    · exact early_feasible he
    · rw [score, ite_eq_right he] at hf
      cases dual
      · exact conicFeasible_nonempty_of_sdpPrimalMargin_neg (neg_pos.mp hf)
      · exact conicDualFeasible_nonempty_of_sdpDualMargin_pos hf
  · intro hf
    rw [score] at hf
    split at hf
    · exact (not_lt.mpr zero_le_one hf).elim
    cases dual
    · exact Set.not_nonempty_iff_eq_empty.mpr
        (conicFeasible_eq_empty_of_sdpPrimalMargin_pos (neg_neg_iff_pos.mp hf))
    · exact Set.not_nonempty_iff_eq_empty.mpr (conicDualFeasible_eq_empty_of_sdpDualMargin_neg hf)
  · by_cases he : early P dual
    · exact iff_of_true (by simp [checked, he]) (early_feasible he)
    · simpa only [checked, ite_eq_right he] using h.fallback he

private theorem small_value {c : ℝ} {q : ℕ} (hq : 0 < q) (hp : P.MarginBound ℓ q c)
    (dual : Bool) :
    (𝔼 u : Grid n m ℓ, if |score P dual (perturb P.rows u)| ≤ 1 / 2 ^ q then (1 : ℝ) else 0)
      ≤ (2 : ℝ) ^ (-(8 * (c / 8) * ℓ * m)) := by
  have heq : (2 : ℝ) ^ (-(8 * (c / 8) * ℓ * m)) = ((2 : ℝ) ^ ℓ) ^ (-c * m) := by
    rw [← Real.rpow_natCast_mul (by norm_num), show -(8 * (c / 8) * ℓ * m) =
      (ℓ : ℝ) * (-c * m) by ring]
  rw [heq]
  by_cases he : early P dual
  · have hlt : 1 / (2 : ℝ) ^ q < 1 := by
      rw [one_div]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two hq.ne')
    simp only [score, ite_eq_left he, abs_one, ite_eq_right hlt.not_ge, Fintype.expect_const]
    positivity
  · cases dual
    · simpa only [score, ite_eq_right he, Bool.false_eq_true, ite_false, abs_neg, one_div,
        DenseSDP.sample] using! hp.1 he
    · simpa only [score, ite_eq_right he, ite_true, one_div, DenseSDP.sample] using! hp.2 he

/-- Tang and Lim, arXiv:2612.27844, Proposition 2 and Appendix F.2, (6), (7), (137). -/
def PaperEstimate : Prop :=
  ∃ (c C₀ : ℝ) (m₀ : ℕ), 0 < c ∧ 0 < C₀ ∧
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (P : DenseSDP n m), 2 ≤ n → m₀ ≤ m →
      m < n * (n + 1) / 2 → (n : ℝ) ^ C₀ ≤ (2 : ℝ) ^ ℓ →
      P.MarginBound ℓ (paperPrecision n (P.inputBits .full ℓ)) c
theorem paperEstimate_of_log (h : DenseSDP.SufficientPrecision Real.log) : PaperEstimate := by
  obtain ⟨c, C₀, C₁, m₀, hc, hC₀, hC₁, _, hb⟩ := h
  refine ⟨c, C₀, max m₀ ⌈C₁⌉₊, hc, hC₀, ?_⟩
  intro n m ℓ _ _ P hn hm hd hw
  apply (hb P (max_le_iff.mp hm).1 hd hw).mono
  rw [Nat.ceil_le]
  let N := P.inputBits .full ℓ
  have hmN : (m : ℝ) ≤ N :=
    Nat.cast_le.mpr (P.dimensions_le.2.trans (P.denseBits_le .full ℓ))
  have hC : C₁ ≤ N := (Nat.ceil_le.mp (max_le_iff.mp hm).2).trans hmN
  have hl := (Real.log_le_self (Nat.cast_nonneg m)).trans hmN
  have hn' := NeZero.pos n
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast P.inputBits_pos .full ℓ
  calc
    _ ≤ (N : ℝ) * (N * N) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)) hC₁.le).trans
        (mul_le_mul_of_nonneg_right hC (by positivity))
    _ = (N : ℝ) ^ 3 := by ring
    _ ≤ ((N : ℝ) + 2) ^ 100 :=
      (pow_le_pow_right₀ hN (by decide : 3 ≤ 100)).trans (by gcongr; linarith)
    _ ≤ _ := by
      change _ ≤ (paperPrecision n N : ℝ)
      unfold paperPrecision
      push_cast
      apply le_mul_of_one_le_left (by positivity)
      exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by exact_mod_cast hn'))

theorem uniform (hs : PaperEstimate) (d k : ℕ) (hk : 0 < k) :
    ∃ (C γ : ℝ) (p : Polynomial ℕ), 0 < C ∧ 0 < γ ∧
    ∀ {n m ℓ r : ℕ} [NeZero n] [NeZero m] (P : DenseSDP n m) (dual : Bool)
      (t : (Fin m → SymmetricMatrix (Fin n)) → AdaptiveSign)
      (fee : (Fin m → SymmetricMatrix (Fin n)) → ℕ)
      (w : Grid n m ℓ → ℝ), 2 ≤ n → m < n * (n + 1) / 2 → 1 ≤ r →
      C * r * Real.logb 2 n ≤ ℓ →
      (∀ u : Grid n m ℓ, let a := perturb P.rows u
        Costs P dual a (t a) (fee a) d k (P.realized .full u).denseBits) →
      let H := (2 : ℝ) ^ (γ * ℓ * m)
      (∀ u, 0 ≤ w u) → (𝔼 u, w u) = 1 → (𝔼 u, (w u) ^ 2) ≤ H ^ 4 →
      let run := fun u : Grid n m ℓ =>
        let a := perturb P.rows u
        (checked P dual (fee a) (t a)).run ((2 * n) ^ m)
      let s := p.eval (P.inputBits .full ℓ)
      (∀ u, (run u).1 = true ↔ feasible P dual (perturb P.rows u)) ∧
      (𝔼 u, if s < (run u).2 then w u else 0) ≤ (H ^ 2)⁻¹ ∧
      (𝔼 u, w u * ((run u).2 : ℝ) ^ r) ≤ (1 + H⁻¹) * (s : ℝ) ^ r := by
  obtain ⟨c, C₀, m₀, hc, hC₀, hprob⟩ := hs
  let γ := c / 8
  let C := max C₀ (2 * (k : ℝ) / γ)
  have hγ : 0 < γ := by unfold γ; positivity
  obtain ⟨p, hp⟩ := polynomialBudget_eq (d + 1) k m₀
  refine ⟨C, γ, p, hC₀.trans_le (le_max_left _ _), hγ, ?_⟩
  intro n m ℓ r _ _ P dual t fee w hn hd hr hℓ hcost H hw hm h₂ run s
  refine ⟨fun u => (hcost u).correct, ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog := Real.logb_nonneg one_lt_two hn'
  have hbits : 2 * (k : ℝ) / γ * r * Real.logb 2 n ≤ ℓ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Nat.cast_nonneg _)) hlog).trans hℓ
  have hgrid : (n : ℝ) ^ C₀ ≤ (2 : ℝ) ^ ℓ := by
    have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
    have hc' : C₀ ≤ C * r :=
      (le_mul_of_one_le_right hC₀.le hr').trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Nat.cast_nonneg r))
    exact (mul_le_mul_of_nonneg_right hc' hlog).trans hℓ
  have hq : 0 < paperPrecision n (P.inputBits .full ℓ) := by unfold paperPrecision; positivity
  have h₄ : H ^ 4 = (2 : ℝ) ^ (4 * γ * ℓ * m) := by
    rw [show 4 * γ * ℓ * m = (γ * ℓ * m) * ((4 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast (by norm_num)]
  rw [h₄] at h₂
  have hb := dense_grid_moment P (score P dual) (fun a => checked P dual (fee a) (t a))
    w hn hk hγ hbits (fun u => (hcost u).accurate_checked) (fun u => (hcost u).cost_checked)
    hw hm h₂ (fun h => small_value hq (hprob P hn h hd hgrid) dual)
  have h₂' : H ^ 2 = (2 : ℝ) ^ (2 * γ * ℓ * m) := by
    rw [show 2 * γ * ℓ * m = (γ * ℓ * m) * ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast (by norm_num)]
  rw [h₂']
  simpa only [hp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] using hb

end HigherMoments

open HeightRange SymmetricMatrix in
theorem remaining_range [NeZero n] {W B : ℝ} (hW : 1 < W) (hB : 2 ^ n ≤ B)
    (pairs : Set (E × S))
    (hnorm : ∀ q ∈ pairs, ‖q.1.ofLp‖ = 1 ∧ q.2.toMatrix.trace = 1)
    (hlow : ¬ ∃ q ∈ pairs, HasLowHeight W (B ^ 60)⁻¹ m q.1 ∨
      HasLowHeight W (B ^ 60)⁻¹ m (coef q.2))
    (hhigh : ¬ ∃ q ∈ pairs, HasHighCost W (B ^ 60)⁻¹ m q.1 ∧
      HasHighCost W (B ^ 60)⁻¹ m (coef q.2)) :
    ∀ q ∈ pairs, InRemainingRange W (B ^ 60)⁻¹ m q.1 ∨
      InRemainingRange W (B ^ 60)⁻¹ m (coef q.2) := by
  have hk : (60 : ℕ) ≠ 0 := by decide
  generalize (60 : ℕ) = k at hk hlow hhigh ⊢
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hnB : (n : ℝ) < B := lt_of_lt_of_le (by exact_mod_cast Nat.lt_two_pow_self) hB
  have hd : (n : ℝ) < B ^ k := by
    exact lt_of_lt_of_le hnB (le_self_pow₀ (hn.trans hnB.le) hk)
  intro q hq
  obtain ⟨hx, hY⟩ := hnorm q hq
  have hx' : (B ^ k)⁻¹ < ‖q.1‖ := calc
    _ < 1 := inv_lt_one_of_one_lt₀ (hn.trans_lt hd)
    _ = ‖q.1.ofLp‖ := hx.symm
    _ ≤ ‖q.1‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg q.1)).mpr (PiLp.norm_apply_le q.1)
  have hy' : (B ^ k)⁻¹ < ‖coef q.2‖ := by
    have h := one_div_sqrt_card_le_norm_coef_of_trace_eq_one hY
    rw [Fintype.card_fin, one_div] at h
    exact (inv_strictAnti₀ (by positivity) (((Real.sqrt_le_iff).mpr ⟨by positivity, le_self_pow₀ hn two_ne_zero⟩).trans_lt hd)).trans_le h
  apply Or.imp (HeightRange.remaining_range hW hx' fun h => hlow ⟨q, hq, .inl h⟩)
    (HeightRange.remaining_range hW hy' fun h => hlow ⟨q, hq, .inr h⟩)
  exact not_and_or.mp fun h => hhigh ⟨q, hq, h⟩

section SmallHeight

open scoped Classical Matrix.Norms.L2Operator
open RationalSubspace

variable {B : ℝ}

private theorem matrix_dimensions (hn : 2 ≤ n) (hmn : m < n * (n + 1) / 2)
    (hnB : (2 : ℝ) ^ n ≤ B) :
    m ≤ n ^ 2 ∧ Fintype.card (Sym2 (Fin n)) ≤ n ^ 2 ∧ (n : ℝ) ≤ B := by
  have hd : n * (n + 1) ≤ 2 * n ^ 2 := by
    calc
      _ ≤ n * (2 * n) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel,
    mul_comm (n + 1)]
  exact ⟨by omega, by omega, le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) hnB⟩

variable {s W : ℕ} {D : ℝ} [NeZero n] [NeZero W]
  {base : Fin m → SymmetricMatrix (Fin n)}

theorem adaptive_matrix_primal (b : E) (hs : 1 ≤ s) (hsm : s < m) (hn : 2 ≤ n)
    (hmn : m < n * (n + 1) / 2) (hB : 16 ≤ B) (hnB : (2 : ℝ) ^ n ≤ B)
    (ha : ∀ u : SymmetricGrid n m W, ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B)
    (hb : B⁻¹ ≤ ‖b.ofLp‖) (hD : 1 ≤ D) (hD' : D < Real.sqrt 2) :
    (𝔼 u : SymmetricGrid n m W, if ∃ F ∈ bounded (Sym2 (Fin n)) s D,
        PrimalMatrixEvent base b B F u then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ (13 * m) / (W : ℝ) ^ (m - s) := by
  obtain ⟨hm, hp, hnb⟩ := matrix_dimensions hn hmn hnB
  exact expect_small_height_le (k := 11) (PrimalMatrixEvent base b B) hn hp hsm.le hD hD'
    fun _ h => primal_matrix_event_le b h.1 hn hs hsm hm hB hnb ha hb

theorem adaptive_matrix_dual (c : S) (hs : 1 ≤ s) (hsm : s < m) (hn : 2 ≤ n)
    (hmn : m < n * (n + 1) / 2) (hB : 16 ≤ B) (hnB : (2 : ℝ) ^ n ≤ B)
    (ha : ∀ u : SymmetricGrid n m W, ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B)
    (hD : 1 ≤ D) (hD' : D < Real.sqrt 2) :
    (𝔼 u : SymmetricGrid n m W, if ∃ F ∈ bounded (Sym2 (Fin n)) s D,
        DualMatrixEvent base c B F u then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ (13 * m) / (W : ℝ) ^ (m - s) := by
  obtain ⟨hm, hp, hnb⟩ := matrix_dimensions hn hmn hnB
  exact expect_small_height_le (k := 11) (DualMatrixEvent base c B) hn hp hsm.le hD hD'
    fun _ h => dual_matrix_event_le c h.1 hn hs hsm hm hB hnb ha

end SmallHeight

open scoped Classical Matrix.Norms.L2Operator in
open RationalSubspace in
theorem adaptive_low_height (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m W : ℕ} [NeZero n] [NeZero W] {B : ℝ}
      (base : Fin m → SymmetricMatrix (Fin n)),
      2 ≤ n → 2 ≤ m → m < n * (n + 1) / 2 → 2 ≤ W → (n : ℝ) ^ C ≤ W →
      16 ≤ B → (2 : ℝ) ^ n ≤ B → (m : ℝ) ≤ B →
      (∀ u : SymmetricGrid n m W, ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B) →
      (∀ b : EuclideanSpace ℝ (Fin m), B⁻¹ ≤ ‖b.ofLp‖ → ‖b.ofLp‖ ≤ B →
        (𝔼 u : SymmetricGrid n m W, if
          LowHeightEvent m W η (PrimalVectorEvent base b B) u ∨
          LowHeightEvent m W η (PrimalMatrixEvent base b B) u then (1 : ℝ) else 0) ≤
            (W : ℝ) ^ (-(η * m / 2))) ∧
      (∀ c : SymmetricMatrix (Fin n), c.minEigenvalue ≤ -B⁻¹ →
        (𝔼 u : SymmetricGrid n m W, if
          LowHeightEvent m W η (DualVectorEvent base c B) u ∨
          LowHeightEvent m W η (DualMatrixEvent base c B) u then (1 : ℝ) else 0) ≤
            (W : ℝ) ^ (-(η * m / 2))) := by
  obtain ⟨k, h⟩ := exists_adaptive_height_bounds
  refine ⟨2 * ((k : ℝ) + 2) / η, by positivity, ?_⟩
  intro n m W _ _ B base hn hm hmn hw hwidth hB hnB hmB ha
  obtain ⟨hp, hd⟩ := h base hn hmn hB hnB hmB ha
  constructor
  · intro b hb hb'
    obtain ⟨hx, hy⟩ := hp b hb hb'
    exact hx.expect_either_le_of_width hy hn (by omega) hw hη hwidth
  · intro c hc
    obtain ⟨hx, hy⟩ := hd c hc
    exact hx.expect_either_le_of_width hy hn (by omega) hw hη hwidth

section FixedVector

open scoped Classical

variable {s : ℕ} [NeZero n] [NeZero m]

theorem dense_primal_subspace (P : DenseSDP n m) (ℓ : ℕ) (F : Submodule ℝ E)
    (he : Module.finrank ℝ F = s) (hn : 2 ≤ n) (hs : 1 ≤ s) (hsm : s < m)
    (hmn : m < n * (n + 1) / 2) (hb : P.b ≠ 0) :
    let ε := ((2 : ℝ) ^ (560 * P.inputBits .full ℓ))⁻¹
    (𝔼 u : Grid n m ℓ,
      let A := rowMap (P.sample .full u)
      if -ε ≤ sdpPrimalMarginOn A P.rhs F ∧ sdpPrimalMarginOn A P.rhs F ≤ sdpPrimalMargin A P.rhs ∧
        sdpPrimalMargin A P.rhs ≤ ε then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ (288 * m) / ((2 : ℝ) ^ ℓ) ^ (m - s) := by
  obtain ⟨hB, hnB, hmB, _, ha, _, hb₀, _⟩ := P.full_grid_data_bounds ℓ
  have h := primal_subspace_le (W := 2 ^ ℓ) hn hs hsm hmn P.rows P.rhs F he
    hB hnB hmB ha (hb₀ hb)
  rw [← pow_mul, show 10 * P.inputBits .full ℓ * 56 = 560 * P.inputBits .full ℓ by ring,
    Nat.cast_pow, Nat.cast_ofNat] at h
  have hf : F ≠ ⊥ := Submodule.one_le_finrank_iff.mp (hs.trans_eq he.symm)
  simpa only [sdpPrimalMarginOn_le _ _ hf, true_and, DenseSDP.sample] using h

theorem dense_dual_subspace (P : DenseSDP n m) (ℓ : ℕ) (F : Submodule ℝ E)
    (he : Module.finrank ℝ F = s) (hn : 2 ≤ n) (hs : 1 ≤ s) (hsm : s < m)
    (hmn : m < n * (n + 1) / 2) (hc : ¬ P.cost.toMatrix.PosSemidef) :
    let ε := ((2 : ℝ) ^ (560 * P.inputBits .full ℓ))⁻¹
    (𝔼 u : Grid n m ℓ,
      let A := rowMap (P.sample .full u)
      if -ε ≤ sdpDualMarginOn A P.cost F ∧ sdpDualMarginOn A P.cost F ≤ sdpDualMargin A P.cost ∧
        sdpDualMargin A P.cost ≤ ε then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ (288 * m) / ((2 : ℝ) ^ ℓ) ^ (m - s) := by
  obtain ⟨hB, hnB, hmB, _, ha, _, _, hc₀⟩ := P.full_grid_data_bounds ℓ
  have h := dual_subspace_le (W := 2 ^ ℓ) hn hs hsm hmn P.rows P.cost F he
    hB hnB hmB ha (hc₀ hc)
  rw [← pow_mul, show 10 * P.inputBits .full ℓ * 56 = 560 * P.inputBits .full ℓ by ring,
    Nat.cast_pow, Nat.cast_ofNat] at h
  simpa only [sdpDualMarginOn_le, true_and, DenseSDP.sample] using h

end FixedVector

end Optimlib.Examples.TangLim2026

#print axioms Optimlib.Examples.TangLim2026.primal_iff
#print axioms Optimlib.Examples.TangLim2026.dual_iff
#print axioms Optimlib.Examples.TangLim2026.primal_sign
#print axioms Optimlib.Examples.TangLim2026.dual_test
#print axioms Optimlib.Examples.TangLim2026.grid_cost
#print axioms Optimlib.Examples.TangLim2026.adaptive_primal
#print axioms Optimlib.Examples.TangLim2026.adaptive_dual
#print axioms Optimlib.Examples.TangLim2026.UniformCost
#print axioms Optimlib.Examples.TangLim2026.UniformCost.moment_le_two
#print axioms Optimlib.Examples.TangLim2026.adaptive_primal_tail
#print axioms Optimlib.Examples.TangLim2026.adaptive_dual_tail
#print axioms Optimlib.Examples.TangLim2026.UniformCost.identity
#print axioms Optimlib.Examples.TangLim2026.dense_primal_cost
#print axioms Optimlib.Examples.TangLim2026.dense_dual_cost
#print axioms Optimlib.Examples.TangLim2026.adaptive_grid
#print axioms Optimlib.Examples.TangLim2026.adaptive_grid_conditioned
#print axioms Optimlib.Examples.TangLim2026.adaptive_grid_fixed_bits
#print axioms Optimlib.Examples.TangLim2026.paperPrecision
#print axioms Optimlib.Examples.TangLim2026.polynomialBudget
#print axioms Optimlib.Examples.TangLim2026.polynomialBudget_eq
#print axioms Optimlib.Examples.TangLim2026.dense_grid_moment
#print axioms Optimlib.Examples.TangLim2026.HigherMoments.early
#print axioms Optimlib.Examples.TangLim2026.HigherMoments.feasible
#print axioms Optimlib.Examples.TangLim2026.HigherMoments.score
#print axioms Optimlib.Examples.TangLim2026.HigherMoments.checked
#print axioms Optimlib.Examples.TangLim2026.HigherMoments.Costs
#print axioms Optimlib.Examples.TangLim2026.HigherMoments.run_checked
#print axioms Optimlib.Examples.TangLim2026.HigherMoments.Costs.accurate_checked
#print axioms Optimlib.Examples.TangLim2026.HigherMoments.Costs.cost_checked
#print axioms Optimlib.Examples.TangLim2026.HigherMoments.Costs.correct
#print axioms Optimlib.Examples.TangLim2026.HigherMoments.PaperEstimate
#print axioms Optimlib.Examples.TangLim2026.HigherMoments.paperEstimate_of_log
#print axioms Optimlib.Examples.TangLim2026.HigherMoments.uniform
#print axioms Optimlib.Examples.TangLim2026.remaining_range
#print axioms Optimlib.Examples.TangLim2026.adaptive_matrix_primal
#print axioms Optimlib.Examples.TangLim2026.adaptive_matrix_dual
#print axioms Optimlib.Examples.TangLim2026.adaptive_low_height
#print axioms Optimlib.Examples.TangLim2026.dense_primal_subspace
#print axioms Optimlib.Examples.TangLim2026.dense_dual_subspace
