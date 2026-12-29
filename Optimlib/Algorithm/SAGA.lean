module

public import Optimlib.Algorithm.SAGATable
public import Optimlib.Analysis.FiniteSumVariance
import Optimlib.Analysis.Convergence

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators NNReal RealInnerProductSpace

namespace Optimlib.SAGA

variable {μ η : ℝ} {n : ℕ}

theorem factor_pos (μ η : ℝ) (hn : 0 < n) : 0 < factor μ η n := by
  have hn' : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  refine sub_pos.mpr ((min_le_right _ _).trans_lt ?_)
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem factor_lt_one (hμ : 0 < μ) (hη : 0 < η) (hn : 0 < n) : factor μ η n < 1 :=
  sub_lt_self _ (lt_min (mul_pos hμ hη) (by positivity))

noncomputable def sufficientSteps (μ η : ℝ) (n : ℕ) (C ε : ℝ) : ℕ :=
  ⌈Real.log (ε / C) / Real.log (factor μ η n)⌉₊

private theorem geometric_le {C ε r : ℝ} {N : ℕ} (hμ : 0 < μ) (hη : 0 < η) (hn : 0 < n)
    (hε : 0 < ε) (hr : r ≤ factor μ η n ^ N * C)
    (hN : sufficientSteps μ η n C ε ≤ N) : r ≤ ε := by
  have hρ := factor_pos μ η hn
  rcases le_or_gt C 0 with hc | hc
  · exact hr.trans ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hc).trans hε.le)
  exact le_epsilon_of_le_geometric hρ (factor_lt_one hμ hη hn) hc hε hr (Nat.ceil_le.mp hN)

private theorem combine {L d e D A : ℝ} (hn : 0 < n) (hd : 0 ≤ d) (he : 0 ≤ e) (ha : 0 ≤ A)
    (hL : 0 < L) (hη : 0 < η) (hs : η ≤ 1 / (6 * L)) (hg : D ≤ 2 * L * e) :
    d - 2 * η * (e + μ / 2 * d) + η ^ 2 * (2 * D + 2 * A) +
      4 * n * η ^ 2 * ((1 - 1 / (n : ℝ)) * A + D / n) ≤
      factor μ η n * (d + 4 * n * η ^ 2 * A) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have ht : 6 * η ^ 2 * D ≤ 2 * η * e := by
    linarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ 6 * η ^ 2 by positivity),
      mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hs) (mul_nonneg hη.le he)]
  have h₁ : (1 - μ * η) * d ≤ factor μ η n * d :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) _) hd
  have h₂ : (1 - 1 / (2 * n : ℝ)) * (4 * n * η ^ 2 * A) ≤
      factor μ η n * (4 * n * η ^ 2 * A) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_right _ _) _) (by positivity)
  rw [mul_add (factor μ η n)]
  refine le_trans ?_ (add_le_add h₁ h₂)
  field_simp
  linarith only [ht]

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

noncomputable def potential (f : ι → H → ℝ) (p : H) (η : ℝ) (s : State ι H) : ℝ :=
  ‖s.x - p‖ ^ 2 + 4 * Fintype.card ι * η ^ 2 * tableError f p s.table

variable {f : ι → H → ℝ} {L : ℝ≥0} {p : H} {N : ℕ}

local notation "G" => (fun i => gradient (f i))
local notation "m" => Fintype.card ι

theorem potential_init (f : ι → H → ℝ) (p : H) (η : ℝ) (x₀ : H) :
    potential f p η (init (fun i => gradient (f i)) x₀) =
      ‖x₀ - p‖ ^ 2 + 4 * m * η ^ 2 * gradientError f p x₀ := rfl

theorem distance_le_potential (f : ι → H → ℝ) (p : H) (η : ℝ) (s : State ι H) :
    ‖s.x - p‖ ^ 2 ≤ potential f p η s := by
  have ha : 0 ≤ tableError f p s.table := expect_nonneg fun _ _ => sq_nonneg _
  exact le_add_of_nonneg_right (by positivity)

variable [Nonempty ι] [DecidableEq ι]

theorem expect_tableError (f : ι → H → ℝ) (p : H) (η : ℝ) (s : State ι H) :
    (𝔼 i, tableError f p (step (fun j => gradient (f j)) η s i).table) =
      (1 - 1 / (m : ℝ)) * tableError f p s.table + gradientError f p s.x / m :=
  expect_step_table (fun i => gradient (f i)) η s (fun i y => ‖y - gradient (f i) p‖ ^ 2)

omit [Nonempty ι] [CompleteSpace H] in
private theorem resample_run (g : ι → H → H) (η : ℝ) (x₀ : H) (k : Fin N) (ω : Fin N → ι)
    (v : State ι H → ℝ) :
    resampleMean k (fun ξ => v (run g η x₀ ξ (k.val + 1))) ω =
      𝔼 i, v (step g η (run g η x₀ ω k.val) i) := by
  simp only [run_succ]
  rw [PrefixAdapted.resampleMean_sample (i := k) (adapted g η x₀ k.isLt.le)
    (fun i s => v (step g η s i)), uniformMean_real]

theorem conditional_tableError (f : ι → H → ℝ) (p : H) (η : ℝ) (x₀ : H) (k : Fin N)
    (ω : Fin N → ι) :
    let x := run (fun i => gradient (f i)) η x₀
    resampleMean k (fun ξ => tableError f p (x ξ (k.val + 1)).table) ω =
      (1 - 1 / (m : ℝ)) * tableError f p (x ω k.val).table +
        gradientError f p (x ω k.val).x / m := by
  intro x
  rw [resample_run _ _ _ _ _ (fun s => tableError f p s.table), expect_tableError]

variable (h : FiniteSumModel f L μ p)
include h

theorem conditional_estimator (η : ℝ) (x₀ : H) (k : Fin N) (ω : Fin N → ι) :
    resampleMean k (fun ξ => estimator G (run G η x₀ ξ k.val) (ξ k)) ω =
      gradient (uniformObjective f) (run G η x₀ ω k.val).x := by
  rw [PrefixAdapted.resampleMean_sample (i := k) (adapted G η x₀ k.isLt.le)
    (fun i s => estimator G s i)]
  simp only [estimator, run_invariant G η x₀ ω k.isLt.le]
  exact h.mean_controlVariate _ _

variable (hη : 0 < η) (hs : η ≤ 1 / (6 * (L : ℝ)))
include hη

theorem expect_step_distance (s : State ι H) (hm : s.mean = uniformMean s.table) :
    (𝔼 i, ‖(step G η s i).x - p‖ ^ 2) ≤ ‖s.x - p‖ ^ 2 -
      2 * η * (finiteSumError f p s.x + μ / 2 * ‖s.x - p‖ ^ 2) +
      η ^ 2 * (2 * gradientError f p s.x + 2 * tableError f p s.table) := by
  have he (i : ι) : ‖(step G η s i).x - p‖ ^ 2 = ‖s.x - p‖ ^ 2 -
      2 * η * ⟪controlVariate f s.x s.table i, s.x - p⟫ +
      η ^ 2 * ‖controlVariate f s.x s.table i‖ ^ 2 := by
    rw [step_x, estimator, hm, sub_right_comm, norm_sub_sq_real, real_inner_smul_right,
      real_inner_comm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc]
    rfl
  simp only [he, expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_expect,
    ← uniformMean_inner, h.mean_controlVariate]
  exact add_le_add (sub_le_sub_left (mul_le_mul_of_nonneg_left (h.inner_lower _) (by positivity)) _)
    (mul_le_mul_of_nonneg_left (h.expect_controlVariate_sq_le _ _) (sq_nonneg η))

include hs

theorem expect_step_potential (s : State ι H) (hm : s.mean = uniformMean s.table) :
    (𝔼 i, potential f p η (step G η s i)) ≤ factor μ η m * potential f p η s := by
  unfold potential
  rw [expect_add_distrib, ← mul_expect, expect_tableError]
  exact (add_le_add_left (expect_step_distance h hη s hm) _).trans
    (combine Fintype.card_pos (sq_nonneg _) (h.error_nonneg _)
      (expect_nonneg fun _ _ => sq_nonneg _) h.L_pos hη hs (h.gradientError_le _))

theorem conditional_potential (x₀ : H) (k : Fin N) (ω : Fin N → ι) :
    resampleMean k (fun ξ => potential f p η (run G η x₀ ξ (k.val + 1))) ω ≤
      factor μ η m * potential f p η (run G η x₀ ω k.val) := by
  rw [resample_run]
  exact expect_step_potential h hη hs _ (run_invariant G η x₀ ω k.isLt.le)

theorem expected_potential (x₀ : H) {k : ℕ} (hk : k ≤ N) :
    (𝔼 ω : Fin N → ι, potential f p η (run G η x₀ ω k)) ≤
      factor μ η m ^ k * potential f p η (init G x₀) := by
  induction k with
  | zero => simp only [run_zero, Fintype.expect_const, pow_zero, one_mul, le_refl]
  | succ k ih =>
    have hb := expect_le_expect (s := univ) fun ω _ =>
      conditional_potential h hη hs x₀ (N := N) ⟨k, hk⟩ ω
    rw [expect_resampleMean, ← mul_expect] at hb
    rw [pow_succ', mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk))
      (factor_pos μ η Fintype.card_pos).le)

theorem expected_distance (x₀ : H) (N : ℕ) :
    (𝔼 ω : Fin N → ι, ‖(run G η x₀ ω N).x - p‖ ^ 2) ≤
      factor μ η m ^ N * potential f p η (init G x₀) :=
  (expect_le_expect fun _ _ => distance_le_potential f p η _).trans
    (expected_potential h hη hs x₀ (le_refl N))

theorem expected_error (x₀ : H) (N : ℕ) :
    (𝔼 ω : Fin N → ι, finiteSumError f p (run G η x₀ ω N).x) ≤
      (L : ℝ) / 2 * factor μ η m ^ N * potential f p η (init G x₀) := by
  refine (expect_le_expect fun _ _ => h.error_le _).trans ?_
  rw [← mul_expect, mul_assoc]
  exact mul_le_mul_of_nonneg_left (expected_distance h hη hs x₀ N) (by positivity)

theorem distance_le_epsilon (x₀ : H) {ε : ℝ} (hε : 0 < ε)
    (hN : sufficientSteps μ η m (potential f p η (init G x₀)) ε ≤ N) :
    (𝔼 ω : Fin N → ι, ‖(run G η x₀ ω N).x - p‖ ^ 2) ≤ ε :=
  geometric_le h.mu_pos hη Fintype.card_pos hε (expected_distance h hη hs x₀ N) hN

theorem error_le_epsilon (x₀ : H) {ε : ℝ} (hε : 0 < ε)
    (hN : sufficientSteps μ η m ((L : ℝ) / 2 * potential f p η (init G x₀)) ε ≤ N) :
    (𝔼 ω : Fin N → ι, finiteSumError f p (run G η x₀ ω N).x) ≤ ε := by
  apply geometric_le h.mu_pos hη Fintype.card_pos hε _ hN
  rw [mul_left_comm, ← mul_assoc]
  exact expected_error h hη hs x₀ N

end Optimlib.SAGA
