module

public import Optimlib.Cone.PositiveSemidefinite.DenseInput
public import Optimlib.Cone.PositiveSemidefinite.RationalGap
public import Optimlib.Cone.PositiveSemidefinite.TraceMin
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace Optimlib.DenseSDP

variable {n m ℓ : ℕ} (P : DenseSDP n m) (g : GridNoise)

local notation "S" => SymmetricMatrix (Fin n)

private theorem component_le {ι : Type*} [Fintype ι] (f : ι → ℕ) (i : ι) : f i ≤ ∑ j, f j :=
  single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)

private theorem cast_lt_pow_size (a : ℕ) : (a : ℝ) < 2 ^ a.size := by
  exact_mod_cast Nat.lt_size_self a

private theorem rat_abs (a : ℚ) : |(a : ℝ)| = (a.num.natAbs : ℝ) / a.den := by
  rw [Rat.cast_def, abs_div, Nat.abs_cast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem rat_upper {a : ℚ} {N : ℕ} (ha : rationalBits a ≤ N) : |(a : ℝ)| ≤ 2 ^ N := by
  rw [rat_abs]
  refine (div_le_self (by positivity) (by exact_mod_cast a.den_pos : 1 ≤ (a.den : ℝ))).trans ?_
  exact (cast_lt_pow_size _).le.trans (pow_le_pow_right₀ (by norm_num) (by unfold rationalBits at ha; omega))

private theorem rat_lower {a : ℚ} (ha : a ≠ 0) : 1 / (2 : ℝ) ^ a.den.size ≤ |(a : ℝ)| := by
  rw [rat_abs]
  have hn : a.num ≠ 0 := by simpa using ha
  exact div_le_div₀ (by positivity) (by exact_mod_cast Int.natAbs_pos.mpr hn)
    (by exact_mod_cast a.den_pos) (cast_lt_pow_size _).le

private theorem rhs_bits (i : Fin m) : rationalBits (P.b i) ≤ P.denseBits := by
  have hi := component_le (fun j => rationalBits (P.b j)) i
  unfold denseBits
  omega

theorem rhs_sup_lower_bound (hb : P.b ≠ 0) : 1 / (2 : ℝ) ^ P.denseBits ≤ ‖P.rhs.ofLp‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
  have hd := P.rhs_bits i
  unfold rationalBits at hd
  refine le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (show (P.b i).den.size ≤ P.denseBits by omega))) ?_
  refine (rat_lower (a := P.b i) hi).trans ?_
  simpa only [Real.norm_eq_abs, rhs_apply] using norm_le_pi_norm P.rhs.ofLp i

theorem rhs_lower_bound (hb : P.b ≠ 0) : 1 / (2 : ℝ) ^ P.denseBits ≤ ‖P.rhs‖ := by
  refine (P.rhs_sup_lower_bound hb).trans ?_
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg P.rhs)).mpr (PiLp.norm_apply_le P.rhs)

theorem rhs_upper_bound : ‖P.rhs.ofLp‖ ≤ (2 : ℝ) ^ P.denseBits := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs, P.rhs_apply]
  exact rat_upper (P.rhs_bits i)

variable [NeZero n]

theorem cost_gap (hc : ¬ P.cost.toMatrix.PosSemidef) :
    1 / (2 : ℝ) ^ (10 * P.denseBits) ≤ -P.cost.minEigenvalue := by
  refine le_trans ?_ (P.cost.minEigenvalue_gap_of_rational P.A₀ P.cost_apply hc)
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  refine Nat.mul_le_mul_left 10 (le_trans ?_ (show matrixBits P.A₀ ≤ P.denseBits by
    unfold denseBits; omega))
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by unfold rationalBits; omega

omit [NeZero n] in
private theorem entry_bits (i : Fin m) (j k : Fin n) : rationalBits (P.A i j k) ≤ P.denseBits := by
  refine (component_le (fun a => rationalBits (P.A i j a)) k).trans ?_
  refine (component_le (fun b => ∑ a, rationalBits (P.A i b a)) j).trans ?_
  refine (component_le (fun c => matrixBits (P.A c)) i).trans ?_
  exact Nat.le_add_left _ _

private theorem dim_bound {d N : ℕ} (h : d ≤ N) : (d : ℝ) ≤ 2 ^ N := by
  exact_mod_cast h.trans Nat.lt_two_pow_self.le

variable [NeZero m]

theorem sample_norm_le (u : Draw g n m ℓ) (i : Fin m) :
    ‖P.sample g u i‖ ≤ 2 * ((2 : ℝ) ^ P.inputBits g ℓ) ^ 2 := by
  let U := (2 : ℝ) ^ P.inputBits g ℓ
  have hentry (j k : Fin n) : ‖(P.sample g u i).toMatrix j k‖ ≤ 2 * U := by
    rw [Real.norm_eq_abs, sample_apply, two_mul]
    refine (abs_add_le _ _).trans (add_le_add (rat_upper ((P.entry_bits i j k).trans
      (P.denseBits_le g ℓ))) ?_)
    rw [Nat.abs_cast]
    have h := (increment g u i j k).isLt.le.trans (Nat.pow_le_pow_right
      (by decide : 0 < 2) (P.noiseBits_le g ℓ))
    unfold U
    exact_mod_cast h
  have hn : (n : ℝ) ≤ U := dim_bound ((Nat.le_mul_of_pos_right n (NeZero.pos n)).trans
    (P.dimensions_le.1.trans (P.denseBits_le g ℓ)))
  rw [SymmetricMatrix.norm_eq_frobenius, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  refine (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  calc
    _ ≤ ∑ _j : Fin n, ∑ _k : Fin n, (2 * U) ^ 2 :=
      sum_le_sum fun j _ => sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hentry j k) _
    _ = n * ((n : ℝ) * (2 * U) ^ 2) := by simp
    _ ≤ U * (U * (2 * U) ^ 2) := by gcongr
    _ = (2 * U ^ 2) ^ 2 := by ring

omit [NeZero n] [NeZero m] in
private theorem two_le_scale (ℓ : ℕ) : 2 ≤ (2 : ℝ) ^ P.inputBits g ℓ :=
  le_self_pow₀ (by norm_num) (P.inputBits_pos g ℓ).ne'

private theorem adjoint_norm_le (u : Draw g n m ℓ) :
    ‖(rowMap (P.sample g u)).adjoint (-P.rhs)‖ ≤ 2 * ((2 : ℝ) ^ P.inputBits g ℓ) ^ 4 := by
  let U := (2 : ℝ) ^ P.inputBits g ℓ
  have hm : (m : ℝ) ≤ U := dim_bound (P.dimensions_le.2.trans (P.denseBits_le g ℓ))
  have hb : ‖P.rhs.ofLp‖ ≤ U := P.rhs_upper_bound.trans
    (pow_le_pow_right₀ (by norm_num) (P.denseBits_le g ℓ))
  rw [adjoint_rowMap_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin m, U * (2 * U ^ 2) := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_smul, PiLp.neg_apply, norm_neg]
      exact mul_le_mul ((norm_le_pi_norm P.rhs.ofLp i).trans hb) (P.sample_norm_le g u i)
        (norm_nonneg _) (by positivity)
    _ = m * (U * (2 * U ^ 2)) := by simp
    _ ≤ U * (U * (2 * U ^ 2)) := by gcongr
    _ = 2 * U ^ 4 := by ring

private theorem sum_row_le (u : Draw g n m ℓ) {Y : S} (hy : ‖Y‖ ≤ 1) :
    ∑ i, |rowMap (P.sample g u) Y i| ≤ 2 * ((2 : ℝ) ^ P.inputBits g ℓ) ^ 3 := by
  let U := (2 : ℝ) ^ P.inputBits g ℓ
  have hm : (m : ℝ) ≤ U := dim_bound (P.dimensions_le.2.trans (P.denseBits_le g ℓ))
  calc
    _ ≤ ∑ _i : Fin m, 2 * U ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      rw [rowMap_apply]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans
        (P.sample_norm_le g u i))
    _ = m * (2 * U ^ 2) := by simp
    _ ≤ U * (2 * U ^ 2) := by gcongr
    _ = 2 * U ^ 3 := by ring

omit [NeZero n] [NeZero m] in
theorem tolerance_lt (ℓ : ℕ) :
    1 / (2 : ℝ) ^ (16 * P.inputBits g ℓ) < 1 / 6 := by
  rw [pow_mul']
  exact one_div_lt_one_div_of_lt (by norm_num)
    (lt_of_lt_of_le (by norm_num : (6 : ℝ) < 2 ^ 16)
      (pow_le_pow_left₀ (by norm_num) (P.two_le_scale g ℓ) _))

theorem primal_condition (hb : P.b ≠ 0) (u : Draw g n m ℓ) :
    3 * (1 / 2 ^ (16 * P.inputBits g ℓ)) * (1 + ‖P.rhs.ofLp‖ +
      2 * |((rowMap (P.sample g u)).adjoint (-P.rhs)).minEigenvalue|) < ‖P.rhs‖ ^ 2 := by
  let U := (2 : ℝ) ^ P.inputBits g ℓ
  have hU : 2 ≤ U := P.two_le_scale g ℓ
  have h₁ : 1 ≤ U := by linarith
  have hu : 0 < U := by linarith
  have h₄ : U ≤ U ^ 4 := le_self_pow₀ h₁ (by decide)
  have h₁₀ : 18 < U ^ 10 :=
    lt_of_lt_of_le (by norm_num : (18 : ℝ) < 2 ^ 10) (pow_le_pow_left₀ (by norm_num) hU _)
  have hlow : 1 / U ≤ ‖P.rhs‖ :=
    (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (P.denseBits_le g ℓ))).trans (P.rhs_lower_bound hb)
  have hhigh : ‖P.rhs.ofLp‖ ≤ U :=
    P.rhs_upper_bound.trans (pow_le_pow_right₀ (by norm_num) (P.denseBits_le g ℓ))
  have ha := (SymmetricMatrix.abs_minEigenvalue_le_norm _).trans (P.adjoint_norm_le g u)
  rw [pow_mul']
  calc
    _ ≤ 3 * (1 / U ^ 16) * (6 * U ^ 4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change _ ≤ 2 * U ^ 4 at ha
      linarith
    _ < (1 / U) ^ 2 := by field_simp; linarith
    _ ≤ ‖P.rhs‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2

theorem dual_condition (hc : ¬ P.cost.toMatrix.PosSemidef) (u : Draw g n m ℓ) :
    let ε := 1 / (2 : ℝ) ^ (16 * P.inputBits g ℓ)
    ∃ Y : S, Y.toMatrix.PosSemidef ∧
      ⟪P.cost, Y⟫ + ε * ⟪(1 : S), Y⟫ + 2 * ε * ∑ i, |rowMap (P.sample g u) Y i| < 0 := by
  let U := (2 : ℝ) ^ P.inputBits g ℓ
  have hU : 2 ≤ U := P.two_le_scale g ℓ
  have hu : 0 < U := by linarith
  have h₃ : 5 < U ^ 3 :=
    lt_of_lt_of_le (by norm_num : (5 : ℝ) < 2 ^ 3) (pow_le_pow_left₀ (by norm_num) hU _)
  have hgap : 1 / U ^ 10 ≤ -P.cost.minEigenvalue := by
    have h := P.cost_gap hc
    rw [pow_mul'] at h
    exact le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀
      (by positivity) (pow_le_pow_right₀ (by norm_num) (P.denseBits_le g ℓ)) 10)) h
  obtain ⟨Y, hY, htr, hy, hmin⟩ := P.cost.exists_trace_minimizer
  refine ⟨Y, hY, ?_⟩
  rw [hmin, htr, mul_one, add_assoc, add_comm P.cost.minEigenvalue, ← lt_neg_iff_add_neg,
    pow_mul' _ 16]
  calc
    _ ≤ 1 / U ^ 16 + 2 * (1 / U ^ 16) * (2 * U ^ 3) := by
      gcongr
      exact P.sum_row_le g u hy
    _ ≤ 1 / U ^ 16 * (5 * U ^ 3) := by
      field_simp
      linarith
    _ < 1 / U ^ 10 := by field_simp; linarith
    _ ≤ _ := hgap

theorem primal_margin_small (hb : P.b ≠ 0) (ℓ : ℕ) :
    (𝔼 u : Draw g n m ℓ, if |sdpPrimalMargin (rowMap (P.sample g u)) P.rhs| ≤
      1 / 2 ^ (16 * P.inputBits g ℓ) then (1 : ℝ) else 0) ≤ 2 * (m : ℝ) * g.order n / 2 ^ ℓ := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    SymmetricGrid.primal_margin_small (P.respectsShifts g ℓ) P.rhs (P.tolerance_lt g ℓ)
      (P.primal_condition g hb)

theorem dual_margin_small (hc : ¬ P.cost.toMatrix.PosSemidef) (ℓ : ℕ) :
    (𝔼 u : Draw g n m ℓ, if |sdpDualMargin (rowMap (P.sample g u)) P.cost| ≤
      1 / 2 ^ (16 * P.inputBits g ℓ) then (1 : ℝ) else 0) ≤ 2 * (m : ℝ) * g.order n / 2 ^ ℓ := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    SymmetricGrid.dual_margin_small (P.respectsShifts g ℓ) P.cost
      ((P.tolerance_lt g ℓ).trans (by norm_num)) (P.dual_condition g hc)

open scoped Matrix.Norms.L2Operator in
theorem full_grid_data_bounds (ℓ : ℕ) :
    let B := (2 : ℝ) ^ (10 * P.inputBits .full ℓ)
    16 ≤ B ∧ (2 : ℝ) ^ n ≤ B ∧ (m : ℝ) ≤ B ∧ ((2 : ℝ) ^ ℓ) ^ m ≤ B ∧
    (∀ u : Draw .full n m ℓ, ∑ i, ‖(P.sample .full u i).toMatrix‖ ≤ B) ∧
    ‖P.rhs.ofLp‖ ≤ B ∧ (P.b ≠ 0 → B⁻¹ ≤ ‖P.rhs.ofLp‖) ∧
    (¬ P.cost.toMatrix.PosSemidef → P.cost.minEigenvalue ≤ -B⁻¹) := by
  let N := P.inputBits .full ℓ
  let U := (2 : ℝ) ^ N
  have hF : P.denseBits ≤ N := P.denseBits_le .full ℓ
  have hn : n ≤ N := (Nat.le_mul_of_pos_right n (NeZero.pos n)).trans (P.dimensions_le.1.trans hF)
  have hm : (m : ℝ) ≤ U := dim_bound (P.dimensions_le.2.trans hF)
  have hU : 2 ≤ U := P.two_le_scale .full ℓ
  have h₁ : 1 ≤ U := by linarith
  have h₁₀ : U ≤ U ^ 10 := le_self_pow₀ h₁ (by decide)
  have hd : (2 : ℝ) ^ P.denseBits ≤ U := pow_le_pow_right₀ (by norm_num) hF
  have hℓ : ℓ * m ≤ N := by
    unfold N
    rw [inputBits_full, mul_comm ℓ m]
    have ht : 0 < n * (n + 1) / 2 := by
      apply Nat.div_pos _ (by decide)
      have := NeZero.pos n
      nlinarith
    exact le_trans (Nat.mul_le_mul_right ℓ (Nat.le_mul_of_pos_right m ht)) (Nat.le_add_left _ _)
  intro B
  have hB : B = U ^ 10 := pow_mul' _ _ _
  rw [hB]
  refine ⟨?_, (pow_le_pow_right₀ (by norm_num) hn).trans h₁₀, hm.trans h₁₀, ?_, ?_,
    P.rhs_upper_bound.trans (hd.trans h₁₀), ?_, ?_⟩
  · exact (by norm_num : (16 : ℝ) ≤ 2 ^ 10).trans (pow_le_pow_left₀ (by norm_num) hU _)
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ (by norm_num) hℓ).trans h₁₀
  · intro u
    calc
      _ ≤ ∑ _i : Fin m, 2 * U ^ 2 := sum_le_sum fun i _ =>
        (Matrix.l2_opNorm_le_frobenius_norm _).trans (P.sample_norm_le .full u i)
      _ = m * (2 * U ^ 2) := by simp
      _ ≤ U * (U * U ^ 2) := by gcongr
      _ = U ^ 4 := by ring
      _ ≤ U ^ 10 := pow_le_pow_right₀ h₁ (by decide)
  · intro hb
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by positivity) (hd.trans h₁₀)).trans (P.rhs_sup_lower_bound hb)
  · intro hc
    have h := P.cost_gap hc
    rw [pow_mul'] at h
    rw [← neg_le_neg_iff, neg_neg, ← one_div]
    exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hd _)).trans h

end Optimlib.DenseSDP
