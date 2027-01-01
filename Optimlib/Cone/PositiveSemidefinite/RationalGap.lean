module

public import Optimlib.Cone.PositiveSemidefinite.MinEigenvalue
public import Mathlib.Data.Nat.Size
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.SymmetricMatrix

open Polynomial Finset

variable {n : ℕ}

private theorem root_gap {p : ℝ[X]} {m : ℕ} (hp : p ≠ 0)
    (hc : ∀ k, ∃ z : ℤ, p.coeff k = z ∧ |z| ≤ 2 ^ m)
    {x : ℝ} (hx : x ≠ 0) (hr : p.IsRoot x) : |x|⁻¹ ≤ 2 ^ (m + 1) := by
  let := invertibleOfNonzero hx
  have hr' : p.reverse.IsRoot x⁻¹ := by
    simpa only [IsRoot, invOf_eq_inv, eval₂_id] using
      (eval₂_reverse_eq_zero_iff (RingHom.id ℝ) x p).mpr (by rwa [eval₂_id])
  have hp' := mt reverse_eq_zero.mp hp
  have hb : ∀ i < p.reverse.natDegree, ‖p.reverse.coeff i‖₊ ≤ (2 : NNReal) ^ m := by
    intro i _
    obtain ⟨z, hz, h⟩ := hc (revAt p.natDegree i)
    rw [coeff_reverse, hz, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    push_cast
    exact_mod_cast h
  have hl : 1 ≤ ‖p.reverse.leadingCoeff‖₊ := by
    obtain ⟨z, hz, _⟩ := hc (revAt p.natDegree p.reverse.natDegree)
    have he : p.reverse.leadingCoeff = z := by rw [leadingCoeff, coeff_reverse, hz]
    have hz' : z ≠ 0 := by
      intro h
      exact (leadingCoeff_ne_zero.mpr hp') (by simp [he, h])
    rw [he, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
    exact_mod_cast Int.one_le_abs hz'
  have h := (IsRoot.norm_lt_cauchyBound hp' hr').le.trans
    ((cauchyBound_le hb).trans (add_le_add_left (div_le_self (by positivity) hl) 1))
  rw [← NNReal.coe_le_coe, coe_nnNorm, norm_inv, Real.norm_eq_abs] at h
  push_cast at h
  rw [pow_succ]
  linarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := m)]

private theorem coeff_prod_linear_bound (a b : Fin n → ℤ) (r : Fin n → ℕ)
    (h : ∀ i, |a i| + |b i| ≤ 2 ^ r i) (s : Finset (Fin n)) (k : ℕ) :
    |(∏ i ∈ s, (C (a i) * Polynomial.X - C (b i))).coeff k| ≤ 2 ^ (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp [coeff_one]
  | @insert i s hi ih =>
    let p := ∏ j ∈ s, (C (a j) * Polynomial.X - C (b j))
    have hX : |(Polynomial.X * p).coeff k| ≤ 2 ^ (∑ j ∈ s, r j) := by
      cases k with
      | zero => rw [coeff_X_mul_zero, abs_zero]; positivity
      | succ k => rw [coeff_X_mul]; exact ih k
    rw [prod_insert hi, sum_insert hi, pow_add, sub_mul, mul_assoc, coeff_sub,
      coeff_C_mul, coeff_C_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) (by positivity))
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hX (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (ih k) (abs_nonneg _))

private theorem coeff_det_linear_bound (a b : Matrix (Fin n) (Fin n) ℤ) (r : Fin n → ℕ)
    (h : ∀ i j, |a i j| + |b i j| ≤ 2 ^ r j) (k : ℕ) :
    |(Matrix.of fun i j => C (a i j) * Polynomial.X - C (b i j)).det.coeff k| ≤
      2 ^ (n * n + ∑ j, r j) := by
  rw [Matrix.det_apply', finsetSum_coeff]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (2 ^ (∑ j, r j)) ?_).trans ?_
  · intro σ _
    have hσ := coeff_prod_linear_bound (fun j => a (σ j) j) (fun j => b (σ j) j)
      r (fun j => h (σ j) j) univ k
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
      simpa [hs] using hσ
  · rw [card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ht := n.factorial_le_pow.trans (Nat.pow_le_pow_left n.lt_two_pow_self.le n)
    rw [← pow_mul] at ht
    exact_mod_cast ht

private theorem clear_column (v : Fin n → ℚ) :
    ∃ (d : ℕ) (b : Fin n → ℤ), 0 < d ∧ ∀ i,
      (b i : ℝ) = d * (v i : ℝ) ∧
      (d : ℤ) + |b i| ≤ 2 ^ (∑ j, (1 + (v j).num.natAbs.size + (v j).den.size)) := by
  let d := ∏ j, (v j).den
  have hd : 0 < d := prod_pos fun j _ => (v j).den_pos
  have hdv : ∀ i, (v i).den ∣ d := fun i => dvd_prod_of_mem (fun j => (v j).den) (mem_univ i)
  choose k hk using hdv
  refine ⟨d, fun i => (v i).num * k i, hd, fun i => ⟨?_, ?_⟩⟩
  · rw [hk i, Rat.cast_def]
    push_cast
    have hi : (0 : ℝ) < (v i).den := by exact_mod_cast (v i).den_pos
    field_simp
  · have hk' : k i ≤ d := by rw [hk i]; exact Nat.le_mul_of_pos_left _ (v i).den_pos
    have hnum : (v i).num.natAbs + 1 ≤ 2 ^ (∑ j, (1 + (v j).num.natAbs.size)) := by
      refine (Nat.succ_le_of_lt (Nat.lt_size_self _)).trans ?_
      apply Nat.pow_le_pow_right (by decide)
      exact (Nat.le_add_left _ 1).trans (single_le_sum (f := fun j => 1 + (v j).num.natAbs.size)
        (fun _ _ => Nat.zero_le _) (mem_univ i))
    have hden : d ≤ 2 ^ (∑ j, (v j).den.size) := by
      rw [← prod_pow_eq_pow_sum]
      exact prod_le_prod fun _ _ => (Nat.lt_size_self _).le
    rw [sum_add_distrib, pow_add, abs_mul, abs_of_nonneg (Int.natCast_nonneg _),
      ← Int.natCast_natAbs]
    have hh := Nat.mul_le_mul hnum hden
    rw [add_mul, one_mul, add_comm] at hh
    exact_mod_cast (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk') d).trans hh

private theorem scaled_charpoly (X : SymmetricMatrix (Fin n)) (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, X.toMatrix i j = (A i j : ℝ)) :
    ∃ D : ℝ[X], D ≠ 0 ∧ ∀ k, ∃ z : ℤ, (D * X.toMatrix.charpoly).coeff k = z ∧
      |z| ≤ 2 ^ (n * n + ∑ i, ∑ j, (1 + (A i j).num.natAbs.size + (A i j).den.size)) := by
  choose d b hd hb using fun j => clear_column (fun i => A i j)
  let a : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal fun j => d j
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => b j i
  let r := fun j => ∑ i, (1 + (A i j).num.natAbs.size + (A i j).den.size)
  let M := Matrix.of fun i j => C (a i j) * Polynomial.X - C (B i j)
  let D := fun j => C (d j : ℝ)
  have hm : (mapRingHom (Int.castRingHom ℝ)) M.det = (∏ j, D j) * X.toMatrix.charpoly := by
    rw [RingHom.map_det, Matrix.charpoly, ← Matrix.det_mul_row]
    congr 1
    ext i j : 1
    change Polynomial.map (Int.castRingHom ℝ) (C (a i j) * Polynomial.X - C (b j i)) =
      D j * X.toMatrix.charmatrix i j
    rw [Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, map_C, Matrix.charmatrix_apply,
      hA, mul_sub, ← map_mul, ← (hb j i).1]
    by_cases h : i = j <;> simp [a, D, h]
  have hbound : ∀ i j, |a i j| + |B i j| ≤ 2 ^ r j := by
    intro i j
    refine le_trans (add_le_add_left ?_ _) (hb j i).2
    by_cases h : i = j <;> simp [a, h]
  refine ⟨∏ j, D j, prod_ne_zero_iff.mpr fun j _ => C_ne_zero.mpr ?_, fun k => ?_⟩
  · exact_mod_cast (hd j).ne'
  · refine ⟨M.det.coeff k, ?_, ?_⟩
    · rw [← hm]
      exact coeff_map (Int.castRingHom ℝ) k
    · rw [sum_comm]
      exact coeff_det_linear_bound a B r hbound k

theorem minEigenvalue_gap_of_rational [NeZero n] (X : SymmetricMatrix (Fin n))
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, X.toMatrix i j = (A i j : ℝ))
    (hneg : ¬ X.toMatrix.PosSemidef) :
    (1 : ℝ) / 2 ^ (10 * (∑ i, ∑ j, (1 + (A i j).num.natAbs.size + (A i j).den.size))) ≤
      -X.minEigenvalue := by
  have hx : X.minEigenvalue < 0 := lt_of_not_ge (mt X.minEigenvalue_nonneg_iff.mp hneg)
  have hr : X.toMatrix.charpoly.IsRoot X.minEigenvalue := by
    obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty X.isHermitian.eigenvalues
    rw [IsRoot, X.isHermitian.charpoly_eq, eval_prod, minEigenvalue, hi]
    exact prod_eq_zero (mem_univ i) (by simp)
  obtain ⟨D, hD, hc⟩ := scaled_charpoly X A hA
  have h := root_gap (mul_ne_zero hD X.toMatrix.charpoly_monic.ne_zero) hc hx.ne
    (by rw [IsRoot, eval_mul, hr.eq_zero, mul_zero])
  rw [abs_of_neg hx] at h
  rw [one_div, inv_le_comm₀ (by positivity) (neg_pos.mpr hx)]
  refine h.trans (pow_le_pow_right₀ (by norm_num) ?_)
  have hbits : n * n ≤ ∑ i, ∑ j, (1 + (A i j).num.natAbs.size + (A i j).den.size) := by
    calc
      _ = ∑ _i : Fin n, ∑ _j : Fin n, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ => by omega
  have hn := Nat.mul_pos (NeZero.pos n) (NeZero.pos n)
  omega

end Optimlib.SymmetricMatrix
