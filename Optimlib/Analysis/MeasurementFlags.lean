module

public import Optimlib.Analysis.ProjectedDeterminant
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.SharedMeasurements

open Module Finset Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {Ω : Type*}

local notation "V" => EuclideanSpace ℝ (Fin n)

private theorem enough_rows (hn : 2 ≤ n) {k : ℕ} (hk : k ≤ n ^ 3) :
    2 * k * n ≤ n ^ 5 := by
  exact (Nat.mul_le_mul_right n (Nat.mul_le_mul hn hk)).trans_eq (by ring)

theorem exists_recovery (hn : 2 ≤ n) {J : Ω → Type*} [∀ w, Fintype (J w)]
    (S : Finset Ω) (U : ∀ w, J w → Submodule ℝ V)
    (hsize : ∀ w ∈ S, Fintype.card (J w) ≤ n ^ 3) :
    ∃ (G : Grid n (n ^ 5)) (T : Finset Ω), T ⊆ S ∧ S.card ≤ 2 * T.card ∧
      ∀ w ∈ T, ∀ j, Valid G (U w j) ∧ ∀ z₀ z : V,
        ∃ z' : V, z' - z₀ ∈ U w j ∧ observe G (U w j) z' = observe G (U w j) z ∧
          (∀ x, x - z₀ ∈ U w j → observe G (U w j) x = observe G (U w j) z → x = z') ∧
          ‖z' - z‖ ≤ (n : ℝ) ^ 10 * Metric.infDist z {x | x - z₀ ∈ U w j} := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨G, T, hT, ht, hg⟩ := exists_shared (H := n ^ 5) S U
    (fun w hw => enough_rows hn (hsize w hw))
  refine ⟨G, T, hT, ht, fun w hw j => ⟨hg w hw j, ?_⟩⟩
  intro z₀ z
  obtain ⟨z', hm, he, hu, hl⟩ := (hg w hw j).reconstruct z₀ z
  refine ⟨z', hm, he, hu, hl.trans (mul_le_mul_of_nonneg_right ?_ Metric.infDist_nonneg)⟩
  push_cast
  have h₁ : (1 : ℝ) ≤ (n : ℝ) ^ 8 := one_le_pow₀ (by linarith)
  have h₂ : (3 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  linarith only [h₁, mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (n : ℝ) ^ 8 by positivity)]

private theorem normalized_unit (hn : 2 ≤ n) {G : Grid n (n ^ 5)}
    (hg : Valid G (Submodule.span ℝ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)))) :
    IsUnit (normalized G) ∧ ((n : ℝ) ^ (8 * n))⁻¹ ≤ |(normalized G).det| := by
  have hdet := hg.projected_det hn le_rfl (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal
  have he : projected (normalized G) le_rfl (EuclideanSpace.basisFun (Fin n) ℝ) =
      normalized G := by
    ext i k
    simp [projected, EuclideanSpace.basisFun_apply, ite_mul]
  rw [he] at hdet
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (abs_pos.mp (lt_of_lt_of_le (by positivity) hdet))), hdet⟩

theorem flag_budget {L m : ℕ} (hn : 400 ≤ n) (hm : 1 ≤ m) (hm' : m ≤ n ^ 2)
    (hL : (L : ℝ) ≤ 150 * Real.log m) : L * (n + 1) + 1 ≤ n ^ 3 := by
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog := Real.log_le_log hm₀ (by exact_mod_cast hm' : (m : ℝ) ≤ (n : ℝ) ^ 2)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have hLn : L ≤ 300 * n := by
    exact_mod_cast (show (L : ℝ) ≤ 300 * n by
      linarith only [hL, hlog, Real.log_le_self (Nat.cast_nonneg n)])
  refine (Nat.add_le_add_right (Nat.mul_le_mul_right _ hLn) 1).trans ?_
  nlinarith only [hn, Nat.mul_le_mul_right (n ^ 2) hn, Nat.mul_le_mul_right n hn]

theorem exists_flags {κ : Type*} [Fintype κ] (hn : 2 ≤ n)
    (S : Finset Ω) (b : Ω → κ → OrthonormalBasis (Fin n) ℝ V)
    (hsize : Fintype.card κ * (n + 1) + 1 ≤ n ^ 3) :
    ∃ (M : Matrix (Fin n) (Fin n) ℝ) (T : Finset Ω), IsUnit M ∧ ‖M‖ ≤ (n : ℝ) ^ 2 ∧
      ((n : ℝ) ^ (8 * n))⁻¹ ≤ |M.det| ∧ T ⊆ S ∧ S.card ≤ 2 * T.card ∧
      ∀ w ∈ T, ∀ k (j : ℕ) (hj : j ≤ n),
        ((n : ℝ) ^ (8 * j))⁻¹ ≤ |(projected M hj (b w k ∘ Fin.castLE hj)).det| := by
  have : NeZero n := ⟨by omega⟩
  rcases S.eq_empty_or_nonempty with rfl | hs
  · have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    refine ⟨1, ∅, isUnit_one, ?_, ?_, by simp⟩
    · rw [norm_one]
      exact one_le_pow₀ hn₁
    rw [det_one, abs_one]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hn₁)
  let U (w : Ω) (i : Option (κ × Fin (n+1))) : Submodule ℝ V := match i with
    | none => Submodule.span ℝ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ))
    | some (k, j) => Submodule.span ℝ (Set.range (b w k ∘ Fin.castLE (Nat.le_of_lt_succ j.isLt)))
  obtain ⟨G, T, hT, ht, hg⟩ := exists_shared (H := n ^ 5) S U (fun w _ => enough_rows hn
    (by simpa only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] using hsize))
  have ht' := card_pos.mp (show 0 < T.card by have := card_pos.mpr hs; omega)
  obtain ⟨a, ha⟩ := ht'
  obtain ⟨hu, hd⟩ := normalized_unit hn (hg a ha none)
  refine ⟨normalized G, T, hu, norm_normalized hn G, hd, hT, ht, ?_⟩
  intro w hw k j hj
  exact Valid.projected_det hn hj ((b w k).orthonormal.comp _ (Fin.castLE_injective hj))
    (hg w hw (some (k, ⟨j, Nat.lt_succ_of_le hj⟩)))

end Optimlib.SharedMeasurements
