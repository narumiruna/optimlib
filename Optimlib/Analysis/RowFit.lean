module

public import Optimlib.Analysis.RowInduction
public import Optimlib.Analysis.RowMesh
public import Optimlib.Analysis.RowResolution
import Optimlib.Analysis.RowDistinct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.AuxiliaryRows

open Finset Real
open scoped Classical BigOperators

variable {Ω Θ : Type} [Fintype Ω] [Nonempty Ω] {M L J K m : ℕ} [NeZero M]
  {p ρ : ℕ → ℝ} {d : ℕ → ℕ} {F : ℕ → Θ → Fin M → Ω → ℝ} {η W : ℝ}

def Fresh (p ρ : ℕ → ℝ) (L : ℕ) (F : ℕ → Θ → Fin M → Ω → ℝ) (θ : Θ) : Prop :=
  ∀ j h, h ∈ Icc 1 L → (𝔼 x, if |F L θ j x| ≤ 4 * ρ h then (1 : ℝ) else 0) ≤ p h

def Fits (p ρ : ℕ → ℝ) (L : ℕ) (F : ℕ → Θ → Fin M → Ω → ℝ) (x : Fin M → Ω) : Prop :=
  ∃ θ, Fresh p ρ L F θ ∧ ∀ j, |F L θ j (x j)| ≤ ρ L

omit [Nonempty Ω] [NeZero M] in
private theorem expect_fst (J : ℕ) (f : (Fin M → Ω) → ℝ) :
    (𝔼 x, f x) = 𝔼 y : Fin M → Ω × Fin (J + 1), f (fun a => (y a).1) := by
  have he := Fintype.expect_equiv (Equiv.arrowProdEquivProdArrow (Fin M)
    (fun _ => Ω) (fun _ => Fin (J + 1))) (fun y => f (fun a => (y a).1))
    (fun x => f x.1) (fun _ => rfl)
  rw [he, ← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]

theorem Fresh.failure_le {θ : Θ} (hf : Fresh p ρ L F θ) (hJ : 0 < J)
    (hρ : ∀ h ∈ Icc 1 L, 0 < ρ h) (h : ℕ) (hh : h ∈ Icc 1 L) :
    (mesh M L J η ρ F).failure L h θ ≤ p h := by
  rw [RowTest.failure, sub_le_comm]
  refine le_trans (b := 𝔼 j, 𝔼 x, 𝔼 _ : Fin (J + 1),
    ((1 : ℝ) - if |F L θ j x| ≤ 4 * ρ h then 1 else 0)) ?_ ?_
  · apply le_expect univ_nonempty
    intro j _
    simp only [Fintype.expect_const, expect_sub_distrib]
    exact sub_le_sub_left (hf j h hh) 1
  · rw [← univ_product_univ, ← univ_product_univ, expect_product]
    refine expect_le_expect fun j _ => ?_
    rw [expect_product]
    refine expect_le_expect fun x _ => expect_le_expect fun u _ => ?_
    split
    · split <;> simp
    · rename_i hx
      have ht := mul_le_mul_of_nonneg_right (threshold_bounds hJ u).2 (hρ h hh).le
      have hl : (mesh M L J η ρ F).lower L h θ (j, x, u) := by
        simp only [mesh, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero]
        linarith only [ht, hρ h hh, hx]
      rw [ite_eq_left hl, sub_zero]

private theorem fit_to_mesh (hJ : 0 < J) (hL : 1 ≤ L) (hρ : ∀ h ∈ Icc 1 L, 0 < ρ h) :
    (𝔼 x, if Fits p ρ L F x then (1 : ℝ) else 0) ≤
      exp M * 𝔼 y : Fin M → Fin M × Ω × Fin (J+1),
        if ∃ θ, (∀ h ∈ Icc 1 L, (mesh M L J η ρ F).failure L h θ ≤ p h) ∧
          ∀ a, (mesh M L J η ρ F).upper L L θ (y a) then (1 : ℝ) else 0 := by
  rw [expect_fst J (fun x => if Fits p ρ L F x then (1 : ℝ) else 0)]
  refine le_trans ?_ (distinct_sample_le (fun θ j z => (mesh M L J η ρ F).upper L L θ (j, z))
    (fun θ => ∀ h ∈ Icc 1 L, (mesh M L J η ρ F).failure L h θ ≤ p h))
  apply expect_le_expect
  intro x _
  split
  · rename_i hx
    obtain ⟨θ, hf, hθ⟩ := hx
    refine (ite_eq_left ⟨θ, hf.failure_le hJ hρ, fun j => ?_⟩).ge
    right
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    exact (hθ j).trans (le_mul_of_one_le_left (hρ _ (mem_Icc.mpr ⟨hL, le_rfl⟩)).le
      (one_le_two.trans (threshold_bounds hJ (x j).2).1))
  · split <;> simp

omit [NeZero M] in
private theorem overhead_le (hL : 1 ≤ L) (M K : ℕ) :
    exp M * (exp (18 * M * L) * RowTest.overhead M K ^ L) ≤ (K : ℝ) ^ L * exp (38 * M * L) := by
  have h2 : (2 : ℝ) ^ M ≤ exp M := by
    have he : (2 : ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    simpa only [← exp_natCast_mul, mul_one] using pow_le_pow_left₀ (by norm_num) he M
  unfold RowTest.overhead
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  calc
    _ ≤ exp M * (exp (18 * M * L) * (exp M * exp (18 * M) * K) ^ L) := by gcongr
    _ = (K : ℝ) ^ L * exp ((M : ℝ) + 37 * M * L) := by
      rw [mul_pow, mul_pow, ← exp_mul_natCast, ← exp_mul_natCast,
        show (M : ℝ) + 37 * M * L = M + (18 * M * L + (M * L + 18 * M * L)) by ring,
        exp_add, exp_add (18 * _ * _), exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact exp_monotone (by linarith only [le_mul_of_one_le_right (Nat.cast_nonneg M) hL'])

/-- Tang and Lim, arXiv:2612.27844, Lemma 14, (113)–(121). -/
theorem fit_le_of_cover (hW : 2 ≤ W) (hm : 1 ≤ m) (hL : 1 ≤ L) (hL' : (L : ℝ) ≤ W ^ m)
    (hK : 1 ≤ K) (hp : Schedule L p) (hmin : (W ^ m)⁻¹ ≤ p L)
    (hρ : ∀ h ∈ Icc 1 L, 0 < ρ h) (hmono : AntitoneOn ρ (Set.Icc 1 L))
    (hF : ∀ i ∈ Icc 2 L, ∀ θ j x, |F i θ j x - F (i - 1) θ j x| ≤ (W ^ (4 * m))⁻¹ * ρ (i - 1))
    (hc : (mesh M L ⌈1 / p L⌉₊ (W ^ (4 * m))⁻¹ ρ F).Covers M L K p d) :
    (𝔼 x, if Fits p ρ L F x then (1 : ℝ) else 0) ≤
      K ^ L * exp (38 * M * L) * ∏ i ∈ Icc 1 L, (p i / p (i-1)) ^ (M - d i) := by
  obtain ⟨hJ, -, hsep, -, hprob⟩ := resolution_bounds hW hm hL hL' hp hmin
  have hW' : 0 < W := by linarith only [hW]
  have hr := mesh_valid hJ (by positivity) hsep hprob hρ hmono hF
  refine (fit_to_mesh (η := (W ^ (4 * m))⁻¹) hJ hL hρ).trans ?_
  refine (mul_le_mul_of_nonneg_left (RowTest.fit_le (NeZero.pos M) hK hp hr hc
    (Fintype.card_fin M)) (exp_pos _).le).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right (overhead_le hL M K)
  apply prod_nonneg
  intro j hj
  have hz := hp.pos j hj
  have hprev : 0 < p (j - 1) := by
    by_cases hj' : j = 1
    · simp [hj', hp.zero]
    have := mem_Icc.mp hj
    exact hp.pos _ (mem_Icc.mpr (by omega))
  positivity

end Optimlib.AuxiliaryRows
