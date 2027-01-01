module

public import Optimlib.Analysis.WeightedTail

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace Optimlib

variable {Ω : Type*}

section

variable [Fintype Ω]

open scoped Classical in
noncomputable def conditionalWeight (E : Finset Ω) (u : Ω) : ℝ :=
  if u ∈ E then (E.dens : ℝ)⁻¹ else 0

theorem conditionalWeight_nonneg (E : Finset Ω) (u : Ω) : 0 ≤ conditionalWeight E u := by
  unfold conditionalWeight
  split <;> positivity

theorem expect_conditionalWeight_mul {E : Finset Ω} (hE : E.Nonempty) (f : Ω → ℝ) :
    (𝔼 u, conditionalWeight E u * f u) = 𝔼 u ∈ E, f u := by
  classical
  simp only [conditionalWeight, ite_mul, zero_mul]
  rw [Fintype.expect_ite_mem, NNRat.smul_def, ← mul_expect,
    mul_inv_cancel_left₀ (NNRat.cast_ne_zero.mpr hE.dens_ne_zero)]

theorem expect_conditionalWeight {E : Finset Ω} (hE : E.Nonempty) :
    (𝔼 u, conditionalWeight E u) = 1 := by
  simpa only [mul_one, expect_const hE] using expect_conditionalWeight_mul hE (fun _ => 1)

theorem expect_conditionalWeight_sq {E : Finset Ω} (hE : E.Nonempty) :
    (𝔼 u, conditionalWeight E u ^ 2) = (E.dens : ℝ)⁻¹ := by
  simp only [sq, expect_conditionalWeight_mul hE]
  exact (expect_congr rfl fun u hu => ite_eq_left hu).trans (expect_const hE _)

theorem conditional_tail_moment_le (τ : Ω → ℕ) (E : Finset Ω) (bad : Ω → Prop)
    [DecidablePred bad] {S D r : ℕ} {H : ℝ}
    (hH : 0 < H) (hp : (H ^ 4)⁻¹ ≤ (E.dens : ℝ))
    (hb : (𝔼 u, if bad u then (1 : ℝ) else 0) ≤ (H ^ 8)⁻¹)
    (hfast : ∀ u, ¬ bad u → τ u ≤ S) (hmax : ∀ u, τ u ≤ S * D)
    (hD : (D : ℝ) ^ r ≤ H) :
    (𝔼 u ∈ E, if S < τ u then (1 : ℝ) else 0) ≤ (H ^ 2)⁻¹ ∧
    (𝔼 u ∈ E, (τ u : ℝ) ^ r) ≤ (1 + H⁻¹) * (S : ℝ) ^ r := by
  have hE : E.Nonempty := dens_pos.mp (NNRat.cast_pos.mp (lt_of_lt_of_le (by positivity) hp))
  have := hE.to_type
  have h₂ := (expect_conditionalWeight_sq hE).le.trans (inv_le_of_inv_le₀ (by positivity) hp)
  rw [← expect_conditionalWeight_mul hE, ← expect_conditionalWeight_mul hE (fun u => (τ u : ℝ) ^ r)]
  simpa only [mul_ite, mul_one, mul_zero] using weighted_tail_moment_le τ (conditionalWeight E)
    bad hH (conditionalWeight_nonneg E) (expect_conditionalWeight hE) h₂ hb hfast hmax hD

end

variable {ι : Type*} [Fintype ι]

open scoped Classical in
noncomputable def fixedBits (e : Ω ≃ (ι → Bool)) (s : Finset ι) (b : ι → Bool) : Finset Ω :=
  (Fintype.piFinset fun i => if i ∈ s then {b i} else univ).map e.symm.toEmbedding

@[simp] theorem mem_fixedBits {e : Ω ≃ (ι → Bool)} {s : Finset ι} {b : ι → Bool} {u : Ω} :
    u ∈ fixedBits e s b ↔ ∀ i ∈ s, e u i = b i := by
  classical
  rw [fixedBits, mem_map_equiv, Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ s <;> simp [hi]

theorem fixedBits_nonempty (e : Ω ≃ (ι → Bool)) (s : Finset ι) (b : ι → Bool) :
    (fixedBits e s b).Nonempty :=
  ⟨e.symm b, mem_fixedBits.mpr fun i _ => by simp⟩

variable [Fintype Ω]

theorem dens_fixedBits (e : Ω ≃ (ι → Bool)) (s : Finset ι) (b : ι → Bool) :
    ((fixedBits e s b).dens : ℝ) = 1 / 2 ^ s.card := by
  classical
  rw [fixedBits, dens_map_equiv, dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    Fintype.card_piFinset, Fintype.card_fun, Fintype.card_bool,
    div_eq_div_iff (by positivity) (by positivity), one_mul]
  norm_cast
  have hs : (∏ i, if i ∈ s then 2 else 1 : ℕ) = 2 ^ s.card := by
    rw [prod_ite_mem univ s (fun _ => 2), univ_inter, prod_const]
  rw [← hs, ← prod_mul_distrib, ← card_univ, ← prod_const]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> simp [hi]

theorem fixedBits_tail_moment_le (τ : Ω → ℕ) (e : Ω ≃ (ι → Bool)) (s : Finset ι)
    (b : ι → Bool) (bad : Ω → Prop) [DecidablePred bad] {S D r : ℕ} {H : ℝ}
    (hH : 0 < H) (hbits : (2 : ℝ) ^ s.card ≤ H ^ 4)
    (hb : (𝔼 u, if bad u then (1 : ℝ) else 0) ≤ (H ^ 8)⁻¹)
    (hfast : ∀ u, ¬ bad u → τ u ≤ S) (hmax : ∀ u, τ u ≤ S * D)
    (hD : (D : ℝ) ^ r ≤ H) :
    (𝔼 u ∈ fixedBits e s b, if S < τ u then (1 : ℝ) else 0) ≤ (H ^ 2)⁻¹ ∧
    (𝔼 u ∈ fixedBits e s b, (τ u : ℝ) ^ r) ≤ (1 + H⁻¹) * (S : ℝ) ^ r := by
  refine conditional_tail_moment_le τ _ bad hH ?_ hb hfast hmax hD
  rw [dens_fixedBits, one_div]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hbits

end Optimlib
