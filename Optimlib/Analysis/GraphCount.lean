module

public import Optimlib.Analysis.GramSum
public import Optimlib.Analysis.GraphCosets
public import Optimlib.Analysis.LatticeIndexSum

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Finset Matrix Real

variable {s a : ℕ} {D C : ℝ}

private noncomputable def gramWeight (M : Matrix (Fin a) (Fin s) ℝ) : ℝ :=
  (1 + Mᵀ * M).det ^ (-(((s : ℝ) + a - 1 / 2) / 2))

private theorem gramWeight_lower {q : ℝ} (hs : 1 ≤ s) (hD : 0 < D) (hq : 0 < q)
    (M : Matrix (Fin a) (Fin s) ℝ) (hM : q * √(1 + Mᵀ * M).det ≤ D) :
    1 ≤ gramWeight M * ((D / q) ^ (s + a) / √(D / q)) := by
  have hp : 0 < (1 + Mᵀ * M).det := zero_lt_one.trans_le (one_le_det_one_add_gram M)
  have h : √(1 + Mᵀ * M).det ≤ D / q := by rwa [le_div_iff₀ hq, mul_comm]
  have he : 0 ≤ ((s + a : ℕ) : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ ↑(s + a) := by exact_mod_cast hs.trans (Nat.le_add_right s a)
    linarith
  have hb := Real.rpow_le_rpow (sqrt_nonneg _) h he
  rw [Real.rpow_sub (div_pos hD hq), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, Nat.cast_add] at hb
  rw [gramWeight, Real.rpow_neg hp.le, le_inv_mul_iff₀ (by positivity), mul_one]
  rwa [show ((s : ℝ) + a - 1 / 2) / 2 = 1 / 2 * ((s : ℝ) + a - 1 / 2) by ring]

private theorem coset_weight_le {L : Submodule ℤ (Fin s → ℤ)}
    (hL : 0 < latticeIndex L)
    (T : Finset (Matrix (Fin a) (Fin s) ℝ)) (hT : ∀ M ∈ T, L ≤ graphDomain M)
    (h : ∀ (v : Fin a → Fin s → ℝ) (U : Finset (Matrix (Fin a) (Fin s) ℝ)),
      (∀ M ∈ U, ∀ i, ∃ z : Fin s → ℤ, M i = v i + integerPoint z) →
      (∑ M ∈ U, gramWeight M) ≤ C) :
    (∑ M ∈ T, gramWeight M) ≤ (latticeIndex L : ℝ) ^ a * C := by
  classical
  obtain ⟨S, hs, hcard, hmem, _⟩ := exists_graphDomain_row_cosets (Fin a) L
    (Nat.finite_of_card_ne_zero hL.ne')
  have : Nonempty S := Finset.nonempty_coe_sort.mpr (card_pos.mp (hs.symm ▸ hL))
  have ht (M) (hM : M ∈ T) := (hmem M).mp (hT M hM)
  choose! r z hz using ht
  rw [Fintype.card_fin, Nat.card_eq_fintype_card] at hcard
  rw [← Finset.sum_fiberwise T r, ← Nat.cast_pow, latticeIndex, ← hcard,
    ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun b _ => h (fun i => (b i).val) _ ?_
  intro M hM i
  obtain ⟨hMt, rfl⟩ := mem_filter.mp hM
  exact ⟨z M i, hz M hMt i⟩

private theorem graph_fiber_le {L : Submodule ℤ (Fin s → ℤ)} (hs : 1 ≤ s)
    (hD : 0 < D) (hL : 0 < latticeIndex L)
    (T : Finset (Matrix (Fin a) (Fin s) ℝ))
    (hT : ∀ M ∈ T, graphDomain M = L ∧ IsRational (graph M) ∧ height (graph M) ≤ D)
    (h : ∀ (v : Fin a → Fin s → ℝ) (U : Finset (Matrix (Fin a) (Fin s) ℝ)),
      (∀ M ∈ U, ∀ i, ∃ z : Fin s → ℤ, M i = v i + integerPoint z) →
      (∑ M ∈ U, gramWeight M) ≤ C) :
    (T.card : ℝ) ≤ C * D ^ (s + a) / √D *
      (√(latticeIndex L : ℝ) / (latticeIndex L : ℝ) ^ s) := by
  let q : ℝ := latticeIndex L
  have hq : 0 < q := Nat.cast_pos.mpr hL
  have hsum := coset_weight_le hL T (fun M hM => (hT M hM).1.ge) h
  calc
    _ = ∑ _ ∈ T, (1 : ℝ) := by simp
    _ ≤ ∑ M ∈ T, gramWeight M * ((D / q) ^ (s + a) / √(D / q)) := by
      refine sum_le_sum fun M hM => gramWeight_lower hs hD hq M ?_
      obtain ⟨he, hr, he'⟩ := hT M hM
      rwa [height_graph _ hr, he] at he'
    _ ≤ q ^ a * C * ((D / q) ^ (s + a) / √(D / q)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by
      change _ = _ * (√q / q ^ s)
      rw [Real.sqrt_div hD.le, div_pow, pow_add q]
      field_simp

theorem exists_graph_count_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (s a : ℕ), 1 ≤ s → ∀ D : ℝ, 1 ≤ D →
      ∀ T : Finset (Matrix (Fin a) (Fin s) ℝ),
        (∀ M ∈ T, IsRational (graph M) ∧ height (graph M) ≤ D) →
        (T.card : ℝ) ≤ C * D ^ (s + a) := by
  classical
  obtain ⟨A, hA, hrow⟩ := exists_gram_bound
  obtain ⟨B, hB, hindex⟩ := exists_index_sum_bound
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro s a hs D hD T hT
  have hd := zero_lt_one.trans_le hD
  let U := T.image graphDomain
  have hU : ∀ L ∈ U, 0 < latticeIndex L ∧ (latticeIndex L : ℝ) ≤ D := by
    intro L hL
    obtain ⟨M, hM, rfl⟩ := mem_image.mp hL
    obtain ⟨hr, he⟩ := hT M hM
    have := finite_graphDomain_quotient M hr
    rw [height_graph _ hr] at he
    exact ⟨Nat.card_pos, (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_sqrt.mpr (one_le_det_one_add_gram M))).trans he⟩
  calc
    _ ≤ A * D ^ (s + a) / √D * ∑ L ∈ U, √(latticeIndex L : ℝ) / (latticeIndex L : ℝ) ^ s := by
      rw [Finset.card_eq_sum_card_fiberwise (f := graphDomain) (t := U)
        (fun _ hM => mem_image_of_mem _ hM), Nat.cast_sum, Finset.mul_sum]
      refine sum_le_sum fun L hL => graph_fiber_le hs hd (hU L hL).1 _ ?_ (hrow s a)
      intro M hM
      exact ⟨(mem_filter.mp hM).2, hT _ (mem_filter.mp hM).1⟩
    _ ≤ A * D ^ (s + a) / √D * (B * √D) :=
      mul_le_mul_of_nonneg_left (hindex s hs D hd.le U hU) (by positivity)
    _ = _ := by field_simp

end Optimlib.RationalSubspace
