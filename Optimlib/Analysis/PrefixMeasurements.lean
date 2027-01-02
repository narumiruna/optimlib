module

public import Optimlib.Analysis.AffineMeasurements
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.SharedMeasurements

open Module Finset

variable {n H : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin n)

abbrev Grid (n H : ℕ) := Fin n → Fin n → Fin H

def pick (U : Submodule ℝ V) : Fin (finrank ℝ U) → Fin n :=
  Fin.castLE (U.finrank_le.trans_eq finrank_euclideanSpace_fin)

def row (a : Fin n → Fin H) : V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (∑ j, (a j : ℝ) • (EuclideanSpace.proj j).toLinearMap)

theorem row_apply (a : Fin n → Fin H) (x : V) :
    row a x = ∑ j, (a j : ℝ) * x j := by
  simp [row]

def observe (G : Grid n H) (U : Submodule ℝ V) : V →L[ℝ] (Fin (finrank ℝ U) → ℝ) :=
  ContinuousLinearMap.pi fun i => row (G (pick U i))

theorem norm_observe_le (G : Grid n H) (U : Submodule ℝ V) :
    ‖observe G U‖ ≤ (n : ℝ) * H := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  change ‖row (G (pick U i)) x‖ ≤ _
  rw [row_apply, mul_assoc]
  refine (norm_sum_le _ _).trans ?_
  have h (j : Fin n) : ‖(G (pick U i) j : ℝ) * x j‖ ≤ H * ‖x‖ := by
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (Nat.cast_le.mpr (Fin.isLt _).le) (PiLp.norm_apply_le _ _) (norm_nonneg _)
      (Nat.cast_nonneg _)
  simpa using sum_le_sum (s := univ) fun j _ => h j

def Valid (G : Grid n H) (U : Submodule ℝ V) : Prop :=
  ∃ A : U ≃L[ℝ] (Fin (finrank ℝ U) → ℝ), (∀ x : U, A x = observe G U x) ∧
    ‖(A.symm : (Fin (finrank ℝ U) → ℝ) →L[ℝ] U)‖ ≤ 2 * (n : ℝ) ^ 2

def HasColumn (G : Grid n H) (U : Submodule ℝ V) (i : Fin (finrank ℝ U)) : Prop :=
  ∃ x : U, observe G U x = Pi.single i 1 ∧ ‖x‖ ≤ 2 * (n : ℝ)

theorem valid_of_columns {G : Grid n H} {U : Submodule ℝ V}
    (h : ∀ i, HasColumn G U i) : Valid G U := by
  choose v hv he using h
  let f := ((observe G U).comp U.subtypeL).toLinearMap
  let r := fun y : Fin (finrank ℝ U) → ℝ => ∑ i, y i • v i
  have hr (y) : f (r y) = y := by
    have ht (i) : f (v i) = Pi.single i 1 := hv i
    unfold r
    rw [map_sum]
    ext j
    simp [map_smul, ht, Finset.sum_apply, Pi.single_apply]
  have hs : Function.Surjective f := fun y => ⟨r y, hr y⟩
  have hi : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mpr hs
  let A := (LinearEquiv.ofBijective f ⟨hi, hs⟩).toContinuousLinearEquiv
  refine ⟨A, fun _ => rfl, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_⟩
  change ‖A.symm y‖ ≤ _
  have hy : A.symm y = r y := A.injective ((A.apply_symm_apply y).trans (hr y).symm)
  rw [hy]
  calc
    _ ≤ ∑ i, ‖y i • v i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (finrank ℝ U), ‖y‖ * (2 * (n : ℝ)) := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm _ _) (he i) (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hle : (finrank ℝ U : ℝ) ≤ n :=
        Nat.cast_le.mpr (U.finrank_le.trans_eq finrank_euclideanSpace_fin)
      refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq ?_
      ring

theorem Valid.reconstruct {G : Grid n H} {U : Submodule ℝ V} (h : Valid G U)
    (z₀ z : V) :
    ∃ z' : V, z' - z₀ ∈ U ∧ observe G U z' = observe G U z ∧
      (∀ x, x - z₀ ∈ U → observe G U x = observe G U z → x = z') ∧
      ‖z' - z‖ ≤ (1 + 2 * (n : ℝ) ^ 3 * H) * Metric.infDist z {x | x - z₀ ∈ U} := by
  obtain ⟨A, ha, hb⟩ := h
  obtain ⟨hm, he, hu, hl⟩ := affine_error (observe G U) A ha z₀ z
  refine ⟨_, hm, he, hu, hl.trans (mul_le_mul_of_nonneg_right (add_le_add_right ?_ _)
    Metric.infDist_nonneg)⟩
  refine (mul_le_mul hb (norm_observe_le G U) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end Optimlib.SharedMeasurements
