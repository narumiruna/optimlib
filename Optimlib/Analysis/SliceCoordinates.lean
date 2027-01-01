module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option autoImplicit false

open MvPolynomial

namespace Optimlib.PolynomialCount

variable {ι : Type*} [Fintype ι] {s : ℕ}

theorem finrank_slice_ker (E : Submodule ℝ (ι → ℝ)) (he : Module.finrank ℝ E = s)
    (i : ι) {v : ℝ} (hv : v ≠ 0) (hne : ∃ x ∈ E, x i = v) :
    Module.finrank ℝ (LinearMap.ker ((LinearMap.proj i).domRestrict E)) = s - 1 := by
  obtain ⟨x, hx, hxi⟩ := hne
  have hn : (LinearMap.proj i).domRestrict E ≠ 0 :=
    fun h => hv (hxi.symm.trans (LinearMap.congr_fun h ⟨x, hx⟩))
  rw [← he, ← Module.Dual.finrank_ker_add_one_of_ne_zero hn, Nat.add_sub_cancel]

theorem exists_slice_coordinates_of_nonempty (E : Submodule ℝ (ι → ℝ))
    (he : Module.finrank ℝ E = s) (i : ι) {v : ℝ} (hv : v ≠ 0) (hne : ∃ x ∈ E, x i = v) :
    ∃ P : ι → MvPolynomial (Fin (s - 1)) ℝ, (∀ j, (P j).totalDegree ≤ 1) ∧
      ∀ x : ι → ℝ, x ∈ E ∧ x i = v ↔ ∃ z : Fin (s - 1) → ℝ, ∀ j, eval z (P j) = x j := by
  let K := LinearMap.ker ((LinearMap.proj i).domRestrict E)
  let : Module.Free ℝ K := Module.Free.of_divisionRing ℝ K
  let b := Module.finBasisOfFinrankEq ℝ K (finrank_slice_ker E he i hv hne)
  obtain ⟨u, hu, hui⟩ := hne
  let f (j : ι) : K →ₗ[ℝ] ℝ := ((LinearMap.proj j).domRestrict E).domRestrict K
  let P (j : ι) : MvPolynomial (Fin (s - 1)) ℝ := (∑ k, X k * C (f j (b k))) + C (u j)
  have hP (z : Fin (s - 1) → ℝ) (j : ι) :
      eval z (P j) = f j (∑ k, z k • b k) + u j := by
    simp [P, map_sum]
  refine ⟨P, fun j => ?_, fun x => ⟨?_, ?_⟩⟩
  · refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
    exact totalDegree_finsetSum_le fun _ _ => (totalDegree_mul _ _).trans (by simp)
  · rintro ⟨hx, hxi⟩
    let d : K := ⟨⟨x - u, E.sub_mem hx hu⟩, by
      change x i - u i = 0
      rw [hxi, hui, sub_self]⟩
    refine ⟨b.repr d, fun j => ?_⟩
    rw [hP, b.sum_repr]
    exact sub_add_cancel (x j) (u j)
  · rintro ⟨z, hz⟩
    let d : K := ∑ k, z k • b k
    have h : d.val.val + u = x := funext fun j => (hP z j).symm.trans (hz j)
    rw [← h]
    refine ⟨E.add_mem d.val.property hu, ?_⟩
    have hd : d.val.val i = 0 := d.property
    rw [Pi.add_apply, hd, zero_add, hui]

theorem exists_slice_coordinates (E : Submodule ℝ (ι → ℝ)) (he : Module.finrank ℝ E = s)
    (i : ι) {v : ℝ} (hv : v ≠ 0) :
    ∃ P : ι → MvPolynomial (Fin (s - 1)) ℝ, (∀ j, (P j).totalDegree ≤ 1) ∧
      ∀ x ∈ E, x i = v → ∃ z : Fin (s - 1) → ℝ, ∀ j, eval z (P j) = x j := by
  by_cases h : ∃ x ∈ E, x i = v
  · obtain ⟨P, hd, hP⟩ := exists_slice_coordinates_of_nonempty E he i hv h
    exact ⟨P, hd, fun x hx hxi => (hP x).mp ⟨hx, hxi⟩⟩
  · exact ⟨fun _ => 0, fun _ => by simp, fun x hx hxi => (h ⟨x, hx, hxi⟩).elim⟩

theorem exists_slice_with_scalar (E : Submodule ℝ (ι → ℝ)) (he : Module.finrank ℝ E = s)
    (hs : 1 ≤ s) (i : ι) {v : ℝ} (hv : v ≠ 0) :
    ∃ (P : ι → MvPolynomial (Fin s) ℝ) (w : MvPolynomial (Fin s) ℝ),
      (∀ j, (P j).totalDegree ≤ 1) ∧ w.totalDegree ≤ 1 ∧
      ∀ x ∈ E, x i = v → ∀ y : ℝ, ∃ z : Fin s → ℝ,
        (∀ j, eval z (P j) = x j) ∧ eval z w = y := by
  obtain ⟨P, hd, hP⟩ := exists_slice_coordinates E he i hv
  rw [← Nat.sub_add_cancel hs]
  refine ⟨fun j => rename Fin.succ (P j), X 0, fun j =>
    (totalDegree_rename_le _ _).trans (hd j), (totalDegree_X _).le, ?_⟩
  intro x hx hxi y
  obtain ⟨z, hz⟩ := hP x hx hxi
  refine ⟨Fin.cons y z, fun j => ?_, ?_⟩
  · rw [eval_rename, Fin.cons_comp_succ, hz]
  · rw [eval_X, Fin.cons_zero]

end Optimlib.PolynomialCount
