module

public import Optimlib.Analysis.LatticeIndex
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Basis.Basic

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Module

variable {s : ℕ} {J : Submodule ℤ (Fin s → ℤ)}

private theorem cons_sum (a : ℕ) (v : Fin s → ℤ)
    (b : Basis (Fin s) ℤ J) (x : Fin (s + 1) → ℤ) :
    let p : Fin (s + 1) → Fin (s + 1) → ℤ :=
      Fin.cons (Fin.cons (a : ℤ) v) (fun i => Fin.cons (0 : ℤ) (b i).val)
    (∑ i, x i • p i) = Fin.cons (x 0 * a) (x 0 • v + (∑ i, x i.succ • b i).val) := by
  intro p
  rw [Fin.sum_univ_succ]
  ext i
  cases i using Fin.cases <;>
    simp [p, Finset.sum_apply]

theorem exists_index_basis (L : Submodule ℤ (Fin s → ℤ)) (hL : 0 < latticeIndex L) :
    ∃ b : Basis (Fin s) ℤ L, ∀ i j, |(b i).val j| ≤ (latticeIndex L : ℤ) := by
  induction s with
  | zero =>
    exact ⟨Basis.empty _, fun i => Fin.elim0 i⟩
  | succ s ih =>
    obtain ⟨a, J, v, he, hv, h⟩ := exists_index_split L hL
    rw [he] at hL
    have ha := Nat.pos_of_mul_pos_right hL
    have hj := Nat.pos_of_mul_pos_left hL
    obtain ⟨b, hb⟩ := ih J hj
    let p : Fin (s + 1) → Fin (s + 1) → ℤ :=
      Fin.cons (Fin.cons (a : ℤ) v) (fun i => Fin.cons (0 : ℤ) (b i).val)
    have hp (i) : p i ∈ L := by
      apply (h _).mpr
      cases i using Fin.cases with
      | zero => exact ⟨1, by simp [p], by simp [p]⟩
      | succ i => exact ⟨0, by simp [p], by simp [p]⟩
    let c : Fin (s + 1) → L := fun i => ⟨p i, hp i⟩
    have hs (x : Fin (s + 1) → ℤ) :
        (∑ i, x i • c i).val = Fin.cons (x 0 * a) (x 0 • v + (∑ i, x i.succ • b i).val) := by
      rw [Submodule.coe_sum]
      exact cons_sum a v b x
    have hi : LinearIndependent ℤ c := by
      apply Fintype.linearIndependent_iff.mpr
      intro x hx i
      have hh := hs x
      rw [hx, Submodule.coe_zero] at hh
      have hx₀ : x 0 = 0 := by
        have h₀ := congrFun hh 0
        simpa [ha.ne'] using h₀.symm
      have ht := congrArg Fin.tail hh
      have ht' : ∑ i, x i.succ • b i = 0 := by
        apply Subtype.ext
        simpa [hx₀, show Fin.tail (0 : Fin (s + 1) → ℤ) = 0 from rfl] using ht.symm
      cases i using Fin.cases with
      | zero => exact hx₀
      | succ i => exact Fintype.linearIndependent_iff.mp b.linearIndependent _ ht' i
    have htop : ⊤ ≤ Submodule.span ℤ (Set.range c) := by
      intro x _
      obtain ⟨m, hm, hmem⟩ := (h x.val).mp x.property
      let y : J := ⟨Fin.tail x.val - m • v, hmem⟩
      have hx : (∑ i, Fin.cons (α := fun _ => ℤ) m (fun j => b.repr y j) i • c i) = x := by
        apply Subtype.ext
        rw [hs]
        simp only [Fin.cons_zero, Fin.cons_succ, b.sum_repr, hm, y, add_sub_cancel, Fin.cons_self_tail]
      rw [← hx]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    refine ⟨Basis.mk hi htop, fun i j => ?_⟩
    rw [Basis.mk_apply]
    have h₁ : (a : ℤ) ≤ (latticeIndex L : ℤ) := by
      rw [he]
      exact_mod_cast Nat.le_mul_of_pos_right a hj
    have h₂ : (latticeIndex J : ℤ) ≤ (latticeIndex L : ℤ) := by
      rw [he]
      exact_mod_cast Nat.le_mul_of_pos_left _ ha
    change |p i j| ≤ _
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simpa [p] using h₁
      | succ j => simpa [p] using (hv j).trans h₂
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [p]
      | succ j => simpa [p] using (hb i j).trans h₂

end Optimlib.RationalSubspace
