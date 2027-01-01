module

public import Optimlib.Analysis.LatticeIndex
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Finset

private theorem count_fibers {α β : Type} (p : α → Prop) (f : α → β) (T : Finset β)
    (n : β → ℕ) (h : ∀ b ∈ T, {x | p x ∧ f x = b}.ncard = n b) (hp : ∀ b ∈ T, 0 < n b) :
    {x | p x ∧ f x ∈ T}.Finite ∧ {x | p x ∧ f x ∈ T}.ncard = ∑ b ∈ T, n b := by
  classical
  have hfin : {x | p x ∧ f x ∈ T}.Finite := by
    refine (T.finite_toSet.biUnion (t := fun b => {x | p x ∧ f x = b}) ?_).subset ?_
    · intro b hb
      exact Set.finite_of_ncard_ne_zero ((h b hb).symm ▸ (hp b hb).ne')
    · rintro x ⟨hx, hT⟩
      exact Set.mem_iUnion₂.mpr ⟨f x, hT, hx, rfl⟩
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin, card_eq_sum_card_fiberwise (f := f) (t := T)
    (fun _ hx => (hfin.mem_toFinset.mp hx).2)]
  refine sum_congr rfl fun b hb => ?_
  rw [← h b hb, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [mem_coe, mem_filter, hfin.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hb⟩, h.2⟩⟩

private theorem exists_index_profile (s : ℕ) :
    ∃ D : Submodule ℤ (Fin s → ℤ) → Fin s → ℕ,
      (∀ L, latticeIndex L = ∏ i, D L i) ∧
      ∀ d : Fin s → ℕ, (∀ i, 0 < d i) → {L | D L = d}.ncard = ∏ i, d i ^ (i : ℕ) := by
  induction s with
  | zero =>
    refine ⟨fun _ _ => 1, fun L => ?_, fun d _ => ?_⟩
    · rw [Fin.prod_univ_zero]
      exact Nat.card_unique
    · simp [Subsingleton.elim (fun _ : Fin 0 => 1) d, Set.ncard_univ]
  | succ s ih =>
    obtain ⟨D, hindex, hcard⟩ := ih
    obtain ⟨a, K, hstep, hfiber⟩ := exists_index_step_ncard s
    refine ⟨fun L => Fin.cons (a L) (D (K L)), fun L => ?_, ?_⟩
    · rw [Fin.prod_cons, hstep, hindex]
    rw [Fin.forall_fin_succ_pi]
    intro b d hd
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ] at hd
    have hcount := hcard d hd.2
    have hfin := Set.finite_of_ncard_ne_zero (hcount.symm ▸
      (prod_pos fun i _ => pow_pos (hd.2 i) (i : ℕ)).ne')
    have hJ (J) (h : J ∈ hfin.toFinset) : latticeIndex J = ∏ i, d i := by
      rw [hindex, show D J = d from hfin.mem_toFinset.mp h]
    have hsum := (count_fibers (fun L => a L = b) K hfin.toFinset latticeIndex
      (fun J _ => hfiber b J hd.1) (fun J h => by
        rw [hJ J h]
        exact prod_pos fun i _ => hd.2 i)).2
    rw [sum_const_nat hJ, ← Set.ncard_eq_toFinset_card _ hfin, hcount] at hsum
    simp only [hfin.mem_toFinset, Set.mem_ofPred_eq] at hsum
    simp only [Fin.cons_inj]
    rw [hsum, ← prod_mul_distrib, Fin.prod_univ_succ]
    simp [pow_succ]

private theorem count_index_eq (s : ℕ) {q : ℕ} (hq : 0 < q) :
    {L : Submodule ℤ (Fin s → ℤ) | latticeIndex L = q}.Finite ∧
    {L : Submodule ℤ (Fin s → ℤ) | latticeIndex L = q}.ncard =
      ∑ d ∈ (Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 q)).filter
        (fun d => ∏ i, d i = q), ∏ i, d i ^ (i : ℕ) := by
  obtain ⟨D, hindex, hcard⟩ := exists_index_profile s
  let T := (Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 q)).filter
    (fun d => ∏ i, d i = q)
  have hmem (d : Fin s → ℕ) : d ∈ T ↔ ∏ i, d i = q := by
    rw [mem_filter]
    refine and_iff_right_of_imp fun hd => Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
    have hdiv : d i ∣ q := hd ▸ dvd_prod_of_mem d (mem_univ i)
    exact ⟨Nat.pos_of_dvd_of_pos hdiv hq, Nat.le_of_dvd hq hdiv⟩
  have hpos (d) (hd : d ∈ T) (i) : 0 < d i :=
    (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hd).1 i)).1
  simpa only [true_and, hmem, ← hindex] using count_fibers (fun _ => True) D T
    (fun d => ∏ i, d i ^ (i : ℕ)) (fun d hd => by simpa using hcard d (hpos d hd))
    (fun d hd => prod_pos fun i _ => pow_pos (hpos d hd i) _)

theorem finite_index_eq (s : ℕ) {q : ℕ} (hq : 0 < q) :
    {L : Submodule ℤ (Fin s → ℤ) | latticeIndex L = q}.Finite :=
  (count_index_eq s hq).1

theorem ncard_index_eq (s : ℕ) {q : ℕ} (hq : 0 < q) :
    {L : Submodule ℤ (Fin s → ℤ) | latticeIndex L = q}.ncard =
      ∑ d ∈ (Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 q)).filter
        (fun d => ∏ i, d i = q), ∏ i, d i ^ (i : ℕ) :=
  (count_index_eq s hq).2

end Optimlib.RationalSubspace
