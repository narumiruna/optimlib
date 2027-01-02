module

public import Optimlib.Analysis.PolynomialCompression
import Optimlib.Analysis.PolynomialEnclosure
import Mathlib.Data.Finset.Sum

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PolynomialCount

open Finset MvPolynomial
open scoped Classical

variable {σ β Θ ι : Type} [Fintype σ] [DecidableEq σ] {S : Finset σ} {D C : ℕ}

structure Chart (σ β Θ : Type) [DecidableEq σ] (S : Finset σ) (D C : ℕ) where
  coord : Θ → σ → ℝ
  domain : β → MvPolynomial σ ℝ
  compact : IsCompact (Set.range coord)
  image : ∀ x : σ → ℝ, (∀ j, eval x (domain j) ≤ 0) ↔ ∃ θ, coord θ = x
  degree : ∀ j, weightedTotalDegree (blockWeight S D) (domain j) ≤ D * C

omit [Fintype σ] [DecidableEq σ] in
private theorem exists_decode (v : Θ → σ → ℝ) :
    ∃ decode : Finset (σ → ℝ) → Finset Θ, ∀ t, (decode t).card ≤ t.card ∧
      ∀ x ∈ t, x ∈ Set.range v → ∃ θ ∈ decode t, v θ = x := by
  cases isEmpty_or_nonempty Θ with
  | inl he =>
    exact ⟨fun _ => ∅, fun t => ⟨by simp, fun x _ ⟨θ, _⟩ => isEmptyElim θ⟩⟩
  | inr hn =>
    exact ⟨fun t => t.image (Function.invFun v), fun _ =>
      ⟨card_image_le, fun _ hx hv =>
        ⟨_, mem_image_of_mem _ hx, Function.invFun_eq hv⟩⟩⟩

/-- Tang and Lim, arXiv:2612.27844, Appendix D, (122). -/
theorem Chart.compress [Fintype β] [Fintype ι] [DecidableEq ι] (c : Chart σ β Θ S D C)
    (hD : 1 ≤ D) (U : ι → Finset σ) (g : ι → MvPolynomial σ ℝ)
    (hd : ∀ i, weightedTotalDegree (blockWeight S D) (g i) ≤ D * (2 * (C + 1)))
    (hu : ∀ i, (g i).vars ⊆ U i) :
    ∃ f : Finset ι → Finset Θ,
      (∀ s, (f s).card ≤ listBound D (2 * (C + 1)) S.card (Fintype.card σ) (Fintype.card β + 1)) ∧
      ∀ t : Finset ι, (∃ θ, ∀ i ∈ t, eval (c.coord θ) (g i) ≤ 0) →
        ∃ s ⊆ t, Sparse U s ∧ ∃ θ ∈ f s,
          (∀ i ∈ t, eval (c.coord θ) (g i) ≤ 0) ∧ ∀ i ∈ s, eval (c.coord θ) (g i) = 0 := by
  obtain ⟨p, H, hc, hdeg, hp, hb⟩ := exists_enclosure S hD c.compact
  let q : Option β ⊕ ι → MvPolynomial σ ℝ := Sum.elim (fun j => j.elim p c.domain) g
  let base : Finset (Option β ⊕ ι) := univ.disjSum ∅
  have hw (i) : weightedTotalDegree (blockWeight S D) (q i) ≤ D * (2 * (C + 1)) := by
    rcases i with (_ | _)
    · rename_i j
      cases j with
      | none => exact hdeg.trans (Nat.mul_le_mul_left _ (by omega))
      | some j => exact (c.degree j).trans (Nat.mul_le_mul_left _ (by omega))
    · exact hd _
  obtain ⟨l, hl, hm⟩ := exists_compression S (Sum.elim (fun _ => ∅) U) hD q hw base
    (by rintro (j | i) hi; · simp [base] at hi
        exact hu i) H hc (fun x hx => hb _ (hx (.inl none) (by simp [base])))
  obtain ⟨decode, hdec⟩ := exists_decode c.coord
  refine ⟨fun s => decode (l ((∅ : Finset (Option β)).disjSum s)), fun s => (hdec _).1.trans ?_, ?_⟩
  · simpa [base] using hl ((∅ : Finset (Option β)).disjSum s)
  rintro t ⟨θ, hθ⟩
  let t' := (univ : Finset (Option β)).disjSum t
  have hmem : ∀ i ∈ t', eval (c.coord θ) (q i) ≤ 0 := by
    rintro (j | i) hi
    · cases j with
      | none => exact hp _ ⟨θ, rfl⟩
      | some j => exact (c.image _).mpr ⟨θ, rfl⟩ j
    · exact hθ i (inr_mem_disjSum.mp hi)
  obtain ⟨s, hs, hsize, y, hy, ht, he⟩ :=
    hm t' (by apply disjSum_subset.mpr; simp [t']) ⟨_, hmem⟩
  have hsub : s.toRight ⊆ t := fun i hi =>
    inr_mem_disjSum.mp (mem_sdiff.mp (hs (mem_toRight.mp hi))).1
  have heq : (∅ : Finset (Option β)).disjSum s.toRight = s := by
    refine disjSum_eq_iff.mpr ⟨?_, rfl⟩
    exact (eq_empty_of_forall_notMem fun i hi =>
      (mem_sdiff.mp (hs (mem_toLeft.mp hi))).2 (by simp [base])).symm
  have hm' : y ∈ Set.range c.coord :=
    (c.image _).mp fun j => ht (.inl (some j)) (by simp [t'])
  obtain ⟨θ', hθ', hval⟩ := (hdec _).2 _ hy hm'
  refine ⟨s.toRight, hsub, ?_, θ', ?_, ?_⟩
  · intro r hr V hV
    have hle := hsize ((∅ : Finset (Option β)).disjSum r)
      (by rintro (j | i) hi; · simp at hi
          exact mem_toRight.mp (hr (inr_mem_disjSum.mp hi))) V (by
        rintro (j | i) hi
        · simp at hi
        · exact hV i (inr_mem_disjSum.mp hi))
    simpa using hle
  · dsimp only
    rwa [heq]
  rw [hval]
  exact ⟨fun i hi => ht (.inr i) (inr_mem_disjSum.mpr hi),
    fun i hi => he (.inr i) (mem_toRight.mp hi)⟩

end Optimlib.PolynomialCount
