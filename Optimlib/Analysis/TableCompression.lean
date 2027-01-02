module

public import Optimlib.Analysis.PolynomialTests
import Optimlib.Analysis.TableRestriction

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PolynomialCount

open Finset
open scoped Classical

variable {σ β Θ I Q : Type} [Fintype σ] [DecidableEq σ] [Fintype β]
  [Fintype I] [Fintype Q] {S : Finset σ} {D C M : ℕ} {ρ : ℝ}

def Matches (v : Q → Θ → ℝ) (g : I → Θ → ℝ) (ρ : ℝ) (θ : Θ) (y : I → Q) : Prop :=
  (∀ i, |v (y i) θ - g i θ| ≤ ρ) ∧ ∀ a b, a ≠ b → 4 * ρ ≤ |v a θ - v b θ|

omit [Fintype I] [Fintype Q] in
private theorem unique {v : Q → Θ → ℝ} {g : I → Θ → ℝ} (hρ : 0 < ρ)
    (θ : Θ) (y z : I → Q) (hy : Matches v g ρ θ y) (hz : Matches v g ρ θ z) : y = z := by
  funext i
  by_contra h
  linarith only [hρ, hy.1 i, hz.1 i, hy.2 _ _ h,
    abs_sub_le (v (y i) θ) (g i θ) (v (z i) θ), abs_sub_comm (g i θ) (v (z i) θ)]

omit [Fintype σ] [DecidableEq σ] in
private theorem right_le {A B : Type} (U : (A ⊕ B) → Finset σ)
    {s : Finset (A ⊕ B)} (hs : Sparse U s) (V : Finset σ)
    (h : ∀ i, U (.inr i) ⊆ V) : s.toRight.card ≤ V.card := by
  have hle := hs ((∅ : Finset A).disjSum s.toRight)
    (by rintro (a | b) hi; · simp at hi
        exact mem_toRight.mp (inr_mem_disjSum.mp hi))
    V (by rintro (a | b) hi; · simp at hi
          exact h b)
  simpa using hle

/-- Tang and Lim, arXiv:2612.27844, Appendix D, (122) and Appendix E, (123)–(131). -/
theorem Chart.table_count (c : Chart σ β Θ S D C) (hD : 1 ≤ D)
    (E : Finset σ) (v : Q → Θ → ℝ) (g : I → Θ → ℝ) (hρ : 0 < ρ)
    (hv : ∀ a b, c.Ratio E (fun θ => v a θ - v b θ))
    (hg : ∀ i q, c.Ratio univ (fun θ => v q θ - g i θ))
    (hM : M ≤ Fintype.card I) (hsize : min (Fintype.card σ) (Fintype.card I) ≤ M)
    (T : Finset (I → Q)) (hT : ∀ y ∈ T, ∃ θ, Matches v g ρ θ y) :
    ∃ s : Finset I, s.card = M ∧ T.card ≤
      (Fintype.card I + 1)^M * (Fintype.card Q ^ 2 + 1)^E.card * c.slots *
        (T.image fun y (i : ↥s) => y i.val).card := by
  by_cases he : Fintype.card I = M
  · refine ⟨univ, (card_univ.trans he), ?_⟩
    rw [card_image_of_injective _ (by
      intro y z h
      exact funext fun i => congrFun h ⟨i, mem_univ i⟩)]
    exact Nat.le_mul_of_pos_left _ (by have := c.slots_pos hD; positivity)
  let A := (I × Q) ⊕ (Q × Q)
  let U : A → Finset σ := Sum.elim (fun _ => univ) (fun _ => E)
  let F : A → Θ → ℝ := Sum.elim (fun a θ => v a.2 θ - g a.1 θ) (fun b θ => v b.1 θ - v b.2 θ)
  let r : A → ℝ := Sum.elim (fun _ => ρ) (fun b => if b.1 = b.2 then 0 else 4 * ρ)
  let up : A → Bool := Sum.elim (fun _ => true) (fun _ => false)
  have hr : ∀ i, 0 ≤ r i := by
    rintro (a | b)
    · exact hρ.le
    · change 0 ≤ if b.1 = b.2 then 0 else 4 * ρ
      split <;> positivity
  obtain ⟨f, hf, he⟩ := c.compress_ratios hD U F up r hr (by
    rintro (a | b)
    · exact hg a.1 a.2
    · exact hv b.1 b.2)
  have hm (y : I → Q) (θ : Θ) : (∀ i ∈ (univ.image fun i => (i, y i)).disjSum
      (univ : Finset (Q × Q)), Chart.Pass (up i) (r i) (F i θ)) ↔ Matches v g ρ θ y := by
    simp [Matches, Chart.Pass, up, r, F, Sum.forall]
    intro _
    refine forall_congr' fun a => forall_congr' fun b => ?_
    by_cases h : a = b <;> simp [h]
  rw [sq, ← Fintype.card_prod]
  refine card_le_restriction hM T f hf (Matches v g ρ) (unique hρ) ?_
  intro y hy
  obtain ⟨θ, hθ⟩ := hT y hy
  obtain ⟨s, hs, hsp, θ', hθ', hf', -⟩ := he _ ⟨θ, (hm y θ).mpr hθ⟩
  have hsub : s.toLeft ⊆ univ.image (fun i => (i, y i)) := fun _ hi =>
    inl_mem_disjSum.mp (hs (mem_toLeft.mp hi))
  obtain ⟨p, heq⟩ := subset_univ_image_iff.mp hsub
  have hk : s.card ≤ Fintype.card σ :=
    (hsp s (Subset.refl _) univ (fun _ _ => subset_univ _)).trans_eq card_univ
  have hk' : p.card ≤ M := by
    have hpi := card_image_of_injective p
      (show Function.Injective (fun i => (i, y i)) from fun _ _ h => congrArg Prod.fst h)
    rw [heq] at hpi
    exact hpi.symm.trans_le (card_toLeft_le.trans (hk.trans (by omega)))
  refine ⟨p, s.toRight, hk', right_le U hsp E (fun _ => Subset.refl _), θ', ?_, (hm _ _).mp hf'⟩
  rwa [heq, toLeft_disjSum_toRight]

end Optimlib.PolynomialCount
