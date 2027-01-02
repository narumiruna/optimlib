module

public import Optimlib.Analysis.PolynomialChart
import Optimlib.Analysis.RationalThreshold

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PolynomialCount.Chart

open Finset MvPolynomial
open scoped Classical

variable {σ β Θ ι : Type} [Fintype σ] [Fintype β] [DecidableEq σ]
  {S : Finset σ} {D C : ℕ}

def Ratio (c : Chart σ β Θ S D C) (U : Finset σ) (f : Θ → ℝ) : Prop :=
  ∃ p q : MvPolynomial σ ℝ, weightedTotalDegree (blockWeight S D) p ≤ D * C ∧
    weightedTotalDegree (blockWeight S D) q ≤ D * C ∧ p.vars ⊆ U ∧ q.vars ⊆ U ∧
    ∀ θ, eval (c.coord θ) q ≠ 0 ∧ f θ = eval (c.coord θ) p / eval (c.coord θ) q

def slots (_c : Chart σ β Θ S D C) : ℕ :=
  listBound D (2 * (C + 1)) S.card (Fintype.card σ) (Fintype.card β + 1)

theorem slots_pos (c : Chart σ β Θ S D C) (hD : 1 ≤ D) : 1 ≤ c.slots := by
  change 0 < c.slots
  unfold slots listBound
  positivity

def Pass (u : Bool) (r a : ℝ) : Prop := if u then |a| ≤ r else r ≤ |a|

/-- Tang and Lim, arXiv:2612.27844, Appendix D, (121)–(122). -/
theorem compress_ratios [Fintype ι] [DecidableEq ι] (c : Chart σ β Θ S D C) (hD : 1 ≤ D)
    (U : ι → Finset σ) (F : ι → Θ → ℝ) (u : ι → Bool) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hf : ∀ i, c.Ratio (U i) (F i)) :
    ∃ f : Finset ι → Finset Θ, (∀ s, (f s).card ≤ c.slots) ∧
      ∀ t : Finset ι, (∃ θ, ∀ i ∈ t, Pass (u i) (r i) (F i θ)) →
        ∃ s ⊆ t, Sparse U s ∧ ∃ θ ∈ f s,
          (∀ i ∈ t, Pass (u i) (r i) (F i θ)) ∧ ∀ i ∈ s, |F i θ| = r i := by
  unfold Ratio at hf
  choose p q hp hq hv hw h using hf
  let g (i) := test (p i) (q i) (r i) (u i)
  have hd (i) : weightedTotalDegree (blockWeight S D) (g i) ≤ D * (2 * (C + 1)) := by
    refine (test_weight (hp i) (hq i) _ _).trans ?_
    rw [← mul_assoc D, mul_comm D 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hiff i θ : eval (c.coord θ) (g i) ≤ 0 ↔ Pass (u i) (r i) (F i θ) := by
    rw [(h i θ).2]
    exact test_iff (h i θ).1 (hr i) _
  obtain ⟨f, hn, he⟩ := c.compress hD U g hd (fun i => test_vars (hv i) (hw i) _ _)
  refine ⟨f, hn, ?_⟩
  rintro t ⟨θ, hθ⟩
  obtain ⟨s, hs, hk, θ', hm, ht, hz⟩ := he t ⟨θ, fun i hi => (hiff i θ).mpr (hθ i hi)⟩
  refine ⟨s, hs, hk, θ', hm, fun i hi => (hiff i θ').mp (ht i hi), ?_⟩
  intro i hi
  rw [(h i θ').2]
  exact test_eq (h i θ').1 (hr i) (hz i hi)

end Optimlib.PolynomialCount.Chart
