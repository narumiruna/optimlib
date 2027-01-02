module

public import Optimlib.Analysis.PolynomialCritical
public import Optimlib.Analysis.CompactRepair
import Optimlib.Analysis.PolynomialMultipliers
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PolynomialCount

open Finset MvPolynomial
open scoped Classical

variable {σ ι : Type} [Fintype σ]

private theorem restricted_rank {a s : Finset ι} (f : ι → σ → ℝ)
    (hr : Function.Surjective (fun v : σ → ℝ => fun i : ↥a => ∑ j, f i.val j * v j))
    (U : Finset σ) (hs : s ⊆ a) (hu : ∀ i ∈ s, ∀ j ∉ U, f i j = 0) :
    s.card ≤ U.card := by
  let e : ↥s → ↥a := fun i => ⟨i.val, hs i.property⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun v : ↥a => v.val) h)
  let A := Matrix.of fun (i : ↥s) (j : ↥U) => f i.val j.val
  have hh : Function.Surjective A.mulVecLin := by
    intro w
    obtain ⟨v, hv⟩ := hr (Function.extend e w 0)
    refine ⟨fun j => v j.val, funext fun i => ?_⟩
    change (∑ j : ↥U, f i.val j.val * v j.val) = w i
    rw [← U.sum_subtype (fun _ => Iff.rfl) (fun j => f i.val j * v j)]
    have heq := congrFun hv (e i)
    rw [he.extend_apply] at heq
    exact (sum_subset (subset_univ U) (fun j _ h => by rw [hu _ i.property _ h, zero_mul])).trans heq
  simpa only [Module.finrank_pi, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_surjective hh

private theorem active_min [Fintype ι] {c : ι → ℝ} (u : σ → ℝ) (g : ι → MvPolynomial σ ℝ)
    (t : Finset ι) (hc : ∀ i, 0 < c i)
    (H : Set (σ → ℝ)) (hcpt : IsCompact H)
    (hb : ∀ x : σ → ℝ, (∀ i ∈ t, eval x (g i) ≤ c i) → x ∈ H)
    (h : ∃ x : σ → ℝ, ∀ i ∈ t, eval x (g i) ≤ 0) :
    ∃ (a : Finset ι) (x : σ → ℝ), x ∈ H ∧ a ⊆ t ∧ (∀ i ∈ t, eval x (g i) ≤ c i) ∧
      (∀ i ∈ a, eval x (g i) = c i) ∧
      (Function.Surjective (fun v : σ → ℝ => fun i : ↥a =>
          ∑ j, eval x (pderiv j (g i.val)) * v j) →
        ∃ z : ↥a → ℝ, ∀ j, (∑ i : ↥a, z i * eval x (pderiv j (g i.val))) = u j) := by
  let A := {x : σ → ℝ | ∀ i ∈ t, eval x (g i) ≤ c i}
  have hcl : IsClosed A := by
    simp only [A, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le (continuous_eval _) continuous_const
  obtain ⟨y, hy⟩ := h
  obtain ⟨x, hx, hm⟩ := (hcpt.of_isClosed_subset hcl fun z hz => hb z hz).exists_isMinOn
    ⟨y, fun i hi => (hy i hi).trans (hc i).le⟩
    (f := fun z => ∑ j, u j * z j) (by apply Continuous.continuousOn; fun_prop)
  let a := t.filter fun i => eval x (g i) = c i
  let p := fun i => if i ∈ t then g i else 0
  have he (i : ↥a) : p i.val = g i.val := ite_eq_left (mem_filter.mp i.property).1
  refine ⟨a, x, hb _ hx, filter_subset _ _, hx, fun _ hi => (mem_filter.mp hi).2, fun hr => ?_⟩
  have hz : ∀ i, eval x (p i) ≤ c i := by
    intro i
    by_cases hi : i ∈ t
    · simpa [p, hi] using hx i hi
    · simpa [p, hi] using (hc i).le
  have ha (i) : i ∈ a ↔ eval x (p i) = c i := by
    by_cases hi : i ∈ t <;> simp [p, a, hi, (hc i).ne]
  have hm' (z) (hz : ∀ i, eval z (p i) ≤ c i) : (∑ j, u j * x j) ≤ ∑ j, u j * z j :=
    hm (a := z) fun i hi => by simpa [p, hi] using hz i
  simp_rw [← he] at hr ⊢
  exact polynomial_multipliers p c u x a hz ha hm' hr

def Sparse (U : ι → Finset σ) (s : Finset ι) : Prop :=
  ∀ r ⊆ s, ∀ V : Finset σ, (∀ i ∈ r, U i ⊆ V) → r.card ≤ V.card

def listBound (D C k m b : ℕ) : ℕ :=
  2 ^ b * (2 ^ ((C + 2) * (2 * m)) * D ^ k)

/-- Tang and Lim, arXiv:2612.27844, Appendix D, candidate count after (122). -/
theorem exists_compression [Fintype ι] [DecidableEq ι] [DecidableEq σ]
    (S : Finset σ) (U : ι → Finset σ) {D C : ℕ} (hD : 1 ≤ D) (g : ι → MvPolynomial σ ℝ)
    (hd : ∀ i, weightedTotalDegree (blockWeight S D) (g i) ≤ D * C)
    (base : Finset ι) (hu : ∀ i ∉ base, (g i).vars ⊆ U i)
    (H : Set (σ → ℝ)) (hcpt : IsCompact H)
    (hb : ∀ x : σ → ℝ, (∀ i ∈ base, eval x (g i) ≤ 1) → x ∈ H) :
    ∃ f : Finset ι → Finset (σ → ℝ),
      (∀ s, (f s).card ≤ listBound D C S.card (Fintype.card σ) base.card) ∧
      ∀ t : Finset ι, base ⊆ t → (∃ x : σ → ℝ, ∀ i ∈ t, eval x (g i) ≤ 0) →
        ∃ s ⊆ t \ base, Sparse U s ∧ ∃ y ∈ f s,
          (∀ i ∈ t, eval y (g i) ≤ 0) ∧ ∀ i ∈ s, eval y (g i) = 0 := by
  obtain ⟨ε, hε, hfix⟩ := exists_compact_repair hcpt (fun i x => eval x (g i))
    fun _ => continuous_eval _
  have hfix' (x : σ → ℝ) : ∃ y : σ → ℝ, x ∈ H →
      (∀ i, eval x (g i) ≤ ε → eval y (g i) ≤ 0) ∧ (∀ i, 0 ≤ eval x (g i) → 0 ≤ eval y (g i)) := by
    by_cases hx : x ∈ H
    · obtain ⟨y, -, hy⟩ := hfix x hx
      exact ⟨y, fun _ => hy⟩
    exact ⟨x, fun h => (hx h).elim⟩
  choose fixup hfx using hfix'
  obtain ⟨c, u, f, hc, hf, hr⟩ := exists_perturbed_lists S hD g hd (lt_min hε zero_lt_one)
  let F (a : Finset ι) :=
    if a.card ≤ Fintype.card σ then (f a).image fixup else ∅
  refine ⟨fun s => base.powerset.biUnion fun b => F (b ∪ s), ?_, ?_⟩
  · intro s
    have hbnd (b : Finset ι) : (F (b ∪ s)).card ≤
        2 ^ ((C + 2) * (2 * Fintype.card σ)) * D ^ S.card := by
      dsimp only [F]
      split
      · rename_i h
        refine card_image_le.trans ((hf _).trans ?_)
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left _ (by omega)))
      · simp
    refine card_biUnion_le.trans ((sum_le_sum (fun i _ => hbnd i)).trans ?_)
    rw [sum_const, card_powerset, smul_eq_mul]
    exact le_rfl
  · intro t ht h
    obtain ⟨a, x, hx, ha, hx', he, hm⟩ := active_min u g t (fun i => (hc i).1) H hcpt
      (fun z hz => hb z fun i hi => (hz i (ht hi)).trans
        ((hc i).2.le.trans (min_le_right _ _))) h
    obtain ⟨hsur, hlist⟩ := hr a x he
    have hsize : a.card ≤ Fintype.card σ := by
      rw [← Finset.card_univ]
      exact restricted_rank (fun i j => eval x (pderiv j (g i))) hsur _ (Subset.refl a)
        fun _ _ j hj => (hj (mem_univ j)).elim
    have htight (i) (hi : i ∈ t) : eval (fixup x) (g i) ≤ 0 :=
      (hfx x hx).1 i ((hx' i hi).trans ((hc i).2.le.trans (min_le_left _ _)))
    refine ⟨a \ base, sdiff_subset_sdiff ha (Subset.refl _), ?_, fixup x, ?_, htight, ?_⟩
    · intro r hr V hV
      refine restricted_rank (fun i j => eval x (pderiv j (g i))) hsur V (hr.trans sdiff_subset)
        fun i hi j hj => ?_
      have hv := (hu i (mem_sdiff.mp (hr hi)).2).trans (hV i hi)
      rw [pderiv_eq_zero_of_notMem_vars (fun h => hj (hv h)), map_zero]
    · refine mem_biUnion.mpr ⟨a ∩ base, mem_powerset.mpr inter_subset_right, ?_⟩
      have eq : a ∩ base ∪ a \ base = a := by
        ext i
        simp only [mem_union, mem_inter, mem_sdiff]
        tauto
      rw [eq, show F a = (f a).image fixup from ite_eq_left hsize]
      exact mem_image_of_mem _ (hlist (hm hsur))
    · intro i hi
      have hai := (mem_sdiff.mp hi).1
      exact le_antisymm (htight i (ha hai)) ((hfx x hx).2 i ((hc i).1.le.trans_eq (he i hai).symm))

end Optimlib.PolynomialCount
