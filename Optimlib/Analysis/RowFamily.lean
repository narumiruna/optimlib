module

public import Optimlib.Analysis.RowCompression
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.AuxiliaryRows

open Finset MvPolynomial PolynomialCount Real
open scoped Classical BigOperators RealInnerProductSpace

variable {σ κ Ω : Type} [DecidableEq σ] {S : Finset σ} {U : ℕ → Finset σ}
  {M L m D c : ℕ} {W R : ℝ} {p ρ : ℕ → ℝ}

structure RationalFamily (σ κ : Type) [DecidableEq σ] (S : Finset σ)
    (U : ℕ → Finset σ) (M L D c : ℕ) where
  num : ℕ → Fin M → κ → MvPolynomial σ ℝ
  den : ℕ → Fin M → MvPolynomial σ ℝ
  num_degree : ∀ i ∈ Icc 1 L, ∀ j k,
    weightedTotalDegree (blockWeight S ((L+1)*D)) (num i j k) ≤ (L+1)*D*c
  den_degree : ∀ i ∈ Icc 1 L, ∀ j, weightedTotalDegree (blockWeight S ((L+1)*D)) (den i j) ≤ D
  num_vars : ∀ i ∈ Icc 1 L, ∀ j k, (num i j k).vars ⊆ U i
  den_vars : ∀ i ∈ Icc 1 L, ∀ j, (den i j).vars ⊆ U i

namespace RationalFamily

theorem bidegree_le {p : MvPolynomial σ ℝ}
    (hs : weightedTotalDegree (blockWeight S 0) p ≤ D)
    (ht : weightedTotalDegree (fun j => if j ∈ S then 0 else 1) p ≤ c) (L : ℕ) :
    weightedTotalDegree (blockWeight S ((L+1)*D)) p ≤ (L+1)*D*(c+1) := by
  refine Finset.sup_le fun d hd => ?_
  have ha := (le_weightedTotalDegree _ hd).trans hs
  have hb := (le_weightedTotalDegree _ hd).trans ht
  rw [Nat.mul_succ, add_comm _ ((L+1)*D)]
  refine le_trans ?_ (Nat.add_le_add (ha.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos L)))
    (Nat.mul_le_mul_left _ hb))
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ S <;> simp [blockWeight, hj, Nat.mul_comm]

theorem denominator_degree_le {p : MvPolynomial σ ℝ} (h : p.totalDegree ≤ D) (hs : p.vars ⊆ S)
    (L : ℕ) : weightedTotalDegree (blockWeight S ((L+1)*D)) p ≤ D := by
  refine Finset.sup_le fun d hd => le_trans ?_ ((MvPolynomial.le_totalDegree hd).trans h)
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine sum_le_sum fun j hj => ?_
  have hj' := hs ((mem_vars_iff_mem_support j).mpr ⟨d, hd, hj⟩)
  simp [blockWeight, hj']

variable (a : RationalFamily σ κ S U M L D c)

def Valid (x : σ → ℝ) : Prop :=
  ∀ i ∈ Icc 1 L, ∀ j, eval x (a.den i j) ≠ 0

def vector (i : ℕ) (x : σ → ℝ) (j : Fin M) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun k => eval x (a.num i j k) / eval x (a.den i j)

def coefficients (i : ℕ) (θ : {x // a.Valid x}) (j : Fin M) : EuclideanSpace ℝ κ :=
  a.vector i θ.val j

theorem valid_iff (x : σ → ℝ) :
    a.Valid x ↔ ∀ j, eval x (∏ i ∈ Icc 1 L, a.den i j) ≠ 0 := by
  simp only [Valid, map_prod, prod_ne_zero_iff]
  exact ⟨fun h j i hi => h i hi j, fun h i hi j => h j i hi⟩

variable [Fintype κ] [Fintype Ω]

theorem finite_parameters (hR : 2 ≤ R) (hL : (L : ℝ) ≤ R)
    (hρ : ∀ h ∈ Icc 1 L, 0 < ρ h) (hmono : AntitoneOn ρ (Set.Icc 1 L))
    (p : ℕ → ℝ) (z : Fin M → Ω → EuclideanSpace ℝ κ) :
    ∃ s : Set (σ → ℝ), s.Finite ∧ (∀ x ∈ s, a.Valid x ∧ Domain L R ρ a.vector x) ∧
      ∀ K : Set (σ → ℝ), s ⊆ K → ∀ y : Fin M → Ω, Target L R p ρ a.coefficients z y →
        Target L R p ρ (fun i (x : ↥K) => a.vector i x.val) z y := by
  let E := {y : Fin M → Ω // Target L R p ρ a.coefficients z y}
  have h (y : E) := y.property
  unfold Target at h
  choose θ v hc hs hf using h
  refine ⟨Set.range (fun y => (θ y).val), Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨(θ y).property, (hc y).domain hR hL hρ hmono⟩
  intro K hK y hy
  let t : E := ⟨y, hy⟩
  exact ⟨⟨_, hK ⟨t, rfl⟩⟩, v t, hc t, hs t, hf t⟩

end RationalFamily

end Optimlib.AuxiliaryRows
