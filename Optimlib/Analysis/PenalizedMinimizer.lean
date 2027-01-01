module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Optimlib.Analysis.RationalSubspace
public import Optimlib.Problem.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Module Real

namespace Optimlib.PenalizedMinimizer

variable {W R : ℝ} {s t : ℕ}

section Lattice

variable {L : Type*} {C d : L → ℝ} {U V : L} {S : Set L}

def objective (C d : L → ℝ) (W R : ℝ) (s : ℕ) (U : L) : ℝ :=
  C U + logb W (1 + R ^ (2 * s) * d U ^ 2) / 2

private theorem logb_difference_le {a b x y : ℝ} (hW : 1 < W) (ha : 0 ≤ a) (hab : a ≤ b)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    logb W (1 + b * x) - logb W (1 + a * x) ≤
      logb W (1 + b * y) - logb W (1 + a * y) := by
  have hb := ha.trans hab
  have hy := hx.trans hxy
  rw [← logb_div (by positivity) (by positivity), ← logb_div (by positivity) (by positivity)]
  apply logb_le_logb_of_le hW (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hxy)]

theorem decreasing_differences [Preorder L] (C : L → ℝ) (hW : 1 < W) (hR : 1 ≤ R)
    (hd : ∀ E, 0 ≤ d E) (hanti : Antitone d) (hst : s ≤ t) :
    Antitone (fun E => objective C d W R t E - objective C d W R s E) := by
  intro U V hUV
  have hR₀ := zero_le_one.trans hR
  have hpow := pow_le_pow_right₀ hR (Nat.mul_le_mul_left 2 hst)
  simp only [objective, add_sub_add_left_eq_sub, ← sub_div]
  exact div_le_div_of_nonneg_right (logb_difference_le hW (by positivity) hpow (sq_nonneg _)
    (pow_le_pow_left₀ (hd V) (hanti hUV) 2)) zero_le_two

theorem cost_gap [Preorder L] (hW : 1 < W) (hd : ∀ E, 0 ≤ d E) (hanti : Antitone d)
    (hU : IsMinOn (objective C d W R s) S U) (hV : V ∈ S) (hUV : U ≤ V) :
    0 ≤ objective C d W R s V - objective C d W R s U ∧
      objective C d W R s V - objective C d W R s U ≤ C V - C U := by
  refine ⟨sub_nonneg.mpr (hU hV), ?_⟩
  have hp : 0 ≤ R ^ (2 * s) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have h := logb_le_logb_of_le hW (by positivity : 0 < 1 + R ^ (2 * s) * d V ^ 2)
    (add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hd V) (hanti hUV) 2) hp) 1)
  unfold objective
  linarith only [h]

variable [Lattice L]

theorem mixed_le (hW : 1 < W) (hR : 1 ≤ R) (hd : ∀ E, 0 ≤ d E) (hanti : Antitone d)
    (hst : s ≤ t) (hsub : objective C d W R s (U ⊓ V) + objective C d W R s (U ⊔ V) ≤
      objective C d W R s U + objective C d W R s V) :
    objective C d W R s (U ⊓ V) + objective C d W R t (U ⊔ V) ≤
      objective C d W R s U + objective C d W R t V := by
  linarith only [hsub, decreasing_differences C hW hR hd hanti hst (le_sup_right (a := U) (b := V))]

theorem nested {rank : L → ℕ} (hrank : StrictMono rank) (hW : 1 < W) (hR : 1 ≤ R)
    (hd : ∀ E, 0 ≤ d E) (hanti : Antitone d) (hst : s ≤ t)
    (hinf : U ⊓ V ∈ S) (hsup : U ⊔ V ∈ S)
    (hsub : objective C d W R s (U ⊓ V) + objective C d W R s (U ⊔ V) ≤
      objective C d W R s U + objective C d W R s V)
    (hU : IsMinOn (objective C d W R s) S U) (hV : IsMinOn (objective C d W R t) S V)
    (hleast : IsMinOn rank (minimizers (objective C d W R s) S) U) : U ≤ V := by
  have hle : objective C d W R s (U ⊓ V) ≤ objective C d W R s U := by
    linarith only [mixed_le hW hR hd hanti hst hsub, isMinOn_iff.mp hV _ hsup]
  have hm : U ⊓ V ∈ minimizers (objective C d W R s) S :=
    ⟨hinf, fun _ h => hle.trans (hU h)⟩
  by_contra h
  exact (hrank (lt_of_le_not_ge inf_le_left fun h' => h (h'.trans inf_le_right))).not_ge (hleast hm)

end Lattice

open RationalSubspace

variable {ι : Type*} [Fintype ι]

local notation "Space" => Submodule ℝ (ι → ℝ)

private theorem rank_bound {L : Submodule ℤ (ι → ℤ)} {E : Space} (h : L ≤ integerLattice E) :
    finrank ℤ L ≤ finrank ℝ E ∧ (finrank ℝ E ≤ finrank ℤ L → IsRational E) := by
  let b := finBasis ℤ L
  have hspan : Submodule.span ℝ (Set.range fun i => integerPoint (b i).val) ≤ E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact mem_integerLattice.mp (h (b i).property)
  have he := finrank_span_eq_card (basis_linearIndependent b)
  rw [Fintype.card_fin] at he
  refine ⟨he ▸ Submodule.finrank_mono hspan, fun hle => ?_⟩
  exact isRational_of_span (fun i => (b i).val)
    (Submodule.eq_of_le_of_finrank_le hspan (hle.trans_eq he.symm))

theorem rational_inf_sup {U V : Space} (hU : IsRational U) (hV : IsRational V) :
    IsRational (U ⊓ V) ∧ IsRational (U ⊔ V) := by
  have mono : Monotone (integerLattice (ι := ι)) :=
    fun _ _ h _ hx => mem_integerLattice.mpr (h (mem_integerLattice.mp hx))
  have hinf : integerLattice U ⊓ integerLattice V ≤ integerLattice (U ⊓ V) := fun _ h => h
  have hsup : integerLattice U ⊔ integerLattice V ≤ integerLattice (U ⊔ V) :=
    sup_le (mono le_sup_left) (mono le_sup_right)
  obtain ⟨hi, hi'⟩ := rank_bound hinf
  obtain ⟨hs, hs'⟩ := rank_bound hsup
  have h := Submodule.rank_sup_add_rank_inf_eq (integerLattice U) (integerLattice V)
  simp only [← finrank_eq_rank, ← Nat.cast_add, Nat.cast_inj, hU.finrank_integerLattice,
    hV.finrank_integerLattice] at h
  have he := Submodule.finrank_sup_add_finrank_inf_eq U V
  exact ⟨hi' (by omega), hs' (by omega)⟩

def cost (W : ℝ) (E : Space) : ℝ := logb W (height E) + 0.03 * finrank ℝ E

def distance (v : EuclideanSpace ℝ ι) (E : Space) : ℝ :=
  Metric.infDist v (WithLp.toLp 2 '' (E : Set (ι → ℝ)))

theorem distance_antitone (v : EuclideanSpace ℝ ι) : Antitone (distance v) := by
  intro U V h
  exact Metric.infDist_le_infDist_of_subset (Set.image_mono (SetLike.coe_subset_coe.mpr h))
    (Set.Nonempty.image _ ⟨0, U.zero_mem⟩)

def value (W R : ℝ) (v : EuclideanSpace ℝ ι) : ℕ → Space → ℝ :=
  objective (cost W) (distance v) W R

def IsSubmodular (W R : ℝ) (v : EuclideanSpace ℝ ι) (s : ℕ) : Prop :=
  ∀ U V : Space, IsRational U → IsRational V →
    value W R v s (U ⊓ V) + value W R v s (U ⊔ V) ≤ value W R v s U + value W R v s V

def IsChoice (W R : ℝ) (v : EuclideanSpace ℝ ι) (s : ℕ) (U : Space) : Prop :=
  U ∈ minimizers (value W R v s) {E | IsRational E} ∧
    IsMinOn (fun E : Space => finrank ℝ E) (minimizers (value W R v s) {E | IsRational E}) U

variable {v : EuclideanSpace ℝ ι} {U V : Submodule ℝ (ι → ℝ)}

theorem IsChoice.le (hU : IsChoice W R v s U) (hV : IsChoice W R v t V)
    (hW : 1 < W) (hR : 1 ≤ R) (hst : s ≤ t) (hsub : IsSubmodular W R v s) : U ≤ V := by
  obtain ⟨hi, hs⟩ := rational_inf_sup hU.1.1 hV.1.1
  exact nested (fun _ _ h => Submodule.finrank_lt_finrank_of_lt h) hW hR
    (fun _ => Metric.infDist_nonneg) (distance_antitone v) hst hi hs
    (hsub U V hU.1.1 hV.1.1) hU.1.2 hV.1.2 hU.2

theorem IsChoice.unique (hU : IsChoice W R v s U) (hV : IsChoice W R v s V)
    (hW : 1 < W) (hR : 1 ≤ R) (hsub : IsSubmodular W R v s) : U = V :=
  le_antisymm (hU.le hV hW hR le_rfl hsub) (hV.le hU hW hR le_rfl hsub)

theorem IsChoice.eq_of_finrank_eq (hU : IsChoice W R v s U) (hV : IsChoice W R v t V)
    (hW : 1 < W) (hR : 1 ≤ R) (hsub : IsSubmodular W R v (min s t))
    (he : finrank ℝ U = finrank ℝ V) : U = V := by
  rcases le_total s t with h | h
  · rw [min_eq_left h] at hsub
    exact Submodule.eq_of_le_of_finrank_eq (hU.le hV hW hR h hsub) he
  · rw [min_eq_right h] at hsub
    exact (Submodule.eq_of_le_of_finrank_eq (hV.le hU hW hR h hsub) he.symm).symm

theorem IsChoice.cost_eq_of_finrank_eq (hU : IsChoice W R v s U) (hV : IsChoice W R v t V)
    (hW : 1 < W) (hR : 1 ≤ R) (hsub : IsSubmodular W R v (min s t))
    (he : finrank ℝ U = finrank ℝ V) : cost W U = cost W V :=
  congrArg (cost W) (hU.eq_of_finrank_eq hV hW hR hsub he)

theorem cost_le_of_le (hW : 1 < W) (hU : IsMinOn (value W R v s) {E | IsRational E} U)
    (hV : IsRational V) (hUV : U ≤ V) : cost W U ≤ cost W V := by
  obtain ⟨h₁, h₂⟩ := cost_gap (C := cost W) (d := distance v) (S := {E | IsRational E})
    hW (fun _ => Metric.infDist_nonneg) (distance_antitone v) hU hV hUV
  exact sub_nonneg.mp (h₁.trans h₂)

end Optimlib.PenalizedMinimizer
