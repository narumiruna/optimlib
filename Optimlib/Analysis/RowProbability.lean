module

public import Optimlib.Analysis.RowFamily
import Optimlib.Analysis.RowClearing
import Optimlib.Analysis.RowNumerator
import Optimlib.Analysis.PolynomialRestriction

@[expose] public section

set_option autoImplicit false

namespace Optimlib.AuxiliaryRows.RationalFamily

open Finset PolynomialCount MvPolynomial Real
open scoped Classical BigOperators RealInnerProductSpace

variable {σ κ Ω : Type} [Fintype σ] [Fintype κ] [DecidableEq σ]
  {S : Finset σ} {U : ℕ → Finset σ} {M L m D c : ℕ} {W R : ℝ} {p ρ : ℕ → ℝ}
  (a : RationalFamily σ κ S U M L D c)

local notation "B" => ((L + 1) * D)
local notation "b" => (2 * (c + 1))
local notation "I" => Option (Fin M ⊕ Fin M)

theorem exists_chart (hD : 1 ≤ D) {s : Set (σ → ℝ)} (hs : s.Finite)
    (h : ∀ x ∈ s, a.Valid x ∧ Domain L R ρ a.vector x) :
    ∃ (K : Set (σ → ℝ)) (e : Chart σ I (↥K) S B b),
      e.coord = Subtype.val ∧ s ⊆ K ∧ ∀ x ∈ K, a.Valid x ∧ Domain L R ρ a.vector x := by
  have hB : L * D ≤ B := Nat.mul_le_mul_right _ (Nat.le_succ _)
  let q (j : Fin M) := ∏ i ∈ Icc 1 L, a.den i j
  have hq j : weightedTotalDegree (blockWeight S B) (q j) ≤ B :=
    (wt_denominator (fun i => a.den i j) (fun i hi => a.den_degree i hi j)).trans hB
  choose g hg he using fun j => exists_cleared_domain hB (fun i => a.num i j)
    (fun i => a.den i j) (fun i hi => a.num_degree i hi j)
    (fun i hi => a.den_degree i hi j) ρ R
  have iff (x : σ → ℝ) : (∀ i, eval x (g i) ≤ 0 ∧ eval x (q i) ≠ 0) ↔
      a.Valid x ∧ Domain L R ρ a.vector x := by
    rw [valid_iff]
    exact ⟨fun h => ⟨fun i => (h i).2, fun i => (he _ _ (h i).2).mp (h i).1⟩,
      fun h i => ⟨(he _ _ (h.1 i)).mpr (h.2 i), h.1 i⟩⟩
  obtain ⟨K, e, he', hs', hh⟩ := exists_restriction S (by change 0 < B; positivity : 1 ≤ B) (by omega : 2 ≤ b)
    g q hg hq hs fun x hx => (iff x).mpr (h x hx)
  exact ⟨K, e, he', hs', fun x hx => (iff x).mp (hh x hx)⟩

def candidateCount (M L D c k d : ℕ) : ℕ :=
  listBound ((L + 1) * D) (2 * (2 * (c + 1) + 1)) k d (2 * M + 2)

theorem candidateCount_le {k d n A b₀ : ℕ} (hm : 1 ≤ M)
    (hd : d ≤ b₀ * M) (hn : (L + 1) * D ≤ n ^ A) :
    (candidateCount M L D c k d : ℝ) ^ L * exp (38 * M * L) ≤
      (n : ℝ) ^ (A * k * L) * exp ((42 + (8 * c + 16) * b₀) * M * L) := by
  have hdim : (d : ℝ) ≤ b₀ * (M : ℝ) := by exact_mod_cast hd
  have hm' : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  let e := 2 * M + 2 + (2 * (2 * (c + 1) + 1) + 2) * (2 * d)
  have he : (e : ℝ) ≤ (4 + (8 * c + 16) * b₀) * M := by
    dsimp [e]
    push_cast
    linarith only [hm', mul_le_mul_of_nonneg_left hdim
      (by positivity : 0 ≤ 8 * (c : ℝ) + 16)]
  have ht : (2 : ℝ) ^ e ≤ exp ((4 + (8 * c + 16) * b₀) * M) := by
    have h : 2 ≤ exp 1 := by linarith only [add_one_le_exp (1 : ℝ)]
    refine (pow_le_pow_left₀ (by norm_num) h e).trans ?_
    rwa [← exp_natCast_mul, mul_one, exp_le_exp]
  have hcnt : (candidateCount M L D c k d : ℝ) ≤
      (n : ℝ) ^ (A * k) * exp ((4 + (8 * c + 16) * b₀) * M) := by
    unfold candidateCount listBound
    rw [← mul_assoc, ← pow_add, mul_comm, Nat.cast_mul, pow_mul]
    exact mul_le_mul (by exact_mod_cast Nat.pow_le_pow_left hn k)
      (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact ht) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcnt L) (exp_pos _).le).trans ?_
  rw [mul_pow, pow_mul (n : ℝ) (A * k), mul_assoc, ← exp_natCast_mul, ← exp_add]
  exact le_of_eq (congrArg (_ * ·) (congrArg exp (by ring)))

variable [Fintype Ω] [Nonempty Ω] [NeZero M] {z : Fin M → Ω → EuclideanSpace ℝ κ}

omit [Fintype σ] [Fintype Ω] [Nonempty Ω] [NeZero M] in
private theorem ratio {K : Set (σ → ℝ)} (e : Chart σ I (↥K) S B b) (he : e.coord = Subtype.val)
    (ha : ∀ x ∈ K, a.Valid x ∧ Domain L R ρ a.vector x)
    (i : ℕ) (hi : i ∈ Icc 1 L) (j : Fin M) (v : EuclideanSpace ℝ κ) :
    e.Ratio (U i) (fun θ => ⟪a.vector i θ.val j, v⟫) := by
  obtain ⟨r, hr, hu, heq⟩ := exists_numerator (a.num i j) (a.num_degree i hi j) (a.num_vars i hi j) v
  refine ⟨r, a.den i j, hr.trans (Nat.mul_le_mul_left _ (by omega)), ?_, hu, a.den_vars i hi j, ?_⟩
  · refine (a.den_degree i hi j).trans ?_
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (by omega))
  intro θ
  rw [he]
  exact ⟨(ha θ.val θ.property).1 i hi j, heq _ _⟩

/-- Tang and Lim, arXiv:2612.27844, Appendix D, Lemma 14, (113)–(122). -/
theorem target_le (hD : 1 ≤ D) (hW : 2 ≤ W) (hm : 1 ≤ m) (hR : W ^ m ≤ R)
    (hL : 1 ≤ L) (hL' : (L : ℝ) ≤ W ^ m) (hp : Schedule L p) (hmin : (W ^ m)⁻¹ ≤ p L)
    (hρ : ∀ h ∈ Icc 1 L, 0 < ρ h) (hmono : AntitoneOn ρ (Set.Icc 1 L))
    (hz : ∀ j x, ‖z j x‖ ≤ R) :
    (𝔼 x, if Target L R p ρ a.coefficients z x then (1 : ℝ) else 0) ≤
      (candidateCount M L D c S.card (Fintype.card σ) : ℝ) ^ L * exp (38 * M * L) *
      ∏ i ∈ Icc 1 L, (p i / p (i-1)) ^ (M - (U i).card) := by
  obtain ⟨s, hs, ha, hf⟩ := a.finite_parameters (hW.trans ((le_self_pow₀
    (one_lt_two.trans_le hW).le (Nat.ne_of_gt hm)).trans hR)) (hL'.trans hR) hρ hmono p z
  obtain ⟨K, e, he, hs', ha'⟩ := a.exists_chart hD hs ha
  have H := target_le_of_ratios (U := U) (a := fun i (x : ↥K) => a.vector i x.val)
    e (by change 0 < B; positivity) hW hm hR hL hL' hp hmin hρ hmono hz (fun x => (ha' x.val x.property).2)
    (fun i hi _ j x => a.ratio e he ha' i hi j (z j x))
  have hcount : e.slots = candidateCount M L D c S.card (Fintype.card σ) := by
    simp only [Chart.slots, candidateCount, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
      two_mul M, Nat.add_assoc]
  rw [hcount] at H
  refine le_trans (expect_le_expect fun x _ => ?_) H
  split
  · rename_i h
    exact (ite_eq_left (hf K hs' x h)).ge
  · split <;> simp

end Optimlib.AuxiliaryRows.RationalFamily
