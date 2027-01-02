module

public import Optimlib.Analysis.RowLaw
import Optimlib.Analysis.RowThinning
public import Optimlib.Analysis.RowReindex

@[expose] public section

set_option autoImplicit false

namespace Optimlib.AuxiliaryRows.RationalFamily

open Finset Real
open scoped Classical BigOperators RealInnerProductSpace

variable {σ κ Ω : Type} [Fintype σ] [Fintype κ] [Fintype Ω] [DecidableEq σ]
  {S : Finset σ} {U : ℕ → Finset σ} {M L m D c : ℕ} {W R : ℝ} {p ρ : ℕ → ℝ}
  (a : RationalFamily σ κ S U M L D c)
  {z : Fin M → Ω → EuclideanSpace ℝ κ} {w : Fin M → Ω → ℝ}

omit [Fintype σ] in
theorem weighted_reindex {r : ℕ} {t : ℕ → ℕ}
    (hr : 1 ≤ r) (hr' : r ≤ L) (ht : ∀ i ∈ Icc 1 r, t i ∈ Icc 1 L)
    (hmono : AntitoneOn ρ (Set.Icc 1 L)) {x : Fin M → Ω}
    (hx : WeightedTarget L R p ρ a.coefficients z w x) :
    WeightedTarget r R (p ∘ t) (ρ ∘ t) (a.reindex hr' ht).coefficients z w x := by
  obtain ⟨θ, v, hv, hz, hf⟩ := hx
  refine ⟨⟨_, a.valid_reindex hr' ht θ.property⟩, v, fun i hi => hv _ (ht i hi), ?_,
    fun j i hi => hf j _ (ht i hi)⟩
  have hh := mem_Icc.mp (ht r (mem_Icc.mpr ⟨hr, le_rfl⟩))
  exact fun j => (hz j).trans (div_le_div_of_nonneg_right
    (hmono hh ⟨hr.trans hr', le_rfl⟩ hh.2) (by norm_num))

private theorem overhead {r n A k b₀ : ℕ} (hn : 1 ≤ n) (hr : r ≤ L) :
    (n : ℝ) ^ (A * (k * L) * r) * exp ((42 + (8 * c + 16) * (↑(b₀ * L : ℕ) : ℝ)) * M * r) *
      exp (4 * M * (L : ℝ) ^ 2) ≤
    (n : ℝ) ^ (A * k * L ^ 2) * exp ((46 + (8 * c + 16) * b₀) * M * (L : ℝ) ^ 2) := by
  rw [mul_assoc, ← exp_add]
  refine mul_le_mul ?_ (exp_monotone ?_) (exp_pos _).le (by positivity)
  · refine pow_le_pow_right₀ (by exact_mod_cast hn) ?_
    rw [← Nat.mul_assoc A, sq, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hr
  · push_cast
    have hr' : (r : ℝ) ≤ L := by exact_mod_cast hr
    have hL : (L : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide) _
    have h₁ := mul_le_mul_of_nonneg_left hr'
      (by positivity : 0 ≤ (42 + (8 * (c : ℝ) + 16) * (b₀ * (L : ℝ))) * M)
    linarith only [h₁, mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg M)]

/-- Tang and Lim, arXiv:2612.27844, Appendix D, (111)–(114). -/
theorem block_target_le [NeZero M] {n A k b₀ : ℕ} {d : ℕ → ℕ}
    (hD : 1 ≤ D) (hc : 1 ≤ c) (hn : 1 ≤ n) (hdeg : (L + 1)^2 * D ≤ n^A)
    (hcount : Fintype.card σ ≤ b₀ * L * M) (hk : S.card ≤ k * L)
    (hd : ∀ i ∈ Icc 1 L, (U i).card ≤ d i)
    (hW : 2 ≤ W) (hm : 1 ≤ m) (hR : W ^ m ≤ R)
    (hL : 1 ≤ L) (hL' : (L : ℝ) ≤ W ^ m) (hzero : p 0 = 1)
    (hhalf : p 1 ≤ 1 / 2) (hp : AntitoneOn p (Set.Icc 0 L)) (hmin : (W ^ m)⁻¹ ≤ p L)
    (hρ : ∀ h ∈ Icc 1 L, 0 < ρ h) (hmono : AntitoneOn ρ (Set.Icc 1 L))
    (hz : ∀ j x, ‖z j x‖ ≤ R) (hw : ∀ j x, 0 ≤ w j x) (hs : ∀ j, ∑ x, w j x = 1) :
    (∑ x, if WeightedTarget L R p ρ a.coefficients z w x then ∏ j, w j (x j) else 0) ≤
      (n : ℝ) ^ (A * k * L ^ 2) * exp ((46 + (8 * c + 16) * b₀) * M * (L : ℝ) ^ 2) *
      ∏ i ∈ Icc 1 L, (p i / p (i-1)) ^ (M - d i) := by
  have hpos : 0 < p L := lt_of_lt_of_le (by have : 0 < W := zero_lt_two.trans_le hW; positivity) hmin
  obtain ⟨r, t, hr, hr', -, ht, ht', hsch, hmul⟩ := exists_thinning hL hzero hpos hhalf hp
  have hdeg' : (r + 1) * ((L+1)*D) ≤ n^A := by
    rw [sq, mul_assoc] at hdeg
    exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ hr')).trans hdeg
  have hrho : AntitoneOn (ρ ∘ t) (Set.Icc 1 r) := by
    intro i hi j hj hij
    exact hmono (mem_Icc.mp (ht' i (mem_Icc.mpr hi))) (mem_Icc.mp (ht' j (mem_Icc.mpr hj)))
      (ht.monotoneOn ⟨Nat.zero_le _, hi.2⟩ ⟨Nat.zero_le _, hj.2⟩ hij)
  have hmin' : (W ^ m)⁻¹ ≤ (p ∘ t) r := by
    have hh := (mem_Icc.mp (ht' r (mem_Icc.mpr ⟨hr, le_rfl⟩))).2
    exact hmin.trans (hp ⟨Nat.zero_le _, hh⟩ ⟨Nat.zero_le _, le_rfl⟩ hh)
  have h := (a.reindex hr' ht').weighted_target_le_of_size (d := d ∘ t)
    (by change 0 < _; positivity) hc hn hdeg' hcount hk
    (fun i hi => hd _ (ht' i hi)) hW hm hR hr ((Nat.cast_le.mpr hr').trans hL') hsch hmin'
    (fun i hi => hρ _ (ht' i hi)) hrho hz hw hs
  refine le_trans (sum_le_sum fun x _ => ?_) (h.trans ?_)
  · split
    · rename_i hx
      exact (ite_eq_left (a.weighted_reindex hr hr' ht' hmono hx)).ge
    · split
      · exact prod_nonneg fun j _ => hw _ _
      · exact le_rfl
  refine (mul_le_mul_of_nonneg_left (hmul M d) (by positivity)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (overhead hn hr') (prod_nonneg fun i hi => ?_)
  have hi' := (mem_Icc.mp hi).2
  have hh j (hj : j ≤ L) := hpos.trans_le (hp ⟨Nat.zero_le _, hj⟩ ⟨Nat.zero_le _, le_rfl⟩ hj)
  exact pow_nonneg (div_nonneg (hh i hi').le (hh _ (by omega)).le) _

end Optimlib.AuxiliaryRows.RationalFamily
