module

public import Optimlib.Analysis.RowProbability
import Optimlib.Analysis.FiniteProductLaw

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.AuxiliaryRows

open Finset MvPolynomial Real
open scoped Classical BigOperators RealInnerProductSpace

variable {σ κ Ω : Type} [Fintype κ] [Fintype Ω] [DecidableEq σ]
  {S : Finset σ} {U : ℕ → Finset σ} {M L m D c : ℕ} {W R : ℝ} {p ρ : ℕ → ℝ}

def WeightedTarget {Θ : Type} (L : ℕ) (R : ℝ) (p ρ : ℕ → ℝ)
    (a : ℕ → Θ → Fin M → EuclideanSpace ℝ κ) (z : Fin M → Ω → EuclideanSpace ℝ κ)
    (w : Fin M → Ω → ℝ) (x : Fin M → Ω) : Prop :=
  ∃ θ v, Close L R ρ a θ v ∧ (∀ j, |⟪v j, z j (x j)⟫| ≤ ρ L / 4) ∧
    ∀ j h, h ∈ Icc 1 L → (∑ y, if |⟪v j, z j y⟫| ≤ 5 * ρ h then w j y else 0) ≤ p h

namespace RationalFamily

variable (a : RationalFamily σ κ S U M L D c)

private def pad (hc : 1 ≤ c) (e : ℝ) : RationalFamily σ (Option κ) S U M L D c where
  num i j k := k.elim (C e * a.den i j) (a.num i j)
  den := a.den
  num_degree i hi j k := by
    cases k with
    | some k => exact a.num_degree i hi j k
    | none =>
      simp only [Option.elim_none, C_mul']
      exact (Finset.sup_mono support_smul).trans ((a.den_degree i hi j).trans
        ((Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans (Nat.le_mul_of_pos_right _ hc)))
  den_degree := a.den_degree
  num_vars i hi j k := by
    cases k with
    | some k => exact a.num_vars i hi j k
    | none => exact (vars_mul _ _).trans (union_subset (by simp) (a.den_vars i hi j))
  den_vars := a.den_vars

private def attach (b : ℝ) (v : EuclideanSpace ℝ κ) : EuclideanSpace ℝ (Option κ) :=
  WithLp.toLp 2 fun k => k.elim b v

private theorem norm_attach (v : EuclideanSpace ℝ κ) : ‖attach 0 v‖ = ‖v‖ := by
  simp [EuclideanSpace.norm_eq, Fintype.sum_option, attach]

private theorem norm_dummy : ‖attach 1 (0 : EuclideanSpace ℝ κ)‖ = 1 := by
  simp [EuclideanSpace.norm_eq, Fintype.sum_option, attach]

private theorem inner_attach (b : ℝ) (v z : EuclideanSpace ℝ κ) :
    ⟪attach b v, attach 0 z⟫ = ⟪v, z⟫ := by
  simp [PiLp.inner_apply, Fintype.sum_option, attach]

private theorem inner_dummy (b : ℝ) (v : EuclideanSpace ℝ κ) :
    ⟪attach b v, attach 1 0⟫ = b := by
  simp [PiLp.inner_apply, Fintype.sum_option, attach]

private theorem pad_close (hc : 1 ≤ c) (b : ℝ)
    {θ : {x // a.Valid x}} {v : Fin M → EuclideanSpace ℝ κ}
    (h : Close L R ρ a.coefficients θ v) :
    Close L R ρ (a.pad hc b).coefficients ⟨θ.val, θ.property⟩ (fun j => attach b (v j)) := by
  intro i hi j
  have he : (a.pad hc b).coefficients i ⟨θ.val, θ.property⟩ j - attach b (v j) =
      attach 0 (a.coefficients i θ j - v j) := by
    ext k
    cases k with
    | some k => rfl
    | none =>
      have hn := θ.property i hi j
      simp [pad, coefficients, vector, attach, mul_div_cancel_right₀ _ hn]
  rw [he, norm_attach]
  exact h i hi j

variable [Fintype σ] [NeZero M] {z : Fin M → Ω → EuclideanSpace ℝ κ}
  {w : Fin M → Ω → ℝ}

theorem weighted_target_le (hD : 1 ≤ D) (hc : 1 ≤ c)
    (hW : 2 ≤ W) (hm : 1 ≤ m) (hR : W ^ m ≤ R)
    (hL : 1 ≤ L) (hL' : (L : ℝ) ≤ W ^ m) (hp : Schedule L p) (hmin : (W ^ m)⁻¹ ≤ p L)
    (hρ : ∀ h ∈ Icc 1 L, 0 < ρ h) (hmono : AntitoneOn ρ (Set.Icc 1 L))
    (hz : ∀ j x, ‖z j x‖ ≤ R) (hw : ∀ j x, 0 ≤ w j x) (hs : ∀ j, ∑ x, w j x = 1) :
    (∑ x, if WeightedTarget L R p ρ a.coefficients z w x then ∏ j, w j (x j) else 0) ≤
      (candidateCount M L D c S.card (Fintype.card σ) : ℝ) ^ L * exp (38 * M * L) *
      ∏ i ∈ Icc 1 L, (p i / p (i-1)) ^ (M - (U i).card) := by
  apply product_le_of_uniform w hw hs
  intro N hN r hr
  let y (j : Fin M) (u : Fin N) := (r j u).elim (attach 1 0) fun x => attach 0 (z j x)
  have hy : ∀ j u, ‖y j u‖ ≤ R := by
    intro j u
    unfold y
    cases r j u with
    | none => exact (norm_dummy.trans_le ((one_le_pow₀ (one_le_two.trans hW)).trans hR))
    | some x => exact (norm_attach _).trans_le (hz j x)
  let b := 6 * ρ 1
  refine le_trans (expect_le_expect fun u _ => ?_)
    ((a.pad hc b).target_le hD hW hm hR hL hL' hp hmin hρ hmono hy)
  split
  · rename_i he
    obtain ⟨x, ⟨θ, v, hv, hx, hf⟩, hu⟩ := he
    refine (ite_eq_left ⟨_, _, a.pad_close hc b hv, ?_, ?_⟩).ge
    · intro j
      simpa only [y, hu, Option.elim_some, inner_attach] using hx j
    · intro j i hi
      refine le_trans (expect_le_expect fun t _ => ?_)
        ((expect_le_of_option (r j) (w j) (hr j) (fun x => |⟪v j, z j x⟫| ≤ 5 * ρ i)).trans (hf j i hi))
      split
      · rename_i ht
        refine (ite_eq_left ?_).ge
        unfold y at ht
        cases he : r j t with
        | some x =>
          exact ⟨x, rfl, by simpa only [he, Option.elim_some, inner_attach] using ht⟩
        | none =>
          have h1 := hρ 1 (mem_Icc.mpr ⟨le_rfl, hL⟩)
          have hi' := hmono ⟨le_rfl, hL⟩ (mem_Icc.mp hi) (mem_Icc.mp hi).1
          rw [he, Option.elim_none, inner_dummy, abs_of_pos (show 0 < b by unfold b; positivity)] at ht
          unfold b at ht
          linarith only [h1, hi', ht]
      · split <;> simp
  · split <;> simp

theorem weighted_target_le_of_size {n A k b₀ : ℕ} {d : ℕ → ℕ}
    (hD : 1 ≤ D) (hc : 1 ≤ c) (hn : 1 ≤ n) (hdeg : (L+1)*D ≤ n^A)
    (hcount : Fintype.card σ ≤ b₀ * M) (hk : S.card ≤ k)
    (hd : ∀ i ∈ Icc 1 L, (U i).card ≤ d i)
    (hW : 2 ≤ W) (hm : 1 ≤ m) (hR : W ^ m ≤ R)
    (hL : 1 ≤ L) (hL' : (L : ℝ) ≤ W ^ m) (hp : Schedule L p) (hmin : (W ^ m)⁻¹ ≤ p L)
    (hρ : ∀ h ∈ Icc 1 L, 0 < ρ h) (hmono : AntitoneOn ρ (Set.Icc 1 L))
    (hz : ∀ j x, ‖z j x‖ ≤ R) (hw : ∀ j x, 0 ≤ w j x) (hs : ∀ j, ∑ x, w j x = 1) :
    (∑ x, if WeightedTarget L R p ρ a.coefficients z w x then ∏ j, w j (x j) else 0) ≤
      (n : ℝ) ^ (A * k * L) * exp ((42 + (8 * c + 16) * b₀) * M * L) *
      ∏ i ∈ Icc 1 L, (p i / p (i-1)) ^ (M - d i) := by
  have hf (i) (hi : i ∈ Icc 1 L) : 0 ≤ p i / p (i-1) ∧ p i / p (i-1) ≤ 1 := by
    have hi' := hp.pos i hi
    have hh := (one_le_div hi').mp (ratio_ge hp hi)
    exact ⟨div_nonneg hi'.le (hi'.trans_le hh).le, (div_le_one (hi'.trans_le hh)).mpr hh⟩
  refine (a.weighted_target_le hD hc hW hm hR hL hL' hp hmin hρ hmono hz hw hs).trans ?_
  refine mul_le_mul ((candidateCount_le (NeZero.pos M) hcount hdeg).trans ?_)
    (prod_le_prod₀ (fun i hi => pow_nonneg (hf i hi).1 _) fun i hi =>
      pow_le_pow_of_le_one (hf i hi).1 (hf i hi).2 (Nat.sub_le_sub_left (hd i hi) M))
    (prod_nonneg fun i hi => pow_nonneg (hf i hi).1 _) (by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hn : 1 ≤ (n : ℝ))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk))) (exp_pos _).le

end RationalFamily

end Optimlib.AuxiliaryRows
