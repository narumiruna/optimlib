module

public import Optimlib.Analysis.HeightRange
import Optimlib.Analysis.HeightStep
import Optimlib.Analysis.IntegerFibers
import Optimlib.Analysis.RationalKernel
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Finset Module PenalizedMinimizer

variable {ι α : Type*} [Fintype ι]

local notation "Space" => Submodule ℝ (ι → ℝ)
local notation "Form" => (ι → ℝ) →ₗ[ℝ] ℝ

structure IntegerSlab (E : Space) (f : α → Form) (s : Finset α)
    (v : EuclideanSpace ℝ ι) (L c δ : ℝ) : Prop where
  integral : ∀ i ∈ s, ∀ z : ι → ℤ, integerPoint z ∈ E → ∃ j : ℤ, f i (integerPoint z) = (j : ℝ)
  bound : ∀ i ∈ s, ∀ x ∈ E, |f i x| ≤ L * ‖WithLp.toLp 2 x‖
  separate : ∀ i ∈ s, ∀ j ∈ s, Set.EqOn (f i) (f j) (E : Set (ι → ℝ)) → i = j
  fit : ∃ x ∈ E, L * ‖v - WithLp.toLp 2 x‖ ≤ δ ∧ ∀ i ∈ s, |f i x - c| ≤ δ

variable {E F : Submodule ℝ (ι → ℝ)} {s : Finset α} {f : α → (ι → ℝ) →ₗ[ℝ] ℝ}
  {v : EuclideanSpace ℝ ι} {L c δ : ℝ}

omit [Fintype ι] in
private theorem adjust_mem (g : Form) {z : ι → ℝ} (hz : z ∈ E) (hg : g z ≠ 0)
    {x : ι → ℝ} (hx : x ∈ E) : x - (g x / g z) • z ∈ E ⊓ LinearMap.ker g := by
  exact ⟨E.sub_mem hx (E.smul_mem _ hz), LinearMap.mem_ker.mpr (by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hg, sub_self])⟩

theorem IntegerSlab.restrict_pair (h : IntegerSlab E f s v L c δ)
    (hL : 1 ≤ L) (hE : IsRational E) {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    let F := E ⊓ LinearMap.ker (f i - f j)
    IsRational F ∧ finrank ℝ F + 1 = finrank ℝ E ∧
      ∃ t : Finset α, (s.card : ℝ) ≤ 4 * L * (height E / height F) * t.card ∧
        (∀ r ∈ s, ∃ k ∈ t, Set.EqOn (f k) (f r) (F : Set (ι → ℝ))) ∧
        IntegerSlab F f t v L c (4 * L * (height E / height F) * δ) := by
  let g := f i - f j
  have gint (z : ι → ℤ) (hz : integerPoint z ∈ E) : ∃ k : ℤ, g (integerPoint z) = (k : ℝ) := by
    obtain ⟨a, ha⟩ := h.integral i hi z hz
    obtain ⟨b, hb⟩ := h.integral j hj z hz
    exact ⟨a - b, by rw [Int.cast_sub, ← ha, ← hb]; rfl⟩
  have hne : ∃ x ∈ E, g x ≠ 0 := by
    by_contra! hn
    exact hij (h.separate i hi j hj fun x hx => sub_eq_zero.mp (hn x hx))
  let F := E ⊓ LinearMap.ker g
  have hle : F ≤ E := inf_le_left
  obtain ⟨hF, hr⟩ := hE.inf_ker gint hne
  obtain ⟨z, hz, hz', y, hy, hw⟩ := exists_transverse hE hF hle hr
  let w := integerPoint z - y
  have hwE : w ∈ E := E.sub_mem hz (hle hy)
  have hgz : g (integerPoint z) ≠ 0 := fun he => hz' ⟨hz, LinearMap.mem_ker.mpr he⟩
  have hgw : 1 ≤ |g w| := by
    unfold w
    rw [map_sub, LinearMap.mem_ker.mp hy.2, sub_zero]
    obtain ⟨k, hk⟩ := gint z hz
    rw [hk] at hgz ⊢
    exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.mp hgz)
  let d := height E / height F
  have hdiff (r) (hr : r ∈ s) (t) (ht : t ∈ s) : |f r w - f t w| ≤ 2 * L * d := by
    refine (abs_sub _ _).trans ?_
    simpa only [show ‖WithLp.toLp 2 w‖ = d from hw, ← two_mul, mul_assoc] using
      add_le_add (h.bound r hr w hwE) (h.bound t ht w hwE)
  have hσ := hgw.trans (hdiff i hi j hj)
  let a := fun r => (f r).domRestrict F
  let u := fun r => f r (integerPoint z)
  have heq {r t} (ha : a r = a t) {x} (hx : x ∈ F) : f r x = f t x :=
    DFunLike.congr_fun ha (⟨x, hx⟩ : F)
  have hdiam : ∀ r ∈ s, ∀ t ∈ s, a r = a t → |u r - u t| ≤ 2 * L * d := by
    intro r hr t ht ha
    simpa only [w, map_sub, heq ha hy, sub_sub_sub_cancel_right] using hdiff r hr t ht
  have hinj : ∀ r ∈ s, ∀ t ∈ s, a r = a t → u r = u t → r = t := by
    intro r hr t ht ha hu
    refine h.separate r hr t ht fun x hx => ?_
    have he := heq ha (adjust_mem g hz hgz hx)
    change f r (integerPoint z) = f t (integerPoint z) at hu
    simpa only [map_sub, map_smul, hu, sub_left_inj] using he
  obtain ⟨t, hts, ht, hcard, hrep⟩ := exists_representatives_of_integer_fibers s a u hσ
    (fun r hr => h.integral r hr z hz) hdiam hinj
  refine ⟨hF, hr, t, ?_, ?_, fun r hr z' hz' => h.integral r (hts hr) z' (hle hz'),
    fun r hr x hx => h.bound r (hts hr) x (hle hx), ?_, ?_⟩
  · change (s.card : ℝ) ≤ 4 * L * d * t.card
    linarith only [hcard]
  · intro r hr
    obtain ⟨k, hk, hkr⟩ := hrep r hr
    exact ⟨k, hk, fun _ hx => heq hkr hx⟩
  · intro r hr k hk h₁
    exact ht hr hk (LinearMap.ext fun x => h₁ x.property)
  obtain ⟨x, hx, hxv, hfit⟩ := h.fit
  have hL₀ := zero_le_one.trans hL
  have hδ := (mul_nonneg hL₀ (norm_nonneg _)).trans hxv
  have hgx : |g x / g w| ≤ 2 * δ := by
    rw [abs_div]
    refine (div_le_self (abs_nonneg _) hgw).trans ?_
    rw [two_mul]
    exact (abs_sub_le (f i x) c (f j x)).trans (add_le_add (hfit i hi)
      ((abs_sub_comm _ _).le.trans (hfit j hj)))
  have hgw' := (abs_pos.mp (zero_lt_one.trans_le hgw))
  let b := (g x / g w) • w
  have hb : b ∈ E := E.smul_mem _ hwE
  have hδ' : δ + L * ‖WithLp.toLp 2 b‖ ≤ 4 * L * (height E / height F) * δ := by
    have hb' : ‖WithLp.toLp 2 b‖ ≤ 2 * δ * d := by
      unfold b
      rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hgx (norm_nonneg _)).trans_eq (by rw [hw])
    change δ + L * _ ≤ 4 * L * d * δ
    linarith only [mul_le_mul_of_nonneg_left hb' hL₀, mul_le_mul_of_nonneg_right hσ hδ]
  refine ⟨x - b, adjust_mem g hwE hgw' hx, ?_, fun r hr => ?_⟩
  · rw [WithLp.toLp_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hL₀).trans ?_
    rw [mul_add]
    exact (add_le_add_left hxv _).trans hδ'
  · rw [map_sub, sub_right_comm]
    exact (abs_sub _ _).trans ((add_le_add (hfit r (hts hr)) (h.bound r (hts hr) b hb)).trans hδ')

theorem IntegerSlab.exists_subspace (h : IntegerSlab E f s v L c δ)
    (hL : 1 ≤ L) (hE : IsRational E) :
    ∃ F : Space, IsRational F ∧ F ≤ E ∧ (1 < s.card → finrank ℝ F < finrank ℝ E) ∧
      (s.card : ℝ) * height F ≤ (4 * L) ^ (finrank ℝ E - finrank ℝ F) * height E ∧
      distance v F * height F ≤ (4 * L) ^ (finrank ℝ E - finrank ℝ F) * height E * δ := by
  have hL₀ := zero_le_one.trans hL
  induction hk : finrank ℝ E using Nat.strong_induction_on generalizing E s δ with
  | ind k ih =>
    have hD := zero_lt_one.trans_le (one_le_height E)
    by_cases hs : 1 < s.card
    · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hs
      obtain ⟨hu, hr, t, hst, -, ht⟩ := h.restrict_pair hL hE hi hj hij
      set U := E ⊓ LinearMap.ker (f i - f j)
      have hle : U ≤ E := inf_le_left
      have hr' : finrank ℝ U < k := by omega
      obtain ⟨F, hF, hFU, -, hc, hd⟩ := ih _ hr' ht hu rfl
      have hUF := Submodule.finrank_mono hFU
      have hU := zero_lt_one.trans_le (one_le_height U)
      have hF₀ := zero_lt_one.trans_le (one_le_height F)
      have he : k - finrank ℝ F = finrank ℝ U - finrank ℝ F + 1 := by omega
      refine ⟨F, hF, hFU.trans hle, fun _ => hUF.trans_lt hr', ?_, ?_⟩
      · rw [he, pow_succ]
        refine (mul_le_mul_of_nonneg_right hst hF₀.le).trans ?_
        rw [mul_assoc (4 * L * _)]
        refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_
        field_simp
      · rw [he, pow_succ]
        exact hd.trans_eq (by field_simp)
    · refine ⟨E, hE, le_rfl, fun h' => (hs h').elim, ?_, ?_⟩
      · rw [hk, Nat.sub_self, pow_zero, one_mul]
        exact mul_le_of_le_one_left hD.le (by exact_mod_cast le_of_not_gt hs)
      · obtain ⟨x, hx, hfit, -⟩ := h.fit
        have hdist : distance v E ≤ δ := HeightRange.approximates_iff_distance_le.mp
          ⟨x, hx, (le_mul_of_one_le_left (norm_nonneg _) hL).trans hfit⟩
        rw [hk, Nat.sub_self, pow_zero, one_mul, mul_comm (height E)]
        exact mul_le_mul_of_nonneg_right hdist hD.le

end Optimlib.RationalSubspace
