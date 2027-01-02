module

public import Optimlib.Cone.PositiveSemidefinite.TranslationStability
public import Optimlib.Analysis.RecordSchedule
import Optimlib.Analysis.RoundedBasis
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.AuxiliaryGrid

open Real Module RationalSubspace TranslationCount
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {E : Submodule ℝ (ι → ℝ)} {W : ℝ} {r n : ℕ}

local notation "X" => EuclideanSpace ℝ ι

noncomputable def column (z : ι → ℤ) : X := WithLp.toLp 2 (integerPoint z)

structure IsComplement (W : ℝ) (E : Submodule ℝ (ι → ℝ)) (b : Fin r → ι → ℤ) : Prop where
  size : r = Fintype.card ι - finrank ℝ E
  bound : ∀ i, ‖column (b i)‖ ≤ W ^ (0.08 : ℝ)
  lower : ∀ u : EuclideanSpace ℝ (Fin r), ‖u‖ ≤ ‖∑ i, u i • column (b i)‖
  span : Submodule.span ℝ (Set.range (column ∘ b)) =
    (E.map (EuclideanSpace.equiv ι ℝ).symm.toLinearMap)ᗮ

theorem IsComplement.orthogonal {b : Fin r → ι → ℤ} (h : IsComplement W E b)
    (i : Fin r) {x : X} (hx : x.ofLp ∈ E) : ⟪column (b i), x⟫ = 0 := by
  have hi : column (b i) ∈ Submodule.span ℝ (Set.range (column ∘ b)) :=
    Submodule.subset_span (Set.mem_range_self (f := column ∘ b) i)
  rw [h.span] at hi
  exact (Submodule.mem_orthogonal' _ _).mp hi x ⟨x.ofLp, hx, rfl⟩

theorem IsComplement.entry {b : Fin r → ι → ℤ} (h : IsComplement W E b) (i : Fin r) (j : ι) :
    |(b i j : ℝ)| ≤ W ^ (0.08 : ℝ) := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (column (b i)) j).trans (h.bound i)

private theorem room (hn : 2 ≤ n) (hw : (n : ℝ) ^ 100000 ≤ W) {p : ℕ} (hp : p ≤ n ^ 2)
    (hr : r ≤ p) :
    1 + ((r : ℝ) + 1) * ((p : ℝ) ^ 2 * (W ^ (1 / 100 : ℝ)) ^ (3 : ℕ)) ≤ W ^ (0.08 : ℝ) := by
  have h := scale_of_width hn hw
  have hw₀ := zero_lt_one.trans h.width
  let H := W ^ (1 / 100 : ℝ)
  have hH : 1 ≤ H := one_le_rpow h.width.le (by norm_num)
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hp' : (p : ℝ) ≤ (n : ℝ) ^ 20 :=
    (by exact_mod_cast hp : (p : ℝ) ≤ (n : ℝ) ^ 2).trans (pow_le_pow_right₀ hn₁ (by decide))
  have hr' : (r : ℝ) + 1 ≤ 2 * (n : ℝ) ^ 20 := by
    linarith only [one_le_pow₀ (n := 20) hn₁, hp', (Nat.cast_le.mpr hr : (r : ℝ) ≤ p)]
  have h₁ : 1 + ((r : ℝ) + 1) * (p : ℝ) ^ 2 ≤ H := by
    have hm := mul_le_mul hr' (pow_le_pow_left₀ (Nat.cast_nonneg _) hp' 2)
      (sq_nonneg _) (by positivity)
    have hn' : 1 ≤ ((n : ℝ) ^ 20) ^ 3 := one_le_pow₀ (one_le_pow₀ hn₁)
    linarith only [hm, hn', h.control]
  calc
    _ ≤ (1 + ((r : ℝ) + 1) * (p : ℝ) ^ 2) * H ^ 3 := by
      rw [add_mul 1, one_mul, mul_assoc]
      exact add_le_add (one_le_pow₀ hH) le_rfl
    _ ≤ H * H ^ 3 := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      unfold H
      rw [← rpow_mul_natCast hw₀.le]
      exact rpow_le_rpow_of_exponent_le h.width.le (by norm_num)

/-- Tang and Lim, arXiv:2612.27844, Lemma 10, (91a). -/
theorem exists_complement (hn : 2 ≤ n) (hw : (n : ℝ) ^ 100000 ≤ W)
    (hd : Fintype.card ι ≤ n ^ 2) (hE : IsRational E) (hs : Stable W E) :
    ∃ b : Fin (Fintype.card ι - finrank ℝ E) → ι → ℤ, IsComplement W E b := by
  let e := (EuclideanSpace.equiv ι ℝ).symm.toLinearEquiv
  let V := (E.map e.toLinearMap)ᗮ
  have hdim : finrank ℝ V = Fintype.card ι - finrank ℝ E := by
    have h := (E.map e.toLinearMap).finrank_add_finrank_orthogonal
    rw [e.finrank_map_eq, finrank_euclideanSpace] at h
    exact Nat.eq_sub_of_add_eq' h
  have hW := (scale_of_width hn hw).width
  have hW₀ := zero_lt_one.trans hW
  have h := exists_rounded_basis hdim (by positivity)
    (room hn hw hd (Nat.sub_le _ _)) (fun y : V => ∀ i, ∃ k : ℤ, y.val i = k)
  obtain ⟨y, hy, hz, hspan⟩ := h (by
    intro x
    obtain ⟨a, ha, he⟩ := hs.cover hE hW x.val
      (Submodule.starProjection_eq_self_iff.mpr x.property)
    exact ⟨⟨a, Submodule.starProjection_eq_self_iff.mp ha.residual_eq⟩, ha.1, he⟩)
  choose b hb using fun i => (hy i).1
  have hb' (i) : column (b i) = (y i).val := by ext j; exact (hb i j).symm
  refine ⟨b, rfl, fun i => by rw [hb']; exact (hy i).2, ?_, ?_⟩
  · intro u
    have ht := hz u
    rw [← Submodule.norm_coe, Submodule.coe_sum] at ht
    simpa only [hb', Submodule.coe_smul_of_tower] using ht
  rw [show column ∘ b = V.subtype ∘ y from funext hb', Set.range_comp, ← Submodule.map_span,
    hspan, Submodule.map_top, Submodule.range_subtype]

end Optimlib.AuxiliaryGrid

namespace Optimlib.ProfileRecord

open Module AuxiliaryGrid

theorem Scheduled.exists_complement {ι : Type*} [Fintype ι] {E : Submodule ℝ (ι → ℝ)}
    {v : EuclideanSpace ℝ ι} {W R B H z p K : ℝ} {T A n : ℕ} {F G : ℕ → ℝ}
    (h : Scheduled W R B H z p K T A F G v E)
    (hn : 2 ≤ n) (hw : (n : ℝ) ^ 100000 ≤ W) (hd : Fintype.card ι ≤ n ^ 2) :
    ∃ b : Fin (Fintype.card ι - finrank ℝ E) → ι → ℤ, IsComplement W E b :=
  AuxiliaryGrid.exists_complement hn hw hd h.choice.1.1 (fun U hle hU => h.extension U hU hle)

end Optimlib.ProfileRecord
