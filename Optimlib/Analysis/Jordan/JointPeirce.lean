/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.Peirce
public import Optimlib.Analysis.Jordan.SpectralIdempotents

/-!
# Joint Peirce decomposition

For a complete system of orthogonal idempotents, the multiplication operators commute.
Their pairwise products give the off-diagonal components. The diagonal spaces need
not be lines: this decomposition does not require primitive idempotents.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.IsJordanProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {prod : E → E → E} {e : E} (h : IsJordanProduct prod e)
  {ι : Type*} [DecidableEq ι] {c : ι → E} {i j k l : ι} {x y : E}

/-- Each occurrence of `k` in the pair contributes half the weight. -/
noncomputable def peirceWeight (i j k : ι) : ℝ :=
  (if k = i then (1 : ℝ) else 0) / 2 + (if k = j then (1 : ℝ) else 0) / 2

/-- The joint eigenspace indexed by the unordered pair `i, j`, allowing `i = j`. -/
noncomputable def jointPeirce (c : ι → E) (i j : ι) : Submodule ℝ E :=
  ⨅ k, h.peirce (c k) (peirceWeight i j k)

theorem mem_jointPeirce : x ∈ h.jointPeirce c i j ↔ ∀ k, prod (c k) x = peirceWeight i j k • x := by
  simp only [jointPeirce, Submodule.mem_iInf, h.mem_peirce]

theorem jointPeirce_comm (c : ι → E) (i j : ι) : h.jointPeirce c i j = h.jointPeirce c j i := by
  simp only [jointPeirce, peirceWeight, add_comm]

/-- Distinct unordered pairs are orthogonal, even if the spectral coefficients coincide. -/
theorem jointPeirce_orthogonal (hne : ¬ (i = k ∧ j = l ∨ i = l ∧ j = k))
    (hx : x ∈ h.jointPeirce c i j) (hy : y ∈ h.jointPeirce c k l) : ⟪x, y⟫ = 0 := by
  by_contra hxy
  have hw (m : ι) : peirceWeight i j m = peirceWeight k l m := by
    by_contra hm
    exact hxy (h.peirce_orthogonal hm (h.mem_peirce.mpr (h.mem_jointPeirce.mp hx m))
      (h.mem_peirce.mpr (h.mem_jointPeirce.mp hy m)))
  apply hne
  by_cases hik : i = k
  · refine Or.inl ⟨hik, ?_⟩
    by_contra hjl
    have := hw j
    norm_num [peirceWeight, hik, hjl] at this
  by_cases hil : i = l
  · refine Or.inr ⟨hil, ?_⟩
    by_contra hjk
    have := hw j
    norm_num [peirceWeight, hil, hjk] at this
  have := hw i
  simp [peirceWeight, hik, hil] at this
  split at this <;> norm_num at this

/-- Multiplication by an expansion acts by the mean of the two coefficients. -/
theorem prod_sum_jointPeirce [Fintype ι] (a : ι → ℝ) (hx : x ∈ h.jointPeirce c i j) :
    prod (∑ k, a k • c k) x = ((a i + a j) / 2) • x := by
  rw [← h.leftMul_apply, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, leftMul_apply, h.mem_jointPeirce.mp hx,
    ← mul_smul, ← Finset.sum_smul]
  simp [peirceWeight, mul_add, ← mul_div_assoc, mul_ite, Finset.sum_add_distrib,
    ← Finset.sum_div, add_div]

variable {h} [Fintype ι]

/-- The other idempotents annihilate the entire weight-one space. -/
theorem SpectralIdempotents.jointPeirce_diag (hc : h.SpectralIdempotents c) (i : ι) :
    h.jointPeirce c i i = h.peirce (c i) 1 := by
  ext x
  rw [h.mem_jointPeirce]
  constructor
  · intro hx
    simpa only [peirceWeight, add_halves, h.mem_peirce, ite_true] using hx i
  · intro hx k
    by_cases hki : k = i
    · simpa only [peirceWeight, hki, add_halves, ite_true] using h.mem_peirce.mp hx
    · simpa [peirceWeight, hki] using h.prod_peirce_zero_one (hc.idem i)
        (h.mem_peirce_zero.mpr (hc.orthogonal (Ne.symm hki))) hx

/-- For distinct indices, just the two half-weight conditions suffice. -/
theorem SpectralIdempotents.jointPeirce_offDiag (hc : h.SpectralIdempotents c) (hij : i ≠ j) :
    h.jointPeirce c i j = h.peirce (c i) (1 / 2) ⊓ h.peirce (c j) (1 / 2) := by
  ext x
  rw [h.mem_jointPeirce, Submodule.mem_inf, h.mem_peirce, h.mem_peirce]
  constructor
  · intro hx
    exact ⟨by simpa [peirceWeight, hij] using hx i, by simpa [peirceWeight, hij.symm] using hx j⟩
  · rintro ⟨hi, hj⟩ k
    by_cases hki : k = i
    · simpa [peirceWeight, hki, hij] using hi
    by_cases hkj : k = j
    · simpa [peirceWeight, hkj, hij.symm] using hj
    have hidem : prod (c i + c j) (c i + c j) = c i + c j := by
      rw [h.add_left, h.add_right, h.add_right, hc.idem, hc.idem, hc.orthogonal hij,
        hc.orthogonal hij.symm, add_zero, zero_add]
    have hzero : c k ∈ h.peirce (c i + c j) 0 := by
      rw [h.mem_peirce_zero, h.add_left, hc.orthogonal (Ne.symm hki),
        hc.orthogonal (Ne.symm hkj), zero_add]
    have hone : x ∈ h.peirce (c i + c j) 1 := by
      rw [h.mem_peirce_one, h.add_left, hi, hj, ← add_smul, add_halves, one_smul]
    simpa [peirceWeight, hki, hkj] using h.prod_peirce_zero_one hidem hzero hone

/-- The weight-one projection at `u` commutes with `L(v)` and has image killed by `L(v)`.
Thus `L(u)L(v)` takes values of weight one half at `u`. -/
private theorem prod_prod_mem_half {u v : E} (hu : prod u u = u) (huv : prod u v = 0) (x : E) :
    prod u (prod v x) ∈ h.peirce u (1 / 2) := by
  have hv := h.mem_peirce_zero.mpr huv
  have hm := h.commute_of_mem_peirce hu (Or.inl rfl) hv
  have hp : Commute (h.peirceOne u) (h.leftMul v) :=
    ((hm.mul_left hm).smul_left (2 : ℝ)).sub_left hm
  have hz : h.peirceOne u (prod v x) = 0 :=
    (LinearMap.congr_fun hp.eq x).trans (h.prod_peirce_zero_one hu hv (h.peirceOne_mem hu x))
  change (2 : ℝ) • prod u (prod u (prod v x)) - prod u (prod v x) = 0 at hz
  rw [h.mem_peirce, one_div, eq_comm, inv_smul_eq_iff₀ (by norm_num)]
  exact (sub_eq_zero.mp hz).symm

/-- The two commuting multiplications isolate a single off-diagonal space. -/
theorem SpectralIdempotents.prod_prod_mem_jointPeirce (hc : h.SpectralIdempotents c)
    (hij : i ≠ j) (x : E) : prod (c i) (prod (c j) x) ∈ h.jointPeirce c i j := by
  rw [hc.jointPeirce_offDiag hij]
  refine ⟨prod_prod_mem_half (h := h) (hc.idem i) (hc.orthogonal hij) x, ?_⟩
  have hm := h.commute_of_mem_peirce (hc.idem i) (Or.inl rfl)
    (h.mem_peirce_zero.mpr (hc.orthogonal hij))
  rw [show prod (c i) (prod (c j) x) = prod (c j) (prod (c i) x) from LinearMap.congr_fun hm.eq x]
  exact prod_prod_mem_half (h := h) (hc.idem j) (hc.orthogonal hij.symm) x

/-- An explicit decomposition. Each off-diagonal pair occurs in both orders, each
with coefficient two, so its full projection is `4 L(c i) L(c j)`. -/
theorem SpectralIdempotents.jointPeirce_decomposition (hc : h.SpectralIdempotents c) (x : E) :
    ∑ i, ((∑ j ∈ Finset.univ.erase i, (2 : ℝ) • h.leftMul (c i) (h.leftMul (c j) x)) +
      h.peirceOne (c i) x) = x := by
  have total : ∑ i, h.leftMul (c i) x = x := by
    rw [← LinearMap.sum_apply, ← map_sum, hc.sum_eq, leftMul_apply, h.unit_left]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans total
  rw [← Finset.smul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i), ← map_sum, total, smul_sub]
  simp only [peirceOne, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp]
  rw [sub_add_sub_cancel, two_smul, add_sub_cancel_right]

/-- Prove an additive property on the whole space by checking the joint spaces. -/
theorem SpectralIdempotents.jointPeirce_induction (hc : h.SpectralIdempotents c)
    {P : E → Prop} (x : E) (hz : P 0) (ha : ∀ u v, P u → P v → P (u + v))
    (hj : ∀ (i j : ι) (u : E), u ∈ h.jointPeirce c i j → P u) : P x := by
  rw [← hc.jointPeirce_decomposition x]
  refine Finset.sum_induction _ P ha hz fun i _ => ha _ _ ?_ ?_
  · refine Finset.sum_induction _ P ha hz fun j hji => hj i j _ ?_
    exact Submodule.smul_mem _ _ (hc.prod_prod_mem_jointPeirce (Finset.mem_erase.mp hji).1.symm x)
  · apply hj i i
    rw [hc.jointPeirce_diag]
    exact h.peirceOne_mem (hc.idem i) x

/-- The joint Peirce spaces span the algebra, including when the index type is empty. -/
theorem SpectralIdempotents.mem_span_jointPeirce (hc : h.SpectralIdempotents c) (x : E) :
    x ∈ Submodule.span ℝ (⋃ i, ⋃ j, (h.jointPeirce c i j : Set E)) := by
  refine hc.jointPeirce_induction x (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) ?_
  intro i j u hu
  exact Submodule.subset_span (Set.mem_iUnion_of_mem i (Set.mem_iUnion_of_mem j hu))

end Optimlib.IsJordanProduct
