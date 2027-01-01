module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

set_option autoImplicit false

namespace Optimlib.ShiftedGaussian

open Matrix Finset

private theorem schur_split {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : Unit ⊕ κ ≃ ι) {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (hd : ∀ i, Q i i ≤ 1) :
    ∃ (a : ℝ) (R : Matrix κ κ ℝ) (w : (κ → ℝ) → ℝ),
      0 < a ∧ a ≤ 1 ∧ R.PosDef ∧ (∀ i, R i i ≤ 1) ∧ Q.det = a * R.det ∧
      ∀ x : ι → ℝ, let y := fun i => x (e (.inr i))
        x ⬝ᵥ (Q *ᵥ x) = a * (x (e (.inl ())) + w y) ^ 2 + y ⬝ᵥ (R *ᵥ y) := by
  let M := Q.submatrix e e
  let A := M.toBlocks₁₁
  let B := M.toBlocks₁₂
  let D := M.toBlocks₂₂
  have hM : M.PosDef := hQ.submatrix e.injective
  have hA : A.PosDef := hM.submatrix Sum.inl_injective
  let := hA.isUnit.invertible
  have hB : Bᴴ = M.toBlocks₂₁ := by
    ext i j
    exact hM.isHermitian.apply (.inr i) (.inl j)
  have hblock : fromBlocks A B Bᴴ D = M := by
    rw [hB]
    exact fromBlocks_toBlocks M
  let R := D - Bᴴ * A⁻¹ * B
  have hdet : Q.det = A () () * R.det := by
    rw [← det_submatrix_equiv_self e Q]
    change M.det = _
    rw [← hblock, det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_unique]
  have hR : R.PosSemidef := (hA.fromBlocks₁₁ B D).mp (hblock.symm ▸ hM.posSemidef)
  refine ⟨A () (), R, fun y => ((A⁻¹ * B) *ᵥ y) (), hA.diag_pos, hd _,
    hR.posDef_iff_det_ne_zero.mpr ?_, ?_, hdet, ?_⟩
  · intro hz
    exact hQ.det_pos.ne' (by rw [hdet, hz, mul_zero])
  · intro i
    exact (sub_le_self (D i i)
      (hA.inv.posSemidef.conjTranspose_mul_mul_same B).diag_nonneg).trans (hd _)
  intro x y
  have hreindex : x ⬝ᵥ (Q *ᵥ x) = (x ∘ e) ⬝ᵥ (M *ᵥ (x ∘ e)) := by
    simp only [M, submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm,
      Function.comp_id, ← dotProduct_comp_equiv_symm]
  have hs := schur_complement_eq₁₁ B D ((x ∘ e) ∘ Sum.inl) y hA.isHermitian
  simp only [star_trivial, ← dotProduct_mulVec, hblock] at hs
  rw [hreindex, ← Sum.elim_comp_inl_inr (x ∘ e)]
  refine hs.trans ?_
  congr 1
  simp only [dotProduct, mulVec, Fintype.sum_unique, Pi.add_apply, Function.comp_apply]
  rw [sq, mul_left_comm]

private theorem sum_fibers_le {α β : Type*} [DecidableEq β] (Z : Finset α)
    (p : α → β) (k : α → ℤ) (hinj : ∀ x y, p x = p y → k x = k y → x = y)
    (f : β → ℤ → ℝ) (g : β → ℝ) {b : ℝ}
    (hf : ∀ y (s : Finset ℤ), ∑ i ∈ s, f y i ≤ b) (hg : ∀ y, 0 ≤ g y) :
    ∑ x ∈ Z, f (p x) (k x) * g (p x) ≤ b * ∑ y ∈ Z.image p, g y := by
  rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem p hx), mul_sum]
  refine sum_le_sum fun y _ => ?_
  let S := Z.filter fun x => p x = y
  have hk : Set.InjOn k S := by
    intro x hx x' hx' heq
    exact hinj x x' ((mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm) heq
  have h := mul_le_mul_of_nonneg_right (hf y (S.image k)) (hg y)
  rw [sum_image hk, sum_mul] at h
  refine le_trans (sum_le_sum fun x hx => ?_) h
  rw [(mem_filter.mp hx).2]

universe u

theorem sum_quadratic_le {ι : Type u} [Fintype ι] [DecidableEq ι] {t b : ℝ} (hb : 0 ≤ b)
    (h : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ (w : ℝ) (z : Finset ℤ),
        Real.sqrt a * (∑ k ∈ z, Real.exp (-t * (a * ((k : ℝ) + w) ^ 2))) ≤ b)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (hd : ∀ i, Q i i ≤ 1)
    (v : ι → ℝ) (Z : Finset (ι → ℤ)) :
    Real.sqrt Q.det * (∑ z ∈ Z, Real.exp (-t *
      ((fun i => (z i : ℝ) + v i) ⬝ᵥ (Q *ᵥ (fun i => (z i : ℝ) + v i))))) ≤ b ^ Fintype.card ι := by
  induction hn : Fintype.card ι generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    simpa [dotProduct] using (Nat.cast_le_one (α := ℝ)).mpr Z.card_le_one_of_subsingleton
  | succ n ih =>
    let κ := ULift.{u} (Fin n)
    have hκ : Fintype.card κ = n := by simp [κ]
    let e : Unit ⊕ κ ≃ ι := Fintype.equivOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_unique, hκ, hn, Nat.add_comm])
    obtain ⟨a, R, w, ha, ha₁, hR, hdR, hdet, hsplit⟩ := schur_split e hQ hd
    let p := fun (z : ι → ℤ) i => z (e (.inr i))
    let k := fun (z : ι → ℤ) => z (e (.inl ()))
    have hinj : ∀ x y, p x = p y → k x = k y → x = y := by
      intro x y hp hk
      funext i
      obtain ⟨_ | j, rfl⟩ := e.surjective i
      · exact hk
      · exact congrFun hp j
    let v' := fun i => v (e (.inr i))
    let y := fun (z : κ → ℤ) i => (z i : ℝ) + v' i
    let f := fun z (i : ℤ) => Real.sqrt a *
      Real.exp (-t * (a * ((i : ℝ) + (v (e (.inl ())) + w (y z))) ^ 2))
    let g := fun z => Real.sqrt R.det * Real.exp (-t * (y z ⬝ᵥ (R *ᵥ y z)))
    rw [pow_succ', mul_sum]
    refine le_trans (b := ∑ z ∈ Z, f (p z) (k z) * g (p z)) ?_ ?_
    · refine le_of_eq (sum_congr rfl fun z _ => ?_)
      rw [hdet, Real.sqrt_mul ha.le, hsplit, mul_add, Real.exp_add]
      rw [mul_mul_mul_comm, add_assoc]
    · refine (sum_fibers_le Z p k hinj f g ?_ ?_).trans (mul_le_mul_of_nonneg_left ?_ hb)
      · intro z s
        rw [← mul_sum]
        exact h a ha ha₁ _ _
      · exact fun z => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
      · dsimp only [g]
        rw [← mul_sum]
        exact ih hR hdR v' (Z.image p) hκ

end Optimlib.ShiftedGaussian
