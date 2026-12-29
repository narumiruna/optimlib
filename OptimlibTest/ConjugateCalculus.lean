import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

theorem conjugate_scaled_affine_translate :
    fenchelConjugate (fun x : ℝ => (↑(2 : ℝ) : EReal) *
      (convexIndicator {3} (x - 4) + ↑(⟪(2 : ℝ), x⟫ + 5))) 12 = ↑(46 : ℝ) := by
  rw [fenchelConjugate_mul _ (by norm_num), fenchelConjugate_add_affine,
    fenchelConjugate_translate, fenchelConjugate_convexIndicator]
  simp only [supportFunction, Set.mem_singleton_iff, iSup_iSup_eq_left, Real.inner_apply,
    ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_eq_coe_iff, smul_eq_mul]
  norm_num

theorem conjugate_negative_input_scale :
    fenchelConjugate (fun x : ℝ => convexIndicator {3} ((-2 : ℝ) • x)) 4 = ↑(-6 : ℝ) := by
  rw [fenchelConjugate_comp_smul _ (by norm_num), fenchelConjugate_convexIndicator]
  norm_num [supportFunction, Real.inner_apply, smul_eq_mul, -EReal.coe_mul]

theorem conjugate_zero_scales_fail :
    let f := convexIndicator {(1 : ℝ)}
    fenchelConjugate (fun x => f ((0 : ℝ) • x)) 1 = ⊥ ∧
    fenchelConjugate f ((0 : ℝ)⁻¹ • (1 : ℝ)) = 0 ∧
    (0 : EReal) * fenchelConjugate f ((0 : ℝ)⁻¹ • (1 : ℝ)) <
      fenchelConjugate (fun x => (0 : EReal) * f x) 1 := by
  intro f
  refine ⟨by simp [f, fenchelConjugate],
    by simp [f, fenchelConjugate_convexIndicator, supportFunction], ?_⟩
  refine lt_of_lt_of_le ?_ (inner_sub_le_fenchelConjugate _ 1 1)
  simp

local notation "P" => WithLp 2 (ℝ × ℝ)

theorem conjugate_pair_and_infimalConvolution :
    let f := convexIndicator {(3 : ℝ)}
    let g := convexIndicator {(-1 : ℝ)}
    fenchelConjugate (fun x : P => f x.fst + g x.snd) (WithLp.toLp 2 (4, 6)) = ↑(6 : ℝ) ∧
    ∀ u : ℝ, fenchelConjugate (fun x : P => f x.fst + g x.snd) (WithLp.toLp 2 (u, u)) =
      fenchelConjugate (infimalConvolution f g) u := by
  intro f g
  have hf : IsProperFunction f := by simp [f]
  have hg : IsProperFunction g := by simp [g]
  constructor
  · rw [fenchelConjugate_separable_prod hf hg]
    simp only [f, g, fenchelConjugate_convexIndicator, supportFunction, Set.mem_singleton_iff,
      iSup_iSup_eq_left, Real.inner_apply, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    norm_num [WithLp.fst, WithLp.snd]
  · intro u
    rw [fenchelConjugate_separable_prod hf hg, fenchelConjugate_infimalConvolution hf hg]
    rfl

theorem conjugate_nonproper_pair :
    let f : ℝ → EReal := fun _ => ⊤
    let g : ℝ → EReal := fun _ => ⊥
    fenchelConjugate (fun x : P => f x.fst + g x.snd) 0 = ⊤ ∧
    fenchelConjugate f 0 + fenchelConjugate g 0 = ⊥ := by
  simp [fenchelConjugate]

theorem conjugate_three_coordinates :
    let f (i : Fin 3) := convexIndicator {((i.val : ℝ) + 1)}
    fenchelConjugate (fun x : EuclideanSpace ℝ (Fin 3) => ∑ i, f i (x i)) !₂[1, 2, 4] =
      ↑(17 : ℝ) := by
  intro f
  have hf : ∀ i, IsProperFunction (f i) := by simp [f]
  rw [fenchelConjugate_separable_sum hf]
  simp only [f, Fin.sum_univ_three, fenchelConjugate_convexIndicator, supportFunction,
    Set.mem_singleton_iff, iSup_iSup_eq_left, Real.inner_apply, ← EReal.coe_add,
    EReal.coe_eq_coe_iff]
  norm_num

theorem conjugate_empty_coordinates :
    fenchelConjugate (fun x : EuclideanSpace ℝ (Fin 0) => ∑ i, (↑|x i| : EReal)) 0 = 0 := by
  have hf : ∀ i : Fin 0, IsProperFunction (fun x : ℝ => (↑|x| : EReal)) := Fin.elim0
  rw [fenchelConjugate_separable_sum (E := fun _ : Fin 0 => ℝ) (f := fun _ x => ↑|x|) hf]
  simp

end Optimlib.Examples

#print axioms Optimlib.fenchelConjugate_mul
#print axioms Optimlib.fenchelConjugate_comp_smul
#print axioms Optimlib.fenchelConjugate_translate
#print axioms Optimlib.fenchelConjugate_add_affine
#print axioms Optimlib.fenchelConjugate_separable_prod
#print axioms Optimlib.fenchelConjugate_separable_sum
#print axioms Optimlib.Examples.conjugate_scaled_affine_translate
#print axioms Optimlib.Examples.conjugate_negative_input_scale
#print axioms Optimlib.Examples.conjugate_zero_scales_fail
#print axioms Optimlib.Examples.conjugate_pair_and_infimalConvolution
#print axioms Optimlib.Examples.conjugate_nonproper_pair
#print axioms Optimlib.Examples.conjugate_three_coordinates
#print axioms Optimlib.Examples.conjugate_empty_coordinates
