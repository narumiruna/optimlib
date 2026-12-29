/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Joint Peirce spaces in dimension three and dimension zero

In the Lorentz algebra the two idempotents lie in a plane. Their joint half-weight
space supplies the missing direction, even when the two spectral coefficients agree.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.JointPeirce

local notation "W" => WithLp 2 (ℝ × ℝ)
local notation "V" => WithLp 2 (ℝ × W)
local notation "H" => socJordanProduct_isJordanProduct W

noncomputable def axes : Fin 2 → V :=
  ![WithLp.toLp 2 (1 / 2, WithLp.toLp 2 (1 / 2, 0)),
    WithLp.toLp 2 (1 / 2, WithLp.toLp 2 (-1 / 2, 0))]

noncomputable def transverse : V := WithLp.toLp 2 (0, WithLp.toLp 2 (0, 1))

theorem axes_spectral : (H).SpectralIdempotents axes where
  ne_zero i := by
    intro he
    have := congrArg (fun z : V => z.fst) he
    fin_cases i <;> norm_num [axes] at this
  idem i := by
    fin_cases i <;> norm_num [axes, socJordanProduct, WithLp.ext_iff, Prod.ext_iff,
      WithLp.prod_inner_apply, Real.inner_apply]
  orthogonal {i j} hij := by
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | norm_num [axes, socJordanProduct, WithLp.ext_iff, Prod.ext_iff, WithLp.prod_inner_apply,
          Real.inner_apply]
  sum_eq := by
    norm_num [Fin.sum_univ_two, axes, socUnit, WithLp.ext_iff, Prod.ext_iff]

theorem transverse_ne_zero : transverse ≠ 0 := by
  norm_num [transverse, WithLp.ext_iff, Prod.ext_iff]

theorem transverse_mem : transverse ∈ (H).jointPeirce axes 0 1 := by
  rw [axes_spectral.jointPeirce_offDiag (by decide : (0 : Fin 2) ≠ 1)]
  norm_num [Submodule.mem_inf, (H).mem_peirce, axes, transverse, socJordanProduct,
    WithLp.ext_iff, Prod.ext_iff, WithLp.prod_inner_apply, Real.inner_apply]

/-- The diagonal idempotents alone do not span this algebra. -/
theorem diagonal_span_insufficient :
    transverse ∉ Submodule.span ℝ (Set.range axes) ∧
    transverse ∈ Submodule.span ℝ (⋃ i, ⋃ j, ((H).jointPeirce axes i j : Set V)) := by
  refine ⟨?_, axes_spectral.mem_span_jointPeirce transverse⟩
  rw [Submodule.mem_span_range_iff_exists_fun]
  rintro ⟨a, ha⟩
  have := congrArg (fun z : V => z.snd.snd) ha
  norm_num [Fin.sum_univ_two, axes, transverse] at this

/-- Changing one endpoint produces an orthogonal pair of spaces. -/
theorem distinct_pairs : ⟪transverse, axes 0⟫ = 0 := by
  have hdiag : axes 0 ∈ (H).jointPeirce axes 0 0 := by
    rw [axes_spectral.jointPeirce_diag, (H).mem_peirce_one]
    exact axes_spectral.idem 0
  exact (H).jointPeirce_orthogonal (by decide) transverse_mem hdiag

/-- Different ordered pairs need not be orthogonal: reversing the indices does nothing. -/
theorem reversed_pair_not_orthogonal :
    transverse ∈ (H).jointPeirce axes 1 0 ∧ ⟪transverse, transverse⟫ ≠ 0 := by
  rw [(H).jointPeirce_comm axes 1 0]
  exact ⟨transverse_mem, inner_self_ne_zero.mpr transverse_ne_zero⟩

/-- The multiplier has an eigenvalue distinct from both spectral coefficients. -/
theorem extra_eigenvalue :
    let z := (2 : ℝ) • axes 0 + (6 : ℝ) • axes 1
    (H).leftMul z transverse = (4 : ℝ) • transverse ∧
    (H).leftMul z transverse ≠ (2 : ℝ) • transverse ∧
    (H).leftMul z transverse ≠ (6 : ℝ) • transverse := by
  intro z
  have he := (H).prod_sum_jointPeirce ![2, 6] transverse_mem
  norm_num [Fin.sum_univ_two] at he
  rw [show (H).leftMul z transverse = (4 : ℝ) • transverse from he]
  norm_num [smul_left_inj transverse_ne_zero]

/-- A repeated coefficient acts uniformly, including on the transverse space. -/
theorem repeated_action (x : V) :
    (H).leftMul (∑ i, (3 : ℝ) • axes i) x = (3 : ℝ) • x := by
  refine axes_spectral.jointPeirce_induction
    (P := fun u => (H).leftMul (∑ i, (3 : ℝ) • axes i) u = (3 : ℝ) • u) x ?_ ?_ ?_
  · rw [map_zero, smul_zero]
  · intro a b ha hb
    rw [map_add, ha, hb, smul_add]
  · intro i j u hu
    have he := (H).prod_sum_jointPeirce (fun _ => 3) hu
    rw [show ((3 : ℝ) + 3) / 2 = 3 by norm_num] at he
    exact he

/-- With the whole unit as one idempotent, the diagonal space need not be a line. -/
theorem nonprimitive_diagonal :
    let c : Fin 1 → V := fun _ => socUnit W
    (H).SpectralIdempotents c ∧ (H).jointPeirce c 0 0 ≠ Submodule.span ℝ {c 0} := by
  intro c
  have hc : (H).SpectralIdempotents c := by
    refine ⟨fun _ => ?_, fun _ => socJordanProduct_socUnit_left _,
      fun {i j} hij => (hij (Subsingleton.elim i j)).elim, ?_⟩
    · norm_num [c, socUnit, WithLp.ext_iff, Prod.ext_iff]
    · simp [c]
  refine ⟨hc, fun he => ?_⟩
  have hu : transverse ∈ (H).jointPeirce c 0 0 := by
    rw [hc.jointPeirce_diag, (H).mem_peirce_one]
    exact socJordanProduct_socUnit_left _
  rw [he, Submodule.mem_span_singleton] at hu
  obtain ⟨a, ha⟩ := hu
  have := congrArg (fun z : V => z.snd.snd) ha
  norm_num [c, socUnit, transverse] at this

/-- In dimension zero the empty system is complete and its empty span suffices. -/
theorem empty_system (x : SymmetricMatrix (Fin 0)) :
    let c : Fin 0 → SymmetricMatrix (Fin 0) := Fin.elim0
    (SymmetricMatrix.jordanProduct_isJordanProduct (Fin 0)).SpectralIdempotents c ∧ x = 0 := by
  intro c
  have hc : (SymmetricMatrix.jordanProduct_isJordanProduct (Fin 0)).SpectralIdempotents c := by
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun {i} => Fin.elim0 i, ?_⟩
    apply SymmetricMatrix.ext
    ext i
    exact Fin.elim0 i
  exact ⟨hc, by simpa using hc.mem_span_jointPeirce x⟩

end Optimlib.Examples.JointPeirce

#print axioms Optimlib.IsJordanProduct.peirceWeight
#print axioms Optimlib.IsJordanProduct.jointPeirce
#print axioms Optimlib.IsJordanProduct.mem_jointPeirce
#print axioms Optimlib.IsJordanProduct.jointPeirce_comm
#print axioms Optimlib.IsJordanProduct.jointPeirce_orthogonal
#print axioms Optimlib.IsJordanProduct.prod_sum_jointPeirce
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.jointPeirce_diag
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.jointPeirce_offDiag
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.prod_prod_mem_jointPeirce
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.jointPeirce_decomposition
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.jointPeirce_induction
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.mem_span_jointPeirce
#print axioms Optimlib.Examples.JointPeirce.axes
#print axioms Optimlib.Examples.JointPeirce.transverse
#print axioms Optimlib.Examples.JointPeirce.axes_spectral
#print axioms Optimlib.Examples.JointPeirce.transverse_ne_zero
#print axioms Optimlib.Examples.JointPeirce.transverse_mem
#print axioms Optimlib.Examples.JointPeirce.diagonal_span_insufficient
#print axioms Optimlib.Examples.JointPeirce.distinct_pairs
#print axioms Optimlib.Examples.JointPeirce.reversed_pair_not_orthogonal
#print axioms Optimlib.Examples.JointPeirce.extra_eigenvalue
#print axioms Optimlib.Examples.JointPeirce.repeated_action
#print axioms Optimlib.Examples.JointPeirce.nonprimitive_diagonal
#print axioms Optimlib.Examples.JointPeirce.empty_system
