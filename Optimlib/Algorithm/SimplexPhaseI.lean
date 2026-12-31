module

public import Optimlib.Algorithm.SimplexBland
public import Optimlib.Algorithm.SimplexVertex

@[expose] public section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Relation
namespace Optimlib.LPBasis

variable {ι : Type*} [Fintype ι] {Y : Type*} [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {A : EuclideanSpace ℝ ι →L[ℝ] Y} {b : Y}
local notation "X" => EuclideanSpace ℝ ι
local notation "Z" => EuclideanSpace ℝ (Option ι)

namespace PhaseI

noncomputable def drop : Z →L[ℝ] X where
  toFun z := WithLp.toLp 2 fun i => z (some i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def embed : X →L[ℝ] Z :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 fun o => Option.elim o 0 fun i => x i
    map_add' := by intro x y; ext o; cases o <;> simp
    map_smul' := by intro r x; ext o; cases o <;> simp }

noncomputable def aux (A : X →L[ℝ] Y) (b : Y) : Z →L[ℝ] Y :=
  A.comp drop + (EuclideanSpace.proj (𝕜 := ℝ) (none : Option ι)).smulRight b

noncomputable def cost : Z := WithLp.toLp 2 fun o => Option.elim o 1 fun _ => 0

omit [FiniteDimensional ℝ Y] in
theorem aux_embed (x : X) : aux A b (embed x) = A x := by
  change A x + (0 : ℝ) • b = A x
  simp

omit [Fintype ι] [FiniteDimensional ℝ Y] in
theorem aux_apply (z : Z) : aux A b z = A (drop z) + z none • b := rfl

theorem cost_apply (z : Z) : ⟪cost, z⟫ = z none := by
  classical
  have h : (cost : Z) = EuclideanSpace.single none (1 : ℝ) := by
    ext i
    cases i <;> simp [cost]
  rw [h, EuclideanSpace.inner_single_left, map_one, one_mul]

omit [Fintype ι] [FiniteDimensional ℝ Y] in
theorem artificial (C : LPBasis (aux A b)) (h : none ∈ C.basic) : C.solve b = cost := by
  have he : aux A b cost = b := by
    change A 0 + (1 : ℝ) • b = b
    simp
  simpa only [he] using C.leftInv cost (by
    intro i hi
    cases i with
    | none => contradiction
    | some => rfl)

noncomputable def lift (B : LPBasis A) (b : Y) : LPBasis (aux A b) where
  basic := some '' B.basic
  solve := embed.comp B.solve
  rightInv y := (aux_embed _).trans (B.rightInv y)
  support y i hi := by
    cases i with
    | none => rfl
    | some i => exact B.support y i fun h => hi ⟨i, h, rfl⟩
  leftInv z hz := by
    have hn : z none = 0 := hz none (by simp)
    have he := B.leftInv (drop z) fun i hi => hz (some i) (by simpa)
    rw [aux_apply, hn, zero_smul, add_zero, ContinuousLinearMap.comp_apply, he]
    ext i
    cases i with
    | none => exact hn.symm
    | some => rfl

noncomputable def restrict (C : LPBasis (aux A b)) (hn : none ∉ C.basic) : LPBasis A where
  basic := some ⁻¹' C.basic
  solve := drop.comp C.solve
  rightInv y := by
    have h := C.rightInv y
    rw [aux_apply, C.support _ _ hn, zero_smul, add_zero] at h
    exact h
  support y i hi := C.support y (some i) hi
  leftInv x hx := by
    have he := C.leftInv (embed x) (by
      intro i hi
      cases i with
      | none => rfl
      | some i => exact hx i hi)
    rw [aux_embed] at he
    rw [ContinuousLinearMap.comp_apply, he]
    rfl

omit [FiniteDimensional ℝ Y] in
theorem start (B : LPBasis A) (b : Y) : ∃ C : LPBasis (aux A b), 0 ≤ C.solve b := by
  classical
  by_cases h : 0 ≤ B.solve b
  · refine ⟨lift B b, fun i => ?_⟩
    cases i with
    | none => exact le_rfl
    | some i => exact h i
  obtain ⟨i, hi⟩ : ∃ i, B.solve b i < 0 := by
    by_contra! hn
    exact h hn
  let C := lift B b
  have hd : C.direction none (some i) ≠ 0 := by
    have he : EuclideanSpace.single none (1 : ℝ) = (cost : Z) := by
      ext k
      cases k <;> simp [cost]
    have ha : aux A b cost = b := by
      change A 0 + (1 : ℝ) • b = b
      simp
    rw [direction, he, ha]
    change (0 : ℝ) - B.solve b i ≠ 0
    exact (sub_pos.mpr hi).ne'
  have hn : none ∉ C.basic := by simp [C, lift]
  refine ⟨C.exchange hn hd, ?_⟩
  have hm : none ∈ (C.exchange hn hd).basic := ⟨Set.mem_insert_self _ _, by simp⟩
  rw [artificial _ hm]
  intro k
  cases k <;> norm_num [cost]

theorem farkas_certificate (C : LPBasis (aux A b)) (hd : 0 ≤ C.reducedCost cost)
    (hp : 0 < C.solve b none) :
    0 ≤ A.adjoint (-(C.solve.adjoint cost)) ∧ ⟪b, -(C.solve.adjoint cost)⟫ < 0 := by
  classical
  constructor
  · intro i
    let u : X := EuclideanSpace.single i 1
    have h : 0 ≤ ⟪C.reducedCost cost, embed u⟫ := by
      have he : embed u = EuclideanSpace.single (some i) 1 := by
        ext k
        cases k <;> simp [embed, u, PiLp.single_apply]
      rw [he, real_inner_comm, EuclideanSpace.inner_single_left, map_one, one_mul]
      exact hd (some i)
    rw [reducedCost, inner_sub_left, cost_apply, ContinuousLinearMap.adjoint_inner_left,
      aux_embed, ← A.adjoint_inner_left, real_inner_comm u, EuclideanSpace.inner_single_left,
      map_one, one_mul] at h
    rw [map_neg]
    change 0 ≤ (0 : ℝ) - (A.adjoint (C.solve.adjoint cost)) i at h
    rw [zero_sub] at h
    exact h
  · rw [inner_neg_right, real_inner_comm _ b, C.solve.adjoint_inner_left, cost_apply]
    exact neg_neg_of_pos hp

variable [LinearOrder (Option ι)]

theorem run (B : LPBasis A) (b : Y) :
    ∃ S C : LPBasis (aux A b), 0 ≤ S.solve b ∧ ReflTransGen (Bland b cost) S C ∧
      0 ≤ C.solve b ∧ 0 ≤ C.reducedCost cost ∧
      ((0 < C.solve b none ∧ lpFeasible A b = ∅) ∨
        (C.solve b none = 0 ∧ ∃ hn : none ∉ C.basic, 0 ≤ (restrict C hn).solve b)) := by
  obtain ⟨S, hs⟩ := start B b
  obtain ⟨C, p, hc, h⟩ := phaseII hs cost
  have hd : 0 ≤ C.reducedCost cost := by
    refine h.resolve_right fun ⟨_, he⟩ => ?_
    have hl : ((0 : ℝ) : EReal) ≤ optimalValue (fun z => ⟪cost, z⟫) (lpFeasible (aux A b) b) := by
      apply le_optimalValue_iff.mpr
      intro z hz
      rw [cost_apply]
      exact EReal.coe_le_coe ((mem_lpFeasible_iff.mp hz).2 none)
    exact EReal.coe_ne_bot 0 (le_bot_iff.mp (hl.trans he.le))
  refine ⟨S, C, hs, p, hc, hd, ?_⟩
  rcases (show 0 ≤ C.solve b none from hc none).eq_or_lt with hz | hp
  · have hn : none ∉ C.basic := by
      intro h
      rw [artificial C h] at hz
      exact zero_ne_one hz
    exact .inr ⟨hz.symm, hn, fun i => hc (some i)⟩
  refine .inl ⟨hp, Set.eq_empty_of_forall_notMem fun x hx => ?_⟩
  obtain ⟨he, hx'⟩ := mem_lpFeasible_iff.mp hx
  obtain ⟨hy, hneg⟩ := farkas_certificate C hd hp
  exact hneg.not_ge ((farkas_iff A b).mp ⟨x, hx', he⟩ _ hy)

end PhaseI

variable [LinearOrder ι]

theorem two_phase (hA : Function.Surjective A) (b : Y) (c : X) :
    lpFeasible A b = ∅ ∨ ∃ B C : LPBasis A, 0 ≤ B.solve b ∧ ReflTransGen (Bland b c) B C ∧ 0 ≤ C.solve b ∧
      ((C.HasRay c ∧ optimalValue (fun x => ⟪c, x⟫) (lpFeasible A b) = ⊥) ∨
        C.solve b ∈ minimizers (fun x => ⟪c, x⟫) (lpFeasible A b) ∧
        C.solve.adjoint c ∈ minimizers (fun y => -⟪b, y⟫) (lpDualFeasible A c)) := by
  let e := Fintype.equivFin (Option ι)
  let order := LinearOrder.lift' e e.injective
  obtain ⟨B⟩ := exists_basis hA
  obtain ⟨_, _, _, _, _, _, h⟩ := PhaseI.run B b
  rcases h with ⟨_, he⟩ | ⟨_, hn, hf⟩
  · exact .inl he
  obtain ⟨C, p, hc, hd⟩ := phaseII hf c
  exact .inr ⟨_, C, hf, p, hc, hd.symm.imp_right (C.optimal hc)⟩

theorem two_phase_range (A : X →L[ℝ] Y) (b : Y) (c : X) :
    lpFeasible A b = ∅ ∨ ∃ h : b ∈ A.range, ∃ B C : LPBasis A.rangeRestrict,
      0 ≤ B.solve ⟨b, h⟩ ∧ ReflTransGen (Bland ⟨b, h⟩ c) B C ∧ 0 ≤ C.solve ⟨b, h⟩ ∧
      ((C.HasRay c ∧ optimalValue (fun x => ⟪c, x⟫) (lpFeasible A b) = ⊥) ∨
        C.solve ⟨b, h⟩ ∈ minimizers (fun x => ⟪c, x⟫) (lpFeasible A b) ∧
        ∃ y ∈ lpDualFeasible A c, ⟪c, C.solve ⟨b, h⟩⟫ = ⟪b, y⟫) := by
  by_cases h : b ∈ A.range
  · have hs : Function.Surjective A.rangeRestrict := by
      rintro ⟨y, x, rfl⟩
      exact ⟨x, rfl⟩
    have he : lpFeasible A.rangeRestrict ⟨b, h⟩ = lpFeasible A b := by
      ext x
      rw [mem_lpFeasible_iff, mem_lpFeasible_iff, Subtype.ext_iff]
      rfl
    have ht := two_phase hs ⟨b, h⟩ c
    rw [he] at ht
    rcases ht with h0 | ⟨B, C, hb, p, hc, hu | ⟨hx, _⟩⟩
    · exact .inl h0
    · exact .inr ⟨h, B, C, hb, p, hc, .inl hu⟩
    · exact .inr ⟨h, B, C, hb, p, hc, .inr ⟨hx, lp_exists_dual_of_mem_minimizers hx⟩⟩
  · exact .inl (Set.eq_empty_of_forall_notMem fun x hx => h ⟨x, (mem_lpFeasible_iff.mp hx).1⟩)

omit [LinearOrder ι] in
theorem exists_optimal_basis (hA : Function.Surjective A) {c : X}
    (hne : (lpFeasible A b).Nonempty) (hl : BddBelow ((fun x => ⟪c, x⟫) '' lpFeasible A b)) :
    ∃ B : LPBasis A, B.solve b ∈ (lpFeasible A b).extremePoints ℝ ∧
      B.solve b ∈ minimizers (fun x => ⟪c, x⟫) (lpFeasible A b) ∧
      B.solve.adjoint c ∈ minimizers (fun y => -⟪b, y⟫) (lpDualFeasible A c) := by
  let e := Fintype.equivFin ι
  let order := LinearOrder.lift' e e.injective
  rcases two_phase hA b c with he | ⟨_, C, _, _, hc, ⟨_, hu⟩ | hm⟩
  · exact False.elim (hne.ne_empty he)
  · obtain ⟨r, hr⟩ := hl
    have h : (r : EReal) ≤ optimalValue (fun x => ⟪c, x⟫) (lpFeasible A b) :=
      le_optimalValue_iff.mpr fun x hx => EReal.coe_le_coe (hr ⟨x, hx, rfl⟩)
    exact False.elim (EReal.coe_ne_bot r (le_bot_iff.mp (h.trans hu.le)))
  · exact ⟨C, C.extreme hc, hm⟩

end Optimlib.LPBasis
