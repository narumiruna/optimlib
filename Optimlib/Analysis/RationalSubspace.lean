module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Optimlib.Problem.IntegerProgram

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Matrix Module

variable {ι κ ν : Type*}

noncomputable def integerLattice (E : Submodule ℝ (ι → ℝ)) : Submodule ℤ (ι → ℤ) :=
  (E.restrictScalars ℤ).comap ((Int.castAddHom ℝ).toIntLinearMap.compLeft ι)

theorem mem_integerLattice {E : Submodule ℝ (ι → ℝ)} {z : ι → ℤ} :
    z ∈ integerLattice E ↔ integerPoint z ∈ E := Iff.rfl

theorem smul_mem_integerLattice_iff {E : Submodule ℝ (ι → ℝ)} {z : ι → ℤ} {a : ℤ}
    (ha : a ≠ 0) : a • z ∈ integerLattice E ↔ z ∈ integerLattice E := by
  have h : integerPoint (a • z) = (a : ℝ) • integerPoint z := by
    ext i
    simp [integerPoint]
  rw [mem_integerLattice, h, E.smul_mem_iff (Int.cast_ne_zero.mpr ha), mem_integerLattice]

def IsRational (E : Submodule ℝ (ι → ℝ)) : Prop :=
  Submodule.span ℝ (integerPoint '' (integerLattice E : Set (ι → ℤ))) = E

variable {L : Submodule ℤ (ι → ℤ)}

noncomputable def basisMatrix (b : Basis κ ℤ L) : Matrix ι κ ℤ :=
  of fun i j => (b j).val i

theorem basisMatrix_mul_toMatrix [Fintype κ] (b : Basis κ ℤ L) (c : Basis ν ℤ L) :
    basisMatrix b * b.toMatrix c = basisMatrix c := by
  ext i j
  rw [Matrix.mul_apply]
  simpa only [basisMatrix, of_apply, Basis.toMatrix_apply, Submodule.coe_sum,
    Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_comm]
    using congrArg (fun x : L => x.val i) (b.sum_repr (c j))

section Height

variable [Fintype ι]

section Gram

variable [Fintype κ] [DecidableEq κ]

noncomputable def gramDet (b : Basis κ ℤ L) : ℤ :=
  ((basisMatrix b)ᵀ * basisMatrix b).det

theorem gramDet_pos (b : Basis κ ℤ L) : 0 < gramDet b := by
  have hinj : Function.Injective (basisMatrix b).mulVec :=
    mulVec_injective_iff.mpr (b.linearIndependent.map' L.subtype L.ker_subtype)
  simpa only [gramDet, conjTranspose_eq_transpose_of_trivial] using
    (PosDef.conjTranspose_mul_self _ hinj).det_pos

theorem gramDet_eq [Fintype ν] [DecidableEq ν] (b : Basis κ ℤ L) (c : Basis ν ℤ L) :
    gramDet b = gramDet c := by
  let e := c.indexEquiv b
  let d := c.reindex e
  calc
    gramDet b = gramDet d := by
      unfold gramDet
      rw [← basisMatrix_mul_toMatrix b d, transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (basisMatrix b)ᵀ, det_mul, det_transpose, det_mul]
      have hu : IsUnit (b.toMatrix d).det := b.isUnit_det d
      rcases Int.isUnit_iff.mp hu with h | h <;> simp [h]
    _ = gramDet c := by
      have h : (basisMatrix d)ᵀ * basisMatrix d =
          ((basisMatrix c)ᵀ * basisMatrix c).submatrix e.symm e.symm := by
        ext i j
        simp only [Matrix.mul_apply, submatrix_apply, transpose_apply, basisMatrix,
          of_apply, d, Basis.reindex_apply]
      rw [gramDet, h, det_submatrix_equiv_self, gramDet]

theorem cast_gramDet (b : Basis κ ℤ L) :
    (gramDet b : ℝ) = (((basisMatrix b).map (Int.castRingHom ℝ))ᵀ *
      (basisMatrix b).map (Int.castRingHom ℝ)).det := by
  rw [gramDet, ← Int.coe_castRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
    Matrix.map_mul, transpose_map]

end Gram

noncomputable def height (E : Submodule ℝ (ι → ℝ)) : ℝ :=
  Real.sqrt (gramDet (finBasis ℤ (integerLattice E)))

theorem height_eq {E : Submodule ℝ (ι → ℝ)} [Fintype κ] [DecidableEq κ]
    (b : Basis κ ℤ (integerLattice E)) : height E = Real.sqrt (gramDet b) := by
  rw [height, gramDet_eq _ b]

theorem one_le_height (E : Submodule ℝ (ι → ℝ)) : 1 ≤ height E := by
  rw [height, Real.one_le_sqrt]
  exact_mod_cast Int.add_one_le_of_lt (gramDet_pos (finBasis ℤ (integerLattice E)))

theorem height_sq {E : Submodule ℝ (ι → ℝ)} [Fintype κ] [DecidableEq κ]
    (b : Basis κ ℤ (integerLattice E)) : height E ^ 2 = (gramDet b : ℝ) := by
  rw [height_eq b, Real.sq_sqrt]
  exact_mod_cast (gramDet_pos b).le

theorem basis_linearIndependent [Fintype κ] (b : Basis κ ℤ L) :
    LinearIndependent ℝ (fun j => integerPoint (b j).val) := by
  classical
  let Q := (basisMatrix b).map (Int.castRingHom ℝ)
  have h : (Qᵀ * Q).det ≠ 0 := (cast_gramDet b) ▸ Int.cast_ne_zero.mpr (gramDet_pos b).ne'
  have hu := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  refine (mulVec_injective_iff (M := Q)).mp ?_
  intro x y hxy
  apply hu
  rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]

omit [Fintype ι] in
theorem IsRational.span_basis {E : Submodule ℝ (ι → ℝ)} (h : IsRational E)
    (b : Basis κ ℤ (integerLattice E)) :
    Submodule.span ℝ (Set.range fun j => integerPoint (b j).val) = E := by
  let f := ((Int.castAddHom ℝ).toIntLinearMap.compLeft ι).comp (integerLattice E).subtype
  change Submodule.span ℝ (Set.range (f ∘ b)) = E
  rw [← Submodule.span_span_of_tower ℤ ℝ, Set.range_comp, ← Submodule.map_span, b.span_eq,
    Submodule.map_top, LinearMap.range_comp, Submodule.range_subtype, Submodule.map_coe]
  exact h

theorem IsRational.finrank_integerLattice {E : Submodule ℝ (ι → ℝ)} (h : IsRational E) :
    finrank ℤ (integerLattice E) = finrank ℝ E := by
  let b := finBasis ℤ (integerLattice E)
  have heq := finrank_span_eq_card (basis_linearIndependent b)
  rw [h.span_basis b] at heq
  exact (finrank_eq_card_basis b).trans heq.symm

omit [Fintype ι] in
theorem isRational_of_span {E : Submodule ℝ (ι → ℝ)} (z : κ → ι → ℤ)
    (hz : Submodule.span ℝ (Set.range (integerPoint ∘ z)) = E) : IsRational E := by
  apply le_antisymm (Submodule.span_le.mpr ?_)
  · rw [← hz] at ⊢
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨z i, mem_integerLattice.mpr (Submodule.subset_span ⟨i, rfl⟩), rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_integerLattice.mp hx

theorem isRational_iff (E : Submodule ℝ (ι → ℝ)) :
    IsRational E ↔ ∃ z : Fin (finrank ℝ E) → ι → ℤ,
      LinearIndependent ℝ (integerPoint ∘ z) ∧
      Submodule.span ℝ (Set.range (integerPoint ∘ z)) = E := by
  constructor
  · intro h
    rw [← h.finrank_integerLattice]
    let b := finBasis ℤ (integerLattice E)
    exact ⟨fun i => (b i).val, basis_linearIndependent b, h.span_basis b⟩
  · rintro ⟨z, _, hz⟩
    exact isRational_of_span z hz

end Height

section Coordinate

def coordinate (S : Finset ι) : Submodule ℝ (ι → ℝ) where
  carrier := {x | ∀ i ∉ S, x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy i hi => by simp [hx i hi, hy i hi]
  smul_mem' := fun a x hx i hi => by simp [hx i hi]

theorem mem_coordinate_integerLattice {S : Finset ι} {z : ι → ℤ} :
    z ∈ integerLattice (coordinate S) ↔ ∀ i ∉ S, z i = 0 := by
  change (∀ i ∉ S, (z i : ℝ) = 0) ↔ _
  simp

theorem single_mem_coordinate [DecidableEq ι] {S : Finset ι} {i : ι} :
    Pi.single i (1 : ℝ) ∈ coordinate S ↔ i ∈ S := by
  constructor
  · intro h
    by_contra hi
    simpa using h i hi
  · intro hi j hj
    exact Pi.single_eq_of_ne (show j ≠ i from fun he => hj (he.symm ▸ hi)) _

theorem coordinate_injective : Function.Injective (coordinate (ι := ι)) := by
  classical
  intro S T h
  ext i
  rw [← single_mem_coordinate, h, single_mem_coordinate]

theorem isRational_coordinate (S : Finset ι) : IsRational (coordinate S) := by
  classical
  apply isRational_of_span (fun i : S => Pi.single i.val (1 : ℤ))
  have he : ∀ i : ι, integerPoint (Pi.single i (1 : ℤ)) = Pi.single i 1 := by
    intro i
    ext j
    simp [integerPoint, Pi.single_apply]
  simp only [Function.comp_def, he]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact single_mem_coordinate.mpr i.property
  · intro x hx
    have hex : ∑ i ∈ S, x i • Pi.single i (1 : ℝ) = x := by
      ext i
      by_cases hi : i ∈ S <;> simp [Finset.sum_apply, Pi.single_apply, hi, hx i]
    rw [← hex]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

noncomputable def coordinateEquiv (S : Finset ι) :
    (S → ℤ) ≃ₗ[ℤ] integerLattice (coordinate S) := by
  classical
  refine
    { toFun := fun x => ⟨fun i => if hi : i ∈ S then x ⟨i, hi⟩ else 0,
        mem_coordinate_integerLattice.mpr fun i hi => by simp [hi]⟩
      invFun := fun z i => z.val i
      left_inv := fun x => by ext i; simp
      right_inv := fun z => by
        ext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, mem_coordinate_integerLattice.mp z.property i hi]
      map_add' := fun x y => by ext i; by_cases hi : i ∈ S <;> simp [hi]
      map_smul' := fun a x => by ext i; by_cases hi : i ∈ S <;> simp [hi] }

noncomputable def coordinateBasis (S : Finset ι) : Basis S ℤ (integerLattice (coordinate S)) := by
  classical
  exact (Pi.basisFun ℤ S).map (coordinateEquiv S)

theorem coordinateBasis_apply [DecidableEq ι] (S : Finset ι) (j : S) :
    (coordinateBasis S j).val = Pi.single j.val 1 := by
  ext i
  rw [coordinateBasis, Basis.map_apply, Pi.basisFun_apply]
  by_cases hi : i ∈ S
  · simp [coordinateEquiv, hi, Pi.single_apply, ← Subtype.val_inj]
  · have hij : i ≠ j.val := fun h => hi (h.symm ▸ j.property)
    simp [coordinateEquiv, hi, hij]

variable [Fintype ι]

theorem height_coordinate (S : Finset ι) : height (coordinate S) = 1 := by
  classical
  have h : (basisMatrix (coordinateBasis S))ᵀ * basisMatrix (coordinateBasis S) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i.val]
    · simp [basisMatrix, coordinateBasis_apply, Pi.single_apply, Matrix.one_apply]
    · intro k _ hk
      simp [basisMatrix, coordinateBasis_apply, hk]
    · simp
  rw [height_eq (coordinateBasis S), gramDet, h, det_one, Int.cast_one, Real.sqrt_one]

theorem finrank_coordinate (S : Finset ι) : finrank ℝ (coordinate S) = S.card := by
  rw [← (isRational_coordinate S).finrank_integerLattice,
    finrank_eq_card_basis (coordinateBasis S), Fintype.card_coe]

theorem choose_le_encard (s : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ↑((Fintype.card ι).choose s) ≤
      {E : Submodule ℝ (ι → ℝ) | finrank ℝ E = s ∧ IsRational E ∧ height E ≤ D}.encard := by
  classical
  let f : {S : Finset ι // S.card = s} → Submodule ℝ (ι → ℝ) := fun S => coordinate S.val
  have hf : Function.Injective f := coordinate_injective.comp Subtype.val_injective
  rw [← Fintype.card_finset_len, ← ENat.card_eq_coe_fintype_card, ← hf.encard_range]
  apply Set.encard_le_encard
  rintro _ ⟨S, rfl⟩
  exact ⟨(finrank_coordinate S.val).trans S.property, isRational_coordinate S.val,
    (height_coordinate S.val).le.trans hD⟩

end Coordinate

section Graph

variable [Fintype ι] (M : Matrix κ ι ℝ)

def graph : Submodule ℝ (ι ⊕ κ → ℝ) where
  carrier := {x | x ∘ Sum.inr = M *ᵥ (x ∘ Sum.inl)}
  zero_mem' := (M.mulVec_zero).symm
  add_mem' := fun hx hy => (congrArg₂ (· + ·) hx hy).trans (M.mulVec_add _ _).symm
  smul_mem' := fun a _ hx => (congrArg (a • ·) hx).trans (M.mulVec_smul _ _).symm

noncomputable def graphEquiv : graph M ≃ₗ[ℝ] (ι → ℝ) where
  toFun x := x.val ∘ Sum.inl
  invFun x := ⟨Sum.elim x (M *ᵥ x), rfl⟩
  left_inv x := by
    ext i
    cases i with
    | inl => rfl
    | inr i => exact (congrFun x.property i).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_graph : finrank ℝ (graph M) = Fintype.card ι :=
  (graphEquiv M).finrank_eq.trans (finrank_pi ℝ)

noncomputable def graphProjection : integerLattice (graph M) →ₗ[ℤ] (ι → ℤ) where
  toFun x := x.val ∘ Sum.inl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def graphDomain : Submodule ℤ (ι → ℤ) := (graphProjection M).range

theorem mem_graphDomain {v : ι → ℤ} :
    v ∈ graphDomain M ↔ M *ᵥ integerPoint v ∈ Set.range integerPoint := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val ∘ Sum.inr, mem_integerLattice.mp x.property⟩
  · rintro ⟨w, hw⟩
    exact ⟨⟨Sum.elim v w, mem_integerLattice.mpr hw⟩, rfl⟩

noncomputable def graphLatticeEquiv : integerLattice (graph M) ≃ₗ[ℤ] graphDomain M := by
  apply LinearEquiv.ofInjective (graphProjection M)
  intro x y hxy
  have h : (⟨integerPoint x.val, mem_integerLattice.mp x.property⟩ : graph M) =
      ⟨integerPoint y.val, mem_integerLattice.mp y.property⟩ :=
    (graphEquiv M).injective (congrArg integerPoint hxy)
  ext i
  exact Int.cast_injective (α := ℝ) (congrArg (fun z : graph M => z.val i) h)

theorem graph_basisMatrix (b : Basis ν ℤ (integerLattice (graph M))) :
    let R := (basisMatrix (b.map (graphLatticeEquiv M))).map (Int.castRingHom ℝ)
    (basisMatrix b).map (Int.castRingHom ℝ) = fromRows R (M * R) := by
  intro R
  ext i j
  cases i with
  | inl i => rfl
  | inr i =>
    rw [fromRows_apply_inr]
    change _ = (M * R).col j i
    rw [col_mul_eq_mulVec_col]
    exact congrFun (mem_integerLattice.mp (b j).property) i

variable [Fintype κ]

theorem finite_graphDomain_quotient (h : IsRational (graph M)) :
    Finite ((ι → ℤ) ⧸ graphDomain M) := by
  apply Submodule.finiteQuotientOfFreeOfRankEq
  rw [← (graphLatticeEquiv M).finrank_eq, h.finrank_integerLattice, finrank_graph, finrank_pi]

theorem height_graph [DecidableEq ι] (h : IsRational (graph M)) :
    height (graph M) = Nat.card ((ι → ℤ) ⧸ graphDomain M) * Real.sqrt (1 + Mᵀ * M).det := by
  have hr := h.finrank_integerLattice.trans (finrank_graph M)
  let b := (finBasisOfFinrankEq ℤ _ hr).reindex (Fintype.equivFin ι).symm
  let c := b.map (graphLatticeEquiv M)
  let R := (basisMatrix c).map (Int.castRingHom ℝ)
  have hq : |R.det| = (Nat.card ((ι → ℤ) ⧸ graphDomain M) : ℝ) := by
    have he : (basisMatrix c).det.natAbs = Nat.card ((ι → ℤ) ⧸ graphDomain M) :=
      Submodule.natAbs_det_basis_change (Pi.basisFun ℤ ι) (graphDomain M) c
    rw [← he, Nat.cast_natAbs, Int.cast_abs, ← Int.coe_castRingHom, RingHom.map_det]
    rfl
  have hg : (gramDet b : ℝ) = R.det ^ 2 * (1 + Mᵀ * M).det := by
    rw [cast_gramDet, graph_basisMatrix M b, transpose_fromRows, fromCols_mul_fromRows]
    change (Rᵀ * R + (M * R)ᵀ * (M * R)).det = _
    have hmul : Rᵀ * R + (M * R)ᵀ * (M * R) = Rᵀ * (1 + Mᵀ * M) * R := by
      rw [transpose_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
        Matrix.mul_assoc Rᵀ Mᵀ, Matrix.mul_assoc Rᵀ (Mᵀ * M), Matrix.mul_assoc Mᵀ]
    rw [hmul, det_mul, det_mul, det_transpose, sq, mul_right_comm]
  rw [height_eq b, hg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, hq]

end Graph

theorem det_add_vecMulVec [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (z : ι → ℝ) :
    (S + vecMulVec z z).det = S.det * (1 + z ⬝ᵥ (S⁻¹ *ᵥ z)) := by
  rw [vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr
    hS.det_pos.ne'), Matrix.mul_assoc, det_unique (n := Unit), Matrix.add_apply,
    Matrix.one_apply_eq]
  rfl

end Optimlib.RationalSubspace
