module

public import Optimlib.Analysis.RationalSubspace

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Matrix Module

variable {ι κ : Type*} [Fintype ι] {L : Submodule ℤ (ι → ℤ)}

def IsIntegralRow (L : Submodule ℤ (ι → ℤ)) (x : ι → ℝ) : Prop :=
  ∀ v ∈ L, ∃ a : ℤ, (a : ℝ) = x ⬝ᵥ integerPoint v

theorem isIntegralRow_graphDomain (M : Matrix κ ι ℝ) (i : κ) :
    IsIntegralRow (graphDomain M) (M i) := by
  intro v hv
  obtain ⟨w, hw⟩ := (mem_graphDomain M).mp hv
  exact ⟨w i, congrFun hw i⟩

theorem le_graphDomain_iff (M : Matrix κ ι ℝ) :
    L ≤ graphDomain M ↔ ∀ i, IsIntegralRow L (M i) := by
  constructor
  · exact fun h i v hv => isIntegralRow_graphDomain M i v (h hv)
  · intro h v hv
    choose w hw using fun i => h i v hv
    exact (mem_graphDomain M).mpr ⟨w, funext hw⟩

theorem isIntegralRow_iff_basisMatrix (b : Basis ι ℤ L) (x : ι → ℝ) :
    IsIntegralRow L x ↔ (basisMatrix b)ᵀ.map (Int.castRingHom ℝ) *ᵥ x ∈ Set.range integerPoint := by
  constructor
  · intro h
    choose y hy using fun i => h (b i).val (b i).property
    refine ⟨y, funext fun i => (hy i).trans (dotProduct_comm _ _)⟩
  · rintro ⟨y, hy⟩ v hv
    let u : ι → ℤ := b.repr ⟨v, hv⟩
    have hu : basisMatrix b *ᵥ u = v := by
      ext i
      simpa only [mulVec, dotProduct, basisMatrix, of_apply, u, Submodule.coe_sum,
        Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_comm]
        using congrArg (fun z : L => z.val i) (b.sum_repr ⟨v, hv⟩)
    have hcast : integerPoint v = (basisMatrix b).map (Int.castRingHom ℝ) *ᵥ integerPoint u := by
      rw [← hu]
      exact funext ((Int.castRingHom ℝ).map_mulVec _ _)
    refine ⟨u ⬝ᵥ y, ?_⟩
    rw [hcast, ← dotProduct_transpose_mulVec, ← transpose_map, ← hy]
    exact (Int.castRingHom ℝ).map_dotProduct _ _

private theorem exists_mulVec_cosets [DecidableEq ι] (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) :
    ∃ S : Finset (ι → ℝ), S.card = A.det.natAbs ∧
      (∀ x, A.map (Int.castRingHom ℝ) *ᵥ x ∈ Set.range integerPoint ↔
        ∃ r : S, ∃ z : ι → ℤ, x = r.val + integerPoint z) ∧
      Function.Injective (fun p : S × (ι → ℤ) => p.1.val + integerPoint p.2) := by
  classical
  let N := A.mulVecLin.range
  let e := LinearEquiv.ofInjective A.mulVecLin (mulVec_injective_of_det_ne_zero hA)
  have hcard : A.det.natAbs = Nat.card ((ι → ℤ) ⧸ N) := by
    rw [← det_mulVecLin]
    exact Submodule.natAbs_det_equiv N e
  have : Finite ((ι → ℤ) ⧸ N) :=
    Nat.finite_of_card_ne_zero (hcard ▸ Int.natAbs_ne_zero.mpr hA)
  let := Fintype.ofFinite ((ι → ℤ) ⧸ N)
  let B := A.map (Int.castRingHom ℝ)
  have hB : B.det ≠ 0 := by
    change ((Int.castRingHom ℝ).mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hA
  let f := LinearEquiv.ofInjectiveEndo B.mulVecLin (mulVec_injective_of_det_ne_zero hB)
  let r : ((ι → ℤ) ⧸ N) → ι → ℝ := fun c => f.symm (integerPoint c.out)
  have hr (c : (ι → ℤ) ⧸ N) : f (r c) = integerPoint c.out := f.apply_symm_apply _
  have hf (z : ι → ℤ) : f (integerPoint z) = integerPoint (A *ᵥ z) :=
    (funext ((Int.castRingHom ℝ).map_mulVec A z)).symm
  have hadd (c : (ι → ℤ) ⧸ N) (z : ι → ℤ) :
      f (r c + integerPoint z) = integerPoint (c.out + A *ᵥ z) := by
    rw [map_add, hr, hf]
    ext i
    simp [integerPoint]
  have hinj : Function.Injective (integerPoint (ι := ι)) := by
    intro x y h
    exact funext fun i => Int.cast_injective (α := ℝ) (congrFun h i)
  have hrinj : Function.Injective r := by
    intro c d h
    have he : c.out = d.out := hinj (by rw [← hr, ← hr, h])
    simpa only [Submodule.Quotient.mk_out] using congrArg (Submodule.Quotient.mk (p := N)) he
  let S := Finset.univ.image r
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [hcard, Nat.card_eq_fintype_card, Finset.card_image_of_injective _ hrinj,
      Finset.card_univ]
  · intro x
    constructor
    · rintro ⟨y, hy⟩
      let c := N.mkQ y
      have hyc : y - c.out ∈ N := (Submodule.Quotient.eq N).mp
        (Submodule.Quotient.mk_out c).symm
      obtain ⟨z, hz⟩ := hyc
      refine ⟨⟨r c, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩, z, f.injective ?_⟩
      change f x = f (r c + integerPoint z)
      change integerPoint y = f x at hy
      change A *ᵥ z = y - c.out at hz
      rw [hadd, hz, add_sub_cancel, hy]
    · rintro ⟨⟨a, ha⟩, z, rfl⟩
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
      exact ⟨_, (hadd c z).symm⟩
  · rintro ⟨⟨a, ha⟩, z⟩ ⟨⟨b, hb⟩, w⟩ h
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hb
    change r c + integerPoint z = r d + integerPoint w at h
    have hcd := congrArg f h
    rw [hadd, hadd] at hcd
    have hq (t : (ι → ℤ) ⧸ N) (v : ι → ℤ) : N.mkQ (t.out + A *ᵥ v) = t := by
      rw [map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_out, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero N).mpr (show A *ᵥ v ∈ N from ⟨v, rfl⟩), add_zero]
    have he := congrArg N.mkQ (hinj hcd)
    rw [hq, hq] at he
    subst d
    exact Prod.ext rfl (hinj (add_left_cancel h))

theorem exists_integralRow_cosets (L : Submodule ℤ (ι → ℤ)) (h : Finite ((ι → ℤ) ⧸ L)) :
    ∃ S : Finset (ι → ℝ), S.card = Nat.card ((ι → ℤ) ⧸ L) ∧
      (∀ x, IsIntegralRow L x ↔ ∃ r : S, ∃ z : ι → ℤ, x = r.val + integerPoint z) ∧
      Function.Injective (fun p : S × (ι → ℤ) => p.1.val + integerPoint p.2) := by
  classical
  have hd := (Submodule.finiteQuotient_iff L).mp h
  rw [finrank_pi] at hd
  let b := (finBasisOfFinrankEq ℤ L hd).reindex (Fintype.equivFin ι).symm
  have hq : (basisMatrix b)ᵀ.det.natAbs = Nat.card ((ι → ℤ) ⧸ L) := by
    rw [det_transpose]
    exact Submodule.natAbs_det_basis_change (Pi.basisFun ℤ ι) L b
  have hdet : (basisMatrix b)ᵀ.det ≠ 0 :=
    Int.natAbs_ne_zero.mp (hq.symm ▸ Nat.card_pos.ne')
  obtain ⟨S, hS, hmem, hinj⟩ := exists_mulVec_cosets _ hdet
  exact ⟨S, hS.trans hq, fun x => (isIntegralRow_iff_basisMatrix b x).trans (hmem x), hinj⟩

theorem exists_graphDomain_row_cosets (κ : Type*) [Fintype κ] (L : Submodule ℤ (ι → ℤ))
    (h : Finite ((ι → ℤ) ⧸ L)) :
    ∃ S : Finset (ι → ℝ), S.card = Nat.card ((ι → ℤ) ⧸ L) ∧
      Nat.card (κ → S) = Nat.card ((ι → ℤ) ⧸ L) ^ Fintype.card κ ∧
      (∀ M : Matrix κ ι ℝ, L ≤ graphDomain M ↔
        ∃ r : κ → S, ∃ z : κ → ι → ℤ, ∀ i, M i = (r i).val + integerPoint (z i)) ∧
      Function.Injective (fun p : (κ → S) × (κ → ι → ℤ) =>
        fun i => (p.1 i).val + integerPoint (p.2 i)) := by
  obtain ⟨S, hS, hmem, hinj⟩ := exists_integralRow_cosets L h
  refine ⟨S, hS, ?_, ?_, ?_⟩
  · rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_eq_fintype_card, hS]
  · intro M
    simp only [le_graphDomain_iff, hmem]
    constructor
    · intro hM
      choose r z hz using hM
      exact ⟨r, z, hz⟩
    · rintro ⟨r, z, hz⟩ i
      exact ⟨r i, z i, hz i⟩
  · intro p q hpq
    have he (i : κ) : (p.1 i, p.2 i) = (q.1 i, q.2 i) := hinj (congrFun hpq i)
    exact Prod.ext (funext fun i => congrArg Prod.fst (he i))
      (funext fun i => congrArg Prod.snd (he i))

end Optimlib.RationalSubspace
