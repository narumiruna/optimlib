module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

noncomputable def latticeIndex {s : ℕ} (L : Submodule ℤ (Fin s → ℤ)) : ℕ :=
  Nat.card ((Fin s → ℤ) ⧸ L)

variable {s : ℕ}

private def headMap : (Fin (s + 1) → ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.proj 0

private def tailIncl : (Fin s → ℤ) →ₗ[ℤ] (Fin (s + 1) → ℤ) :=
  (Fin.consLinearEquiv ℤ (fun _ => ℤ)).toLinearMap.comp (LinearMap.inr ℤ ℤ _)

private theorem range_tailIncl :
    (tailIncl (s := s)).toAddMonoidHom.range = headMap.toAddMonoidHom.ker := by
  ext x
  change (∃ v, Fin.cons (0 : ℤ) v = x) ↔ x 0 = 0
  constructor
  · rintro ⟨v, rfl⟩
    exact Fin.cons_zero _ _
  · intro hx
    exact ⟨Fin.tail x, hx ▸ Fin.cons_self_tail x⟩

private def headImage (L : Submodule ℤ (Fin (s + 1) → ℤ)) : AddSubgroup ℤ :=
  L.toAddSubgroup.map headMap.toAddMonoidHom

private def tailLattice (L : Submodule ℤ (Fin (s + 1) → ℤ)) : Submodule ℤ (Fin s → ℤ) :=
  L.comap tailIncl

private theorem latticeIndex_step (L : Submodule ℤ (Fin (s + 1) → ℤ)) :
    latticeIndex L = (headImage L).index * latticeIndex (tailLattice L) := by
  have h : Function.Surjective (headMap (s := s)).toAddMonoidHom :=
    fun z => ⟨fun _ => z, rfl⟩
  change L.toAddSubgroup.index = (L.toAddSubgroup.map headMap.toAddMonoidHom).index *
    (L.toAddSubgroup.comap tailIncl.toAddMonoidHom).index
  rw [AddSubgroup.index_map, AddMonoidHom.range_eq_top.mpr h, AddSubgroup.index_top, mul_one,
    AddSubgroup.index_comap, range_tailIncl, mul_comm, ← AddSubgroup.relIndex_sup_left,
    AddSubgroup.relIndex_mul_index le_sup_left]

private theorem int_subgroup_eq (H : AddSubgroup ℤ) :
    H = AddSubgroup.zmultiples (H.index : ℤ) := by
  obtain ⟨z, rfl⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp inferInstance
  rw [Int.index_zmultiples, Int.zmultiples_natAbs]

private def extension (a : ℕ) (J : Submodule ℤ (Fin s → ℤ)) (c : (Fin s → ℤ) ⧸ J) :
    Submodule ℤ (Fin (s + 1) → ℤ) :=
  (Submodule.span ℤ {((a : ℤ), c)}).comap
    (headMap.prod (J.mkQ.comp (LinearMap.funLeft ℤ ℤ Fin.succ)))

private theorem mem_extension {a : ℕ} {J : Submodule ℤ (Fin s → ℤ)} {c : (Fin s → ℤ) ⧸ J}
    {x : Fin (s + 1) → ℤ} :
    x ∈ extension a J c ↔ ∃ m : ℤ, m * a = x 0 ∧ m • c = J.mkQ (Fin.tail x) := by
  rw [extension, Submodule.mem_comap, Submodule.mem_span_singleton]
  exact exists_congr fun _ => Prod.ext_iff

private theorem cons_mem_extension {a : ℕ} (ha : 0 < a) {J : Submodule ℤ (Fin s → ℤ)}
    {c : (Fin s → ℤ) ⧸ J} {v : Fin s → ℤ} :
    Fin.cons (a : ℤ) v ∈ extension a J c ↔ c = J.mkQ v := by
  simp [mem_extension, mul_eq_right₀ (Int.natCast_ne_zero.mpr ha.ne')]

private theorem extension_injective {a : ℕ} (ha : 0 < a) (J : Submodule ℤ (Fin s → ℤ)) :
    Function.Injective (extension a J) := by
  intro c d h
  have hc : Fin.cons (a : ℤ) c.out ∈ extension a J c :=
    (cons_mem_extension ha).mpr (Submodule.Quotient.mk_out c).symm
  rw [h, cons_mem_extension ha, Submodule.mkQ_apply, Submodule.Quotient.mk_out] at hc
  exact hc.symm

private theorem extension_data {a : ℕ} (ha : 0 < a) (J : Submodule ℤ (Fin s → ℤ))
    (c : (Fin s → ℤ) ⧸ J) :
    (headImage (extension a J c)).index = a ∧ tailLattice (extension a J c) = J := by
  constructor
  · have h : headImage (extension a J c) = AddSubgroup.zmultiples (a : ℤ) := by
      refine le_antisymm ?_ (AddSubgroup.zmultiples_le.mpr ?_)
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨m, hm, _⟩ := mem_extension.mp hx
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, hm⟩
      · exact ⟨Fin.cons (a : ℤ) c.out,
          (cons_mem_extension ha).mpr (Submodule.Quotient.mk_out c).symm, rfl⟩
    rw [h, Int.index_zmultiples, Int.natAbs_natCast]
  · ext v
    change Fin.cons (0 : ℤ) v ∈ extension a J c ↔ v ∈ J
    simp only [mem_extension, Fin.cons_zero, Fin.tail_cons,
      mul_eq_zero_iff_right (Int.natCast_ne_zero.mpr ha.ne'), exists_eq_left, zero_smul]
    exact eq_comm.trans (Submodule.Quotient.mk_eq_zero J)

private theorem range_extension {a : ℕ} (ha : 0 < a) (J : Submodule ℤ (Fin s → ℤ)) :
    Set.range (extension a J) = {L | (headImage L).index = a ∧ tailLattice L = J} := by
  ext L
  constructor
  · rintro ⟨c, rfl⟩
    exact extension_data ha J c
  · rintro ⟨hd, rfl⟩
    have himage := int_subgroup_eq (headImage L)
    rw [hd] at himage
    have haL : (a : ℤ) ∈ headImage L := himage.symm ▸ AddSubgroup.mem_zmultiples _
    obtain ⟨v, hv, hv₀⟩ := haL
    change v ∈ L at hv
    change v 0 = (a : ℤ) at hv₀
    refine ⟨(tailLattice L).mkQ (Fin.tail v), ?_⟩
    ext x
    rw [mem_extension]
    have hmem (m : ℤ) (hm : m * a = x 0) :
        m • (tailLattice L).mkQ (Fin.tail v) = (tailLattice L).mkQ (Fin.tail x) ↔ x ∈ L := by
      rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have hzero : (m • v - x) 0 = 0 := by simp [hv₀, hm]
      change Fin.cons (0 : ℤ) (Fin.tail (m • v - x)) ∈ L ↔ x ∈ L
      rw [← hzero, Fin.cons_self_tail, L.sub_mem_iff_right (L.smul_mem m hv)]
    constructor
    · rintro ⟨m, hm, hx⟩
      exact (hmem m hm).mp hx
    · intro hx
      have hx₀ : x 0 ∈ headImage L := ⟨x, hx, rfl⟩
      rw [himage] at hx₀
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hx₀
      exact ⟨m, hm, (hmem m hm).mpr hx⟩

theorem exists_index_split (L : Submodule ℤ (Fin (s + 1) → ℤ)) (hL : 0 < latticeIndex L) :
    ∃ (a : ℕ) (J : Submodule ℤ (Fin s → ℤ)) (v : Fin s → ℤ),
      latticeIndex L = a * latticeIndex J ∧ (∀ i, |v i| ≤ (latticeIndex J : ℤ)) ∧
      ∀ x, x ∈ L ↔ ∃ m : ℤ, m * a = x 0 ∧ Fin.tail x - m • v ∈ J := by
  rw [latticeIndex_step] at hL
  have ha := Nat.pos_of_mul_pos_right hL
  let J := tailLattice L
  obtain ⟨c, hc⟩ := Set.mem_range.mp (show L ∈ Set.range (extension (headImage L).index J) by
    rw [range_extension ha]; exact ⟨rfl, rfl⟩)
  let q := (latticeIndex J : ℤ)
  have hq : 0 < q := Int.natCast_pos.mpr (Nat.pos_of_mul_pos_left hL)
  let v := fun i => c.out i % q
  have hv : J.mkQ v = c := by
    rw [← Submodule.Quotient.mk_out c, Submodule.mkQ_apply, eq_comm, Submodule.Quotient.eq]
    have he : c.out - v = latticeIndex J • (fun i => c.out i / q) := by
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, v]
      exact sub_eq_of_eq_add' (Int.emod_add_mul_ediv _ q).symm
    rw [he]
    exact J.toAddSubgroup.nsmul_index_mem _
  refine ⟨_, J, v, latticeIndex_step L, fun i => ?_, fun x => ?_⟩
  · rw [abs_of_nonneg (Int.emod_nonneg _ hq.ne')]
    exact (Int.emod_lt_of_pos _ hq).le
  conv => lhs; rw [← hc, mem_extension, ← hv]
  refine exists_congr fun m => and_congr_right fun _ => ?_
  rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, eq_comm, Submodule.Quotient.eq]

theorem exists_index_step_ncard (s : ℕ) :
    ∃ (d : Submodule ℤ (Fin (s + 1) → ℤ) → ℕ)
      (K : Submodule ℤ (Fin (s + 1) → ℤ) → Submodule ℤ (Fin s → ℤ)),
      (∀ L, latticeIndex L = d L * latticeIndex (K L)) ∧
      ∀ (a : ℕ) (J : Submodule ℤ (Fin s → ℤ)),
        0 < a → Set.ncard {L | d L = a ∧ K L = J} = latticeIndex J := by
  refine ⟨fun L => (headImage L).index, tailLattice, latticeIndex_step, ?_⟩
  intro a J ha
  rw [← range_extension ha J]
  exact Set.ncard_range_of_injective (extension_injective ha J)

theorem exists_index_step (s : ℕ) :
    ∃ (d : Submodule ℤ (Fin (s + 1) → ℤ) → ℕ)
      (K : Submodule ℤ (Fin (s + 1) → ℤ) → Submodule ℤ (Fin s → ℤ)),
      (∀ L, latticeIndex L = d L * latticeIndex (K L)) ∧
      ∀ (T : Finset (Submodule ℤ (Fin (s + 1) → ℤ))) (a : ℕ) (J : Submodule ℤ (Fin s → ℤ)),
        0 < a → 0 < latticeIndex J → (∀ L ∈ T, d L = a ∧ K L = J) → T.card ≤ latticeIndex J := by
  obtain ⟨d, K, hindex, hcard⟩ := exists_index_step_ncard s
  refine ⟨d, K, hindex, ?_⟩
  intro T a J ha hJ hT
  rw [← Set.ncard_coe_finset, ← hcard a J ha]
  exact Set.ncard_le_ncard (fun L hL => hT L hL)
    (Set.finite_of_ncard_ne_zero ((hcard a J ha).symm ▸ hJ.ne'))

end Optimlib.RationalSubspace
