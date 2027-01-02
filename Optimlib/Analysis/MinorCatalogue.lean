module

public import Optimlib.Analysis.LabelMinor
public import Optimlib.Analysis.LabelAlphabet
import Optimlib.Analysis.LabelProjection
import Optimlib.Analysis.LabelChange
import Optimlib.Analysis.IndexBasis
import Optimlib.Analysis.IndexCatalogue
import Optimlib.Analysis.HeightMinor

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Module Matrix Finset

variable {ι : Type*} {e : ℕ} {D : ℝ} {E : Submodule ℝ (ι → ℝ)}

local notation "M" => Matrix (Fin e) (Fin e) ℤ

def minorLabels (K : M) : Set (Fin e → ℤ) :=
  {q | ∃ t : Fin e → ℝ, (∀ j, |t j| ≤ 1) ∧ ∀ i, (q i : ℝ) = ∑ j, t j * (K i j : ℝ)}

structure LabelMinor (E : Submodule ℝ (ι → ℝ)) (K : M)
    (b : Basis (Fin e) ℤ (integerLattice E)) (p : Fin e → ι) : Prop where
  det : K.det ≠ 0
  eq : K = of fun i j => (b i).val (p j)
  columns : ∀ k, IsLabel b p (fun i => (b i).val k)

theorem LabelMinor.mem {K : M} {b : Basis (Fin e) ℤ (integerLattice E)} {p : Fin e → ι}
    (h : LabelMinor E K b p) (q : Fin e → ℤ) : q ∈ minorLabels K ↔ IsLabel b p q := by
  rw [h.eq]
  rfl

theorem minorLabels_bound {K : M} (hK : ∀ i j, |(K i j : ℝ)| ≤ D)
    {q : Fin e → ℤ} (hq : q ∈ minorLabels K) :
    ∀ i, |(q i : ℝ)| ≤ (e : ℝ) * D := by
  obtain ⟨t, ht, h⟩ := hq
  intro i
  rw [h]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h₁ (j : Fin e) (_ : j ∈ univ) : |t j * (K i j : ℝ)| ≤ D := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ht j)).trans (hK i j)
  simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul] using sum_le_card_nsmul _ _ D h₁

theorem minorLabels_norm {K : M} (hK : ∀ i j, |(K i j : ℝ)| ≤ D)
    {q : Fin e → ℤ} (hq : q ∈ minorLabels K) :
    ‖WithLp.toLp 2 (integerPoint q)‖ ≤ (e : ℝ) ^ 2 * D := by
  have he : WithLp.toLp 2 (integerPoint q) =
      ∑ i, PiLp.single 2 (β := fun _ => ℝ) i (integerPoint q i) := by
    ext i
    simp
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp only [PiLp.norm_single]
  have h₁ (i : Fin e) (_ : i ∈ univ) : ‖integerPoint q i‖ ≤ (e : ℝ) * D := by
    rw [Real.norm_eq_abs]
    exact minorLabels_bound hK hq i
  simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul, sq, mul_assoc] using
    sum_le_card_nsmul _ _ _ h₁

variable [Fintype ι]

theorem LabelMinor.alphabet {K : M} {b : Basis (Fin e) ℤ (integerLattice E)}
    {p : Fin e → ι} (h : LabelMinor E K b p) (he : 1 ≤ e) :
    (minorLabels K).Finite ∧ 3 ≤ (minorLabels K).ncard ∧
      ((minorLabels K).ncard : ℝ) ≤ 3 ^ e * height E ∧
      ∀ k, (fun i => (b i).val k) ∈ minorLabels K := by
  have : Nonempty (Fin e) := Fin.pos_iff_nonempty.mp he
  have hd := h.det
  rw [h.eq] at hd
  rw [show minorLabels K = {q | IsLabel b p q} from Set.ext h.mem]
  exact ⟨finite_labels b p hd, three_le_ncard_labels b p hd,
    by simpa using ncard_labels_le b p hd, h.columns⟩

/-- Tang and Lim, arXiv:2612.27844, Appendix E, (123)–(125). -/
theorem exists_minor_catalogue :
    ∃ C : ℝ, 0 < C ∧ ∀ e : ℕ, 1 ≤ e → ∀ D : ℝ, 1 ≤ D →
      ∃ T : Finset (Matrix (Fin e) (Fin e) ℤ), (T.card : ℝ) ≤ C * D ^ (e + 1) ∧
        (∀ K ∈ T, ∀ i j, |(K i j : ℝ)| ≤ D) ∧
        ∀ {ι : Type*} [Fintype ι] (E : Submodule ℝ (ι → ℝ)), IsRational E →
          finrank ℝ E = e → height E ≤ D →
          ∃ K ∈ T, ∃ (b : Basis (Fin e) ℤ (integerLattice E)) (p : Fin e → ι), LabelMinor E K b p := by
  classical
  obtain ⟨C, hC, hc⟩ := exists_index_catalogue
  refine ⟨C, hC, fun e he D hD => ?_⟩
  obtain ⟨S, hs, hS⟩ := hc e he D hD
  choose f hf using fun L : S => exists_index_basis L.val ((hS _).mp L.property).1
  let K (L : S) := of fun i j => (f L i).val j
  refine ⟨univ.image K, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr ((card_image_le).trans_eq (by simp))).trans hs
  · intro A hA i j
    obtain ⟨L, _, rfl⟩ := mem_image.mp hA
    refine le_trans ?_ ((hS L.val).mp L.property).2
    change |((f L i).val j : ℝ)| ≤ _
    exact_mod_cast hf L i j
  intro ι _ E hE hr hd
  let b := finBasisOfFinrankEq ℤ (integerLattice E) (hE.finrank_integerLattice.trans hr)
  obtain ⟨p, hp, hall⟩ := exists_label_minor b
  have hl : (labelProjection E p).range ∈ S := by
    rw [hS, labelProjection_index b p]
    refine ⟨Int.natAbs_pos.mpr hp, ?_⟩
    simpa only [Nat.cast_natAbs, Int.cast_abs] using (abs_minor_le_height b p).trans hd
  let L : S := ⟨_, hl⟩
  let g := LinearEquiv.ofInjective (labelProjection E p) (labelProjection_injective b p hp)
  let c := (f L).map g.symm
  have hK : K L = of fun i j => (c i).val (p j) := by
    ext i j
    have heq : g (c i) = f L i := by simp [c]
    exact congrFun (congrArg Subtype.val heq.symm) j
  refine ⟨K L, mem_image.mpr ⟨L, mem_univ _, rfl⟩, c, p, ?_, hK, labels_of_basis_change b c p hall⟩
  rw [hK, ← Int.natAbs_pos, ← labelProjection_index c p]
  exact ((hS _).mp hl).1

end Optimlib.RationalSubspace
