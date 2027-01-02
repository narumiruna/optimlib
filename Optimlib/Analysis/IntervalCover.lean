module

public import Optimlib.Analysis.IntegerSlab
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Module Finset PenalizedMinimizer

variable {ι : Type*} [Fintype ι]

local notation "Space" => Submodule ℝ (ι → ℝ)

def RowCover (E : Space) (B : ℝ) : Prop :=
  ∀ (z : ι → ℤ) (u : ι → ℝ), (∀ x ∈ E, integerPoint z ⬝ᵥ x = u ⬝ᵥ x) →
    ∃ k : ι → ℤ, (∀ x ∈ E, integerPoint k ⬝ᵥ x = integerPoint z ⬝ᵥ x) ∧
      ∀ i, |(k i : ℝ) - u i| ≤ B

def RowSeparated (E : Space) (s : Finset (ι → ℤ)) (B : ℝ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ u : ι → ℝ, (∀ i, |u i| ≤ B) →
    (∀ x ∈ E, integerPoint (a - b) ⬝ᵥ x = u ⬝ᵥ x) →
      ∀ x ∈ E, integerPoint (a - b) ⬝ᵥ x = 0

variable {E : Submodule ℝ (ι → ℝ)} {g : (ι → ℝ) →ₗ[ℝ] ℝ}
  {B D : ℝ} {a : ι → ℤ} {u : ι → ℝ}

omit [Fintype ι] in
private theorem row_adjust {x w : ι → ℝ} (hx : x ∈ E) (hw : w ∈ E) (hg : g w ≠ 0) :
    x - (g x / g w) • w ∈ E ⊓ LinearMap.ker g := by
  refine ⟨E.sub_mem hx (E.smul_mem _ hw), LinearMap.mem_ker.mpr ?_⟩
  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hg, sub_self]

omit [Fintype ι] in
private theorem row_int_sub (a b : ι → ℤ) :
    integerPoint (a - b) = integerPoint a - integerPoint b := by
  ext; simp [integerPoint]

theorem RowCover.restrict (h : RowCover E D) (hgw : ∃ w ∈ E, g w ≠ 0)
    (ha : ∀ x, g x = integerPoint a ⬝ᵥ x)
    (hu : ∀ x ∈ E, g x = u ⬝ᵥ x) (hb : ∀ i, |u i| ≤ B) :
    RowCover (E ⊓ LinearMap.ker g) (D + B) := by
  obtain ⟨w, hw, hgw⟩ := hgw
  intro z v hv
  let τ := (integerPoint z ⬝ᵥ w - v ⬝ᵥ w) / g w
  let y := z - ⌊τ⌋ • a
  let r := v + Int.fract τ • u
  have hy (x) : integerPoint y ⬝ᵥ x = integerPoint z ⬝ᵥ x - ⌊τ⌋ * g x := by
    rw [ha, row_int_sub, sub_dotProduct, show integerPoint (⌊τ⌋ • a) =
      (⌊τ⌋ : ℝ) • integerPoint a by ext; simp [integerPoint], smul_dotProduct, smul_eq_mul]
  have hr (x) (hx : x ∈ E) : integerPoint y ⬝ᵥ x = r ⬝ᵥ x := by
    have he := hv _ (row_adjust hx hw hgw)
    rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at he
    have ht : τ * g x = (g x / g w) * (integerPoint z ⬝ᵥ w - v ⬝ᵥ w) := by
      unfold τ; ring
    unfold r
    rw [hy, add_dotProduct, smul_dotProduct, smul_eq_mul, ← hu x hx]
    unfold Int.fract
    linarith only [ht, he]
  obtain ⟨k, hk, hk'⟩ := h y r hr
  refine ⟨k, fun x hx => ?_, fun i => ?_⟩
  · rw [hk x hx.1, hy, LinearMap.mem_ker.mp hx.2, mul_zero, sub_zero]
  refine (abs_sub_le _ (r i) _).trans (add_le_add (hk' i) ?_)
  unfold r
  rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply,
    smul_eq_mul, abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (hb i)

private noncomputable def row (a : ι → ℤ) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  dotProductBilin ℝ ℝ (integerPoint a)

private theorem row_sub (a b : ι → ℤ) (x : ι → ℝ) :
    (row a - row b) x = integerPoint (a - b) ⬝ᵥ x := by
  rw [row_int_sub, sub_dotProduct]; rfl

private theorem exists_row_cover_aux {s t : Finset (ι → ℤ)}
    {v : EuclideanSpace ℝ ι} {δ L c : ℝ}
    (hE : IsRational E) (hB : 0 ≤ B) (hL : 1 ≤ L)
    (h : IntegerSlab E row t v L c δ) (hc : RowCover E D)
    (ht : ∀ a ∈ s, ∃ i ∈ t, Set.EqOn (row i) (row a) (E : Set (ι → ℝ))) :
    ∃ F : Space, IsRational F ∧ RowSeparated F s B ∧
      RowCover F (D + finrank ℝ E * B) ∧
      distance v F * height F ≤ (4 * L) ^ finrank ℝ E * height E * δ := by
  induction hk : finrank ℝ E using Nat.strong_induction_on generalizing E t D δ with
  | ind k ih =>
    by_cases hsep : RowSeparated E s B
    · refine ⟨E, hE, hsep, ?_, ?_⟩
      · intro z u hu
        obtain ⟨m, hm, hm'⟩ := hc z u hu
        exact ⟨m, hm, fun i => (hm' i).trans (le_add_of_nonneg_right (by positivity))⟩
      obtain ⟨x, hx, hxv, -⟩ := h.fit
      have hv := HeightRange.approximates_iff_distance_le.mp
        (show HeightRange.Approximates δ v E from
          ⟨x, hx, (le_mul_of_one_le_left (norm_nonneg _) hL).trans hxv⟩)
      have hd := zero_le_one.trans (one_le_height E)
      have hδ := (mul_nonneg (zero_le_one.trans hL) (norm_nonneg _)).trans hxv
      rw [mul_comm (distance v E), mul_assoc]
      exact (mul_le_mul_of_nonneg_left hv hd).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith only [hL])))
    unfold RowSeparated at hsep
    push Not at hsep
    obtain ⟨a, ha, b, hb, y, hy, he, w, hw, hne⟩ := hsep
    obtain ⟨i, hi, hia⟩ := ht a ha
    obtain ⟨j, hj, hjb⟩ := ht b hb
    have heq (x) (hx : x ∈ E) : (row i - row j) x = integerPoint (a - b) ⬝ᵥ x := by
      rw [← row_sub, LinearMap.sub_apply, LinearMap.sub_apply, hia hx, hjb hx]
    have hne' := (heq w hw).trans_ne hne
    have hij : i ≠ j := fun h' => hne' (by rw [h', sub_self, LinearMap.zero_apply])
    obtain ⟨hF, hr, u, -, hreps, hu⟩ := h.restrict_pair hL hE hi hj hij
    have hc' := hc.restrict ⟨w, hw, hne'⟩ (row_sub i j)
      (fun x hx => (heq x hx).trans (he x hx)) hy
    set F := E ⊓ LinearMap.ker (row i - row j)
    have hF' : F ≤ E := inf_le_left
    have hu' : ∀ a ∈ s, ∃ i ∈ u, Set.EqOn (row i) (row a) (F : Set (ι → ℝ)) := by
      intro z hz
      obtain ⟨l, hl, hl'⟩ := ht z hz
      obtain ⟨r, hr, hr'⟩ := hreps l hl
      exact ⟨r, hr, fun _ hx => (hr' hx).trans (hl' (hF' hx))⟩
    obtain ⟨G, hG, hsep, hcov, hdist⟩ :=
      ih (finrank ℝ F) (by omega) hF hu hc' hu' rfl
    refine ⟨G, hG, hsep, ?_, ?_⟩
    · rw [← hk, ← hr, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * B),
        ← add_assoc]
      exact hcov
    · have hf := zero_lt_one.trans_le (one_le_height F)
      rw [← hk, ← hr, pow_succ]
      exact hdist.trans_eq (by field_simp)

/-- Tang and Lim, arXiv:2612.27844, Appendix B, (90) and (95). -/
theorem exists_row_cover (s : Finset (ι → ℤ)) (v : EuclideanSpace ℝ ι)
    {H δ c : ℝ} (hH : 1 ≤ Fintype.card ι * H) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hs : ∀ z ∈ s, ∀ i, |(z i : ℝ)| ≤ H)
    (hv : ∀ z ∈ s, |integerPoint z ⬝ᵥ v.ofLp - c| ≤ δ) :
    ∃ E : Space, IsRational E ∧ RowSeparated E s B ∧
      RowCover E (Fintype.card ι * B) ∧
      distance v E ≤ (4 * (Fintype.card ι * H)) ^ Fintype.card ι * δ := by
  classical
  let E := coordinate (univ : Finset ι)
  have hE (x : ι → ℝ) : x ∈ E := fun i hi => (hi (mem_univ i)).elim
  have hslab : IntegerSlab E row s v (Fintype.card ι * H) c δ := by
    refine ⟨?_, ?_, ?_, v.ofLp, hE _, by simpa, hv⟩
    · intro a _ z _
      refine ⟨a ⬝ᵥ z, ?_⟩
      change integerPoint a ⬝ᵥ integerPoint z = _
      simp [dotProduct, integerPoint]
    · intro a ha x _
      change |integerPoint a ⬝ᵥ x| ≤ _
      rw [mul_assoc, ← nsmul_eq_mul, ← card_univ]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hs a ha i) (by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (WithLp.toLp 2 x) i)
        (abs_nonneg _) ((abs_nonneg _).trans (hs a ha i))
    · intro a _ b _ he
      funext i
      have hx : integerPoint a ⬝ᵥ Pi.single i 1 = integerPoint b ⬝ᵥ Pi.single i 1 :=
        he (hE _)
      rwa [dotProduct_single_one, dotProduct_single_one, integerPoint, integerPoint,
        Int.cast_inj] at hx
  have hc : RowCover E 0 := by
    intro z u hu
    refine ⟨z, fun _ _ => rfl, fun i => ?_⟩
    have hx := hu _ (hE (Pi.single i 1))
    rw [dotProduct_single_one, dotProduct_single_one] at hx
    rw [← hx]; simp [integerPoint]
  obtain ⟨F, hF, hf, hb, hd⟩ := exists_row_cover_aux (isRational_coordinate univ)
    hB hH hslab hc (s := s) (fun z hz => ⟨z, hz, fun _ _ => rfl⟩)
  rw [finrank_coordinate, card_univ, zero_add] at hb
  rw [finrank_coordinate, card_univ, height_coordinate, mul_one] at hd
  exact ⟨F, hF, hf, hb, (le_mul_of_one_le_right Metric.infDist_nonneg
    (one_le_height F)).trans hd⟩

end Optimlib.RationalSubspace
