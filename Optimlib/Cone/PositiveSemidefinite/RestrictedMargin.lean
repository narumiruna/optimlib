module

public import Optimlib.Cone.PositiveSemidefinite.MarginMinimax
public import Optimlib.Cone.PositiveSemidefinite.MarginProduct

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace Optimlib

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]

local notation "S" => SymmetricMatrix ι
local notation "V" => EuclideanSpace ℝ κ

def sdpPrimalMarginOn (A : S →L[ℝ] V) (b : V) (E : Submodule ℝ V) : ℝ :=
  sSup ((fun x => min (A.adjoint x).minEigenvalue (-⟪b, x⟫)) ''
    {x : V | x ∈ E ∧ ‖x.ofLp‖ = 1})

def sdpDualMarginOn (A : S →L[ℝ] V) (c : S) (E : Submodule ℝ V) : ℝ :=
  sSup ((fun p : ℝ × V => (p.1 • c + A.adjoint p.2).minEigenvalue) ''
    {p | p.2 ∈ E ∧ 0 ≤ p.1 ∧ ‖(p.1, p.2.ofLp)‖ = 1})

private theorem isCompact_norm_one_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] [ProperSpace Y] (e : X ≃ₜ Y) : IsCompact {x | ‖e x‖ = 1} := by
  simpa only [Metric.sphere, dist_zero_right, preimage_ofPred_eq] using
    e.isCompact_preimage.mpr (isCompact_sphere 0 1)

variable {E : Submodule ℝ (EuclideanSpace ℝ κ)}

theorem isGreatest_sdpPrimalMarginOn (A : S →L[ℝ] V) (b : V) (hE : E ≠ ⊥) :
    IsGreatest ((fun x => min (A.adjoint x).minEigenvalue (-⟪b, x⟫)) ''
      {x : V | x ∈ E ∧ ‖x.ofLp‖ = 1}) (sdpPrimalMarginOn A b E) := by
  have hk : IsCompact {x : V | x ∈ E ∧ ‖x.ofLp‖ = 1} :=
    (isCompact_norm_one_of_homeomorph (EuclideanSpace.equiv κ ℝ).toHomeomorph).inter_left
      E.isClosed_of_finiteDimensional
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
  have hn : {x : V | x ∈ E ∧ ‖x.ofLp‖ = 1}.Nonempty :=
    ⟨‖x.ofLp‖⁻¹ • x, E.smul_mem _ hx,
      norm_smul_inv_norm (𝕜 := ℝ) ((WithLp.ofLp_eq_zero 2).not.mpr hx0)⟩
  exact (hk.image (by fun_prop)).isGreatest_sSup (hn.image _)

theorem isGreatest_sdpDualMarginOn (A : S →L[ℝ] V) (c : S) (E : Submodule ℝ V) :
    IsGreatest ((fun p : ℝ × V => (p.1 • c + A.adjoint p.2).minEigenvalue) ''
      {p | p.2 ∈ E ∧ 0 ≤ p.1 ∧ ‖(p.1, p.2.ofLp)‖ = 1}) (sdpDualMarginOn A c E) := by
  let e := (Homeomorph.refl ℝ).prodCongr (EuclideanSpace.equiv κ ℝ).toHomeomorph
  have hk : IsCompact {p : ℝ × V | p.2 ∈ E ∧ 0 ≤ p.1 ∧ ‖(p.1, p.2.ofLp)‖ = 1} :=
    ((isCompact_norm_one_of_homeomorph e).inter_left
      (isClosed_le continuous_const continuous_fst)).inter_left
        (E.isClosed_of_finiteDimensional.preimage continuous_snd)
  have hn : {p : ℝ × V | p.2 ∈ E ∧ 0 ≤ p.1 ∧ ‖(p.1, p.2.ofLp)‖ = 1}.Nonempty :=
    ⟨(1, 0), E.zero_mem, zero_le_one, by simp [Prod.norm_def]⟩
  exact (hk.image (by fun_prop)).isGreatest_sSup (hn.image _)

theorem sdpPrimalMarginOn_le (A : S →L[ℝ] V) (b : V) (hE : E ≠ ⊥) :
    sdpPrimalMarginOn A b E ≤ sdpPrimalMargin A b := by
  obtain ⟨x, _, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
  obtain ⟨i, _⟩ := Function.ne_iff.mp ((WithLp.ofLp_eq_zero 2).not.mpr hx)
  let : Nonempty κ := ⟨i⟩
  exact (isGreatest_sdpPrimalMarginOn A b hE).mono (isGreatest_sdpPrimalMargin A b)
    (image_mono fun _ hx => hx.2)

theorem sdpDualMarginOn_le (A : S →L[ℝ] V) (c : S) (E : Submodule ℝ V) :
    sdpDualMarginOn A c E ≤ sdpDualMargin A c :=
  (isGreatest_sdpDualMarginOn A c E).mono (isGreatest_sdpDualMargin A c)
    (image_mono fun _ hx => hx.2)

variable {A : SymmetricMatrix ι →L[ℝ] EuclideanSpace ℝ κ} {b : EuclideanSpace ℝ κ}
  {c : SymmetricMatrix ι} {ε B : ℝ}

theorem exists_sdpPrimalMarginOn_witnesses (hE : E ≠ ⊥) (hε : 0 ≤ ε)
    (hl : -ε ≤ sdpPrimalMarginOn A b E) (hu : sdpPrimalMargin A b ≤ ε) :
    ∃ x ∈ E, ∃ (Y : S) (u : ℝ), ‖x.ofLp‖ = 1 ∧
      min (A.adjoint x).minEigenvalue (-⟪b, x⟫) = sdpPrimalMarginOn A b E ∧
      ⟪b, x⟫ ≤ ε ∧ (A.adjoint x + ε • (1 : S)).toMatrix.PosSemidef ∧
      Y.toMatrix.PosSemidef ∧ 0 ≤ u ∧ ⟪(1 : S), Y⟫ + u = 1 ∧
      ∑ i, |A Y i - u * b i| = max (sdpPrimalMargin A b) 0 ∧
      ∑ i, |A Y i - u * b i| ≤ ε ∧ ⟪A.adjoint x + ε • (1 : S), Y⟫ ≤ 2 * ε := by
  obtain ⟨x, ⟨hxE, hx⟩, he⟩ := (isGreatest_sdpPrimalMarginOn A b hE).1
  obtain ⟨Y, u, hY, hu', ht, hr⟩ := exists_sdpPrimalMargin_minimizer A b
  obtain ⟨hm, hb⟩ := le_min_iff.mp (hl.trans_eq he.symm)
  have hr' := hr.le.trans (max_le hu hε)
  refine ⟨x, hxE, Y, u, hx, he, neg_le_neg_iff.mp hb, ?_, hY, hu', ht, hr, hr', ?_⟩
  · simpa only [neg_smul, sub_neg_eq_add] using
      (SymmetricMatrix.le_minEigenvalue_iff _ _).mp hm
  · simpa using sdpPrimalMargin_product_le (A' := A) hx.le (neg_le_neg_iff.mp hb) hu' ht hr'

theorem exists_sdpDualMarginOn_witnesses (hε : 0 ≤ ε)
    (hl : -ε ≤ sdpDualMarginOn A c E) (hu : sdpDualMargin A c ≤ ε) :
    ∃ x ∈ E, ∃ (Y : S) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ ‖(t, x.ofLp)‖ = 1 ∧
      (t • c + A.adjoint x).minEigenvalue = sdpDualMarginOn A c E ∧
      (t • c + A.adjoint x + ε • (1 : S)).toMatrix.PosSemidef ∧
      Y.toMatrix.PosSemidef ∧ ⟪(1 : S), Y⟫ = 1 ∧
      max ⟪c, Y⟫ 0 + ∑ i, |A Y i| = max (sdpDualMargin A c) 0 ∧
      max ⟪c, Y⟫ 0 + ∑ i, |A Y i| ≤ ε ∧ ⟪t • c + A.adjoint x + ε • (1 : S), Y⟫ ≤ 2 * ε := by
  obtain ⟨⟨t, x⟩, ⟨hxE, ht, hx⟩, he⟩ := (isGreatest_sdpDualMarginOn A c E).1
  obtain ⟨Y, hY, htr, hr⟩ := exists_sdpDualMargin_minimizer A c
  have hr' := hr.le.trans (max_le hu hε)
  refine ⟨x, hxE, Y, t, ht, ?_, hx, he, ?_, hY, htr, hr, hr', ?_⟩
  · exact (le_abs_self t).trans ((le_max_left ‖t‖ ‖x.ofLp‖).trans_eq hx)
  · simpa only [neg_smul, sub_neg_eq_add] using
      (SymmetricMatrix.le_minEigenvalue_iff _ _).mp (hl.trans_eq he.symm)
  · simpa using sdpDualMargin_product_le (A' := A) (x := x) ht hx.le htr hr'

private theorem restrictedMargin_tolerance_le (hB : 16 ≤ B) :
    (B ^ 56)⁻¹ ≤ 1 / (2 * B) := by
  have hB₁ : 1 ≤ B := by linarith
  have hB₀ : 0 < B := by linarith
  field_simp
  exact (show 2 ≤ B by linarith).trans (le_self_pow₀ hB₁ (by decide))

theorem exists_sdpPrimalMarginOn_normalized_witness (hE : E ≠ ⊥) (hB : 16 ≤ B)
    (hA : ∀ Z : S, Z.toMatrix.PosSemidef → ∑ i, |A Z i| ≤ B * ⟪(1 : S), Z⟫)
    (hb : B⁻¹ ≤ ‖b.ofLp‖) (hl : -(B ^ 56)⁻¹ ≤ sdpPrimalMarginOn A b E)
    (hu : sdpPrimalMargin A b ≤ (B ^ 56)⁻¹) :
    ∃ x ∈ E, ∃ (Y : S) (u : ℝ), ‖x.ofLp‖ = 1 ∧ 0 ≤ u ∧ Y.toMatrix.PosSemidef ∧
      ⟪(1 : S), Y⟫ = 1 ∧ ∑ i, |A Y i - u * b i| ≤ 4 * B ^ 2 * (B ^ 56)⁻¹ ∧
      (A.adjoint x + (B ^ 48)⁻¹ • (1 : S)).toMatrix.PosDef ∧
      ⟪A.adjoint x + (B ^ 48)⁻¹ • (1 : S), Y⟫ ≤ 2 * (B ^ 48)⁻¹ := by
  have hB₁ : 1 ≤ B := by linarith
  have hB₀ : 0 < B := by linarith
  have hε : 0 ≤ (B ^ 56)⁻¹ := by positivity
  obtain ⟨x, hxE, Y, u, hx, he, _, _, hY, hu', ht, _, hr, hp⟩ :=
    exists_sdpPrimalMarginOn_witnesses hE hε hl hu
  have hm := (le_min_iff.mp (hl.trans_eq he.symm)).1
  have hμ : 1 / (2 * B ^ 2) ≤ ‖x.ofLp‖ := by
    rw [hx, div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ hB₁ (n := 2)]
  have hν := sdpPrimalMargin_trace_lower_bound hB₁ (restrictedMargin_tolerance_le hB)
    hA hb hY hu' ht hr
  have hn : 0 ≤ ⟪(1 : S), Y⟫ := le_trans (by positivity) hν
  obtain ⟨_, hY', ht'⟩ := sdpMargin_normalized_witness hB₀ hμ hν hY
  obtain ⟨_, hZ, hz, hd⟩ := sdpMargin_normalized_product_le hB hε le_rfl hμ hν hm hp
  refine ⟨x, hxE, _, _, hx, mul_nonneg (inv_nonneg.mpr hn) hu', hY', ht',
    sdpMargin_normalized_residual_le hB₀ hε hν hr, ?_, ?_⟩
  · simpa only [hx, inv_one, one_smul] using hZ
  · simpa only [hx, inv_one, one_smul] using hz.trans hd

theorem exists_sdpDualMarginOn_normalized_witness (hB : 16 ≤ B)
    (hA : ∀ Z : S, Z.toMatrix.PosSemidef → ∑ i, |A Z i| ≤ B * ⟪(1 : S), Z⟫)
    (hc : c.minEigenvalue ≤ -B⁻¹) (hl : -(B ^ 56)⁻¹ ≤ sdpDualMarginOn A c E)
    (hu : sdpDualMargin A c ≤ (B ^ 56)⁻¹) :
    ∃ x ∈ E, ∃ (Y : S) (t : ℝ), ‖x.ofLp‖ = 1 ∧ 0 ≤ t ∧ Y.toMatrix.PosSemidef ∧
      ⟪(1 : S), Y⟫ = 1 ∧ ∑ i, |A Y i| ≤ 4 * B ^ 2 * (B ^ 56)⁻¹ ∧
      (t • c + A.adjoint x + (B ^ 48)⁻¹ • (1 : S)).toMatrix.PosDef ∧
      ⟪t • c + A.adjoint x + (B ^ 48)⁻¹ • (1 : S), Y⟫ ≤ 2 * (B ^ 48)⁻¹ := by
  have hB₁ : 1 ≤ B := by linarith
  have hB₀ : 0 < B := by linarith
  have hε : 0 ≤ (B ^ 56)⁻¹ := by positivity
  obtain ⟨x, hxE, Y, t, ht, _, hx, he, _, hY, htr, _, hr, hp⟩ :=
    exists_sdpDualMarginOn_witnesses hε hl hu
  have hm := hl.trans_eq he.symm
  have hμ := sdpDualMargin_norm_lower_bound hB₁ (restrictedMargin_tolerance_le hB) hA hc ht hx hm
  have hν : 1 / (4 * B ^ 2) ≤ ⟪(1 : S), Y⟫ := by
    rw [htr, div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ hB₁ (n := 2)]
  obtain ⟨hx', _, _⟩ := sdpMargin_normalized_witness hB₀ hμ hν hY
  obtain ⟨_, hZ, hz, hd⟩ := sdpMargin_normalized_product_le hB hε le_rfl hμ hν hm hp
  refine ⟨‖x.ofLp‖⁻¹ • x, E.smul_mem _ hxE, Y, ‖x.ofLp‖⁻¹ * t, hx',
    mul_nonneg (by positivity) ht, hY, htr, ?_, ?_, ?_⟩
  · have hres := (le_add_of_nonneg_left (le_max_right _ _)).trans hr
    exact hres.trans (le_mul_of_one_le_left hε (by linarith [one_le_pow₀ hB₁ (n := 2)]))
  · simpa only [map_smul, smul_add, smul_smul] using hZ
  · simpa only [map_smul, smul_add, smul_smul, htr, inv_one, one_smul] using hz.trans hd

end Optimlib
