/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.PositiveSemidefinite.AbsFrame
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Directional derivative of the matrix absolute value

Expand the identity `|X + t H|² = (X + t H)²` in a fixed eigenframe of `X`.
The first-order equation determines every block except the kernel block.
On the kernel the linear terms vanish exactly. In the quadratic terms the
contributions through the nonzero spectrum cancel. Positivity then singles
out the absolute value of the compression. No separation of repeated roots
or continuity of an eigenvector selection is required.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Matrix Set Topology

namespace Optimlib.SymmetricMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "S" => SymmetricMatrix ι

/-- Right directional derivative of the spectral absolute value. The limit
exists even when the perturbation splits a multiple zero eigenvalue. -/
def spectralAbsDirectionalDeriv (X H : S) : S :=
  limUnder (𝓝[>] (0 : ℝ)) fun t => t⁻¹ • ((X + t • H).spectralAbs - X.spectralAbs)

private def quotient (X H : S) (t : ℝ) : S := t⁻¹ • ((X + t • H).spectralAbs - X.spectralAbs)

private theorem norm_quotient_le (X H : S) {t : ℝ} (ht : 0 < t) : ‖quotient X H t‖ ≤ ‖H‖ := by
  rw [quotient, norm_smul_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_le_iff₀ ht]
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left,
    norm_smul_of_nonneg ht.le] using lipschitzWith_spectralAbs.dist_le_mul (X + t • H) X

private theorem inFrame_quotient (U : Matrix.unitaryGroup ι ℝ) (X H : S) (t : ℝ) :
    inFrame U (quotient X H t) = quotient (inFrame U X) (inFrame U H) t := by
  simp only [quotient, map_smul, map_sub, ← spectralAbs_inFrame, map_add]

omit [DecidableEq ι] in
private theorem square_add_smul (A B : Matrix ι ι ℝ) (t : ℝ) :
    (A + t • B) * (A + t • B) = A * A + t • (A * B + B * A + t • (B * B)) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
  abel

variable {d : ι → ℝ} {X H D : SymmetricMatrix ι}

private theorem diagonal_abs (hX : X.toMatrix = diagonal d) :
    X.spectralAbs.toMatrix = diagonal fun i => |d i| := by
  simpa only [inFrame_one] using
    inFrame_spectralAbs (U := 1) (X := X) (d := d) (by rw [inFrame_one, hX])

/-- Entrywise Sylvester equation with its exact quadratic correction. -/
private theorem quotient_equation (hX : X.toMatrix = diagonal d) (H : S) {t : ℝ} (ht : 0 < t)
    (i j : ι) :
    let A := (quotient X H t).toMatrix
    (|d i| + |d j|) * A i j + t * (A * A) i j =
      (d i + d j) * H.toMatrix i j + t * (H.toMatrix * H.toMatrix) i j := by
  have he : (X + t • H).spectralAbs = X.spectralAbs + t • quotient X H t := by
    rw [quotient, smul_inv_smul₀ ht.ne', add_sub_cancel]
  have hs := (X + t • H).spectralAbs_mul_self
  rw [he, toMatrix_add, toMatrix_smul, toMatrix_add, toMatrix_smul,
    square_add_smul, square_add_smul, spectralAbs_mul_self, add_right_inj,
    smul_right_inj ht.ne', diagonal_abs hX, hX] at hs
  have hij := congrArg (fun A : Matrix ι ι ℝ => A i j) hs
  simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at hij
  dsimp only
  linear_combination hij

private theorem quotient_kernel_posSemidef (hX : X.toMatrix = diagonal d) (H : S)
    {t : ℝ} (ht : 0 < t) : (kernelCompression d (quotient X H t)).toMatrix.PosSemidef := by
  have h0 : kernelCompression d X.spectralAbs = 0 := by
    apply ext
    rw [toMatrix_kernelCompression, diagonal_abs hX,
      Matrix.submatrix_diagonal _ _ Subtype.val_injective]
    simp [Function.comp_def]
    funext i
    exact abs_eq_zero.mpr i.property
  rw [quotient, map_smul, map_sub, h0, sub_zero, toMatrix_smul, toMatrix_kernelCompression]
  exact (((spectralAbs_eq_iff _ _).mp rfl).1.submatrix _).smul (inv_nonneg.mpr ht.le)

private theorem abs_sum_pos {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < |a| + |b| := by
  rcases h with ha | hb
  · exact add_pos_of_pos_of_nonneg (abs_pos.mpr ha) (abs_nonneg _)
  · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr hb)

/-- Divided difference of absolute value. The diagonal uses the scalar sign.
The value at `(0,0)` is not used for the kernel block. -/
def absDD (a b : ℝ) : ℝ := if a = b then Real.sign a else (|a| - |b|) / (a - b)

@[simp] theorem absDD_self (a : ℝ) : absDD a a = Real.sign a := ite_eq_left rfl

/-- For distinct eigenvalues the usual divided difference applies. -/
theorem absDD_of_ne {a b : ℝ} (h : a ≠ b) : absDD a b = (|a| - |b|) / (a - b) := ite_eq_right h

/-- An equivalent expression with no small difference in the denominator. -/
theorem absDD_eq {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : absDD a b = (a + b) / (|a| + |b|) := by
  have hp := (abs_sum_pos h).ne'
  by_cases hab : a = b
  · subst b
    rw [absDD_self, eq_div_iff hp]
    rcases (or_self_iff.mp h).lt_or_gt with ha | ha
    · rw [Real.sign_of_neg ha, abs_of_neg ha]; ring
    · rw [Real.sign_of_pos ha, abs_of_pos ha, one_mul]
  · rw [absDD_of_ne hab, div_eq_div_iff (sub_ne_zero.mpr hab) hp, mul_comm (|a| - |b|),
      ← sq_sub_sq, sq_abs, sq_abs, sq_sub_sq]

omit [DecidableEq ι] in
/-- For kernel indices `i,j`, the two mixed factors through a nonzero
coordinate `k` acquire the same sign, so their product is unchanged. -/
private theorem compressed_square_eq
    (he : ∀ i j, d i ≠ 0 ∨ d j ≠ 0 →
      D.toMatrix i j = (d i + d j) / (|d i| + |d j|) * H.toMatrix i j)
    (hs : ∀ i j, d i = 0 → d j = 0 →
      (D.toMatrix * D.toMatrix) i j = (H.toMatrix * H.toMatrix) i j) :
    (kernelCompression d D).toMatrix * (kernelCompression d D).toMatrix =
      (kernelCompression d H).toMatrix * (kernelCompression d H).toMatrix := by
  ext i j
  have h := hs i j i.property j.property
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype (fun k => d k = 0),
    ← Fintype.sum_subtype_add_sum_subtype (fun k => d k = 0)
      (fun k => H.toMatrix i k * H.toMatrix k j)] at h
  have hm : (∑ k : {k // ¬ d k = 0}, D.toMatrix i k * D.toMatrix k j) =
      ∑ k : {k // ¬ d k = 0}, H.toMatrix i k * H.toMatrix k j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he _ _ (.inr k.property), he _ _ (.inl k.property), i.property, j.property,
      abs_zero, zero_add, zero_add, add_zero, add_zero, mul_mul_mul_comm,
      div_mul_div_comm, abs_mul_abs_self, div_self (mul_ne_zero k.property k.property), one_mul]
  rw [hm] at h
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact add_right_cancel h

/-- These conditions determine the full derivative, including the kernel. -/
private structure Blocks (d : ι → ℝ) (H D : S) : Prop where
  entry : ∀ i j, d i ≠ 0 ∨ d j ≠ 0 →
    D.toMatrix i j = (d i + d j) / (|d i| + |d j|) * H.toMatrix i j
  kernel : kernelCompression d D = (kernelCompression d H).spectralAbs

private theorem Blocks.unique {D' : S} (h : Blocks d H D) (h' : Blocks d H D') : D = D' := by
  ext i j
  by_cases hn : d i ≠ 0 ∨ d j ≠ 0
  · rw [h.entry i j hn, h'.entry i j hn]
  push Not at hn
  exact congrArg (fun A => A.toMatrix ⟨i, hn.1⟩ ⟨j, hn.2⟩) (h.kernel.trans h'.kernel.symm)

private theorem blocks_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {t : α → ℝ} {u : α → S} (hX : X.toMatrix = diagonal d)
    (ht : Tendsto t l (𝓝[>] 0)) (hu : Tendsto u l (𝓝 H))
    (hD : Tendsto (fun n => quotient X (u n) (t n)) l (𝓝 D)) : Blocks d H D := by
  obtain ⟨ht0, hpos⟩ := tendsto_nhdsWithin_iff.mp ht
  have hentry (i j : ι) (h : d i ≠ 0 ∨ d j ≠ 0) :
      D.toMatrix i j = (d i + d j) / (|d i| + |d j|) * H.toMatrix i j := by
    have hc := (continuous_toMatrix (ι := ι)).matrix_elem i j
    have hc₂ := (continuous_toMatrix (ι := ι) |>.matrix_mul continuous_toMatrix).matrix_elem i j
    have he := tendsto_nhds_unique_of_eventuallyEq
      ((((hc.tendsto _).comp hD).const_mul (|d i| + |d j|)).add
        (ht0.mul ((hc₂.tendsto _).comp hD)))
      ((((hc.tendsto _).comp hu).const_mul (d i + d j)).add
        (ht0.mul ((hc₂.tendsto _).comp hu)))
      (hpos.mono fun n hn => quotient_equation hX (u n) hn i j)
    simp only [zero_mul, add_zero] at he
    rw [div_mul_eq_mul_div, eq_div_iff (abs_sum_pos h).ne', mul_comm]
    exact he
  refine ⟨hentry, Eq.symm ((spectralAbs_eq_iff _ _).mpr ⟨?_, compressed_square_eq hentry ?_⟩)⟩
  · exact (isClosed_positiveSemidefiniteCone _).mem_of_tendsto
      (((kernelCompression d).continuous.tendsto _).comp hD)
      (hpos.mono fun n hn => quotient_kernel_posSemidef hX (u n) hn)
  · intro i j hi hj
    have hc₂ := (continuous_toMatrix (ι := ι) |>.matrix_mul continuous_toMatrix).matrix_elem i j
    apply tendsto_nhds_unique_of_eventuallyEq ((hc₂.tendsto _).comp hD) ((hc₂.tendsto _).comp hu)
    filter_upwards [hpos] with n hn
    have he := quotient_equation hX (u n) hn i j
    simp only [hi, hj, abs_zero, zero_add, zero_mul] at he
    exact mul_left_cancel₀ (show 0 < t n from hn).ne' he

private theorem frame_blocks_of_tendsto {U : Matrix.unitaryGroup ι ℝ}
    {α : Type*} {l : Filter α} [l.NeBot] {t : α → ℝ} {u : α → S}
    (hU : (inFrame U X).toMatrix = diagonal d)
    (ht : Tendsto t l (𝓝[>] 0)) (hu : Tendsto u l (𝓝 H))
    (hD : Tendsto (fun n => quotient X (u n) (t n)) l (𝓝 D)) :
    Blocks d (inFrame U H) (inFrame U D) := by
  apply blocks_of_tendsto hU ht (((inFrame U).continuous.tendsto _).comp hu)
  exact (((inFrame U).continuous.tendsto _).comp hD).congr'
    (Eventually.of_forall fun _ => inFrame_quotient _ _ _ _)

/-- Bounded difference quotients have convergent subsequences, and the block
identities prescribe all their limits in the same fixed frame. -/
private theorem quotient_subseq (X : S) {t : ℕ → ℝ} {u : ℕ → S}
    (ht : Tendsto t atTop (𝓝[>] 0)) (hu : Tendsto u atTop (𝓝 H)) :
    ∃ D, Blocks X.isHermitian.eigenvalues (inFrame X.isHermitian.eigenvectorUnitary H)
        (inFrame X.isHermitian.eigenvectorUnitary D) ∧
      ∃ φ : ℕ → ℕ, Tendsto (fun n => quotient X (u (φ n)) (t (φ n))) atTop (𝓝 D) := by
  have hb : ∀ᶠ n in atTop, quotient X (u n) (t n) ∈ Metric.closedBall 0 (‖H‖ + 1) := by
    filter_upwards [eventually_mem_of_tendsto_nhdsWithin ht,
      hu.norm.eventually (gt_mem_nhds (lt_add_one ‖H‖))] with n hn hn'
    exact mem_closedBall_zero_iff.mpr ((norm_quotient_le X (u n) hn).trans (le_of_lt hn'))
  obtain ⟨D, _, φ, hφ, hD⟩ := (isCompact_closedBall _ _).tendsto_subseq' hb.frequently
  exact ⟨D, frame_blocks_of_tendsto X.inFrame_eigenvectorUnitary (ht.comp hφ.tendsto_atTop)
    (hu.comp hφ.tendsto_atTop) hD, φ, hD⟩

/-- The right limit is unchanged if the direction varies with the step. -/
theorem tendsto_spectralAbsDirectionalDeriv_hadamard (X H : S) :
    Tendsto (fun p : ℝ × S => p.1⁻¹ • ((X + p.1 • p.2).spectralAbs - X.spectralAbs))
      (𝓝[>] 0 ×ˢ 𝓝 H) (𝓝 (spectralAbsDirectionalDeriv X H)) := by
  obtain ⟨t, ht⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨D, hD, _⟩ := quotient_subseq X ht (tendsto_const_nhds (x := H))
  have hd : Tendsto (fun p : ℝ × S => quotient X p.2 p.1) (𝓝[>] 0 ×ˢ 𝓝 H) (𝓝 D) := by
    apply tendsto_of_subseq_tendsto
    intro p hp
    obtain ⟨D', hD', φ, hφ⟩ := quotient_subseq X hp.fst hp.snd
    have he : D' = D := (inFrame _).injective (hD'.unique hD)
    exact ⟨φ, he ▸ hφ⟩
  have he : spectralAbsDirectionalDeriv X H = D :=
    (hd.comp (tendsto_id.prodMk (tendsto_const_nhds (x := H)))).limUnder_eq
  rw [he]
  exact hd

/-- Existence of the right difference quotient limit in every direction. -/
theorem tendsto_spectralAbsDirectionalDeriv (X H : S) :
    Tendsto (fun t : ℝ => t⁻¹ • ((X + t • H).spectralAbs - X.spectralAbs))
      (𝓝[>] 0) (𝓝 (spectralAbsDirectionalDeriv X H)) :=
  (tendsto_spectralAbsDirectionalDeriv_hadamard X H).comp
    (tendsto_id.prodMk (tendsto_const_nhds (x := H)))

/-- One-sided derivative of the matrix absolute value along an affine line. -/
theorem hasDerivWithinAt_spectralAbs (X H : S) :
    HasDerivWithinAt (fun t : ℝ => (X + t • H).spectralAbs)
      (spectralAbsDirectionalDeriv X H) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  simpa only [funext (slope_def_module _ _), sub_zero, zero_smul, add_zero] using
    tendsto_spectralAbsDirectionalDeriv X H

variable {U : Matrix.unitaryGroup ι ℝ}

private theorem directional_blocks (hU : (inFrame U X).toMatrix = diagonal d) (H : S) :
    Blocks d (inFrame U H) (inFrame U (spectralAbsDirectionalDeriv X H)) :=
  frame_blocks_of_tendsto hU tendsto_id tendsto_const_nhds (tendsto_spectralAbsDirectionalDeriv X H)

/-- Off the kernel block, distinct roots give the divided difference. Equal
nonzero roots give their common sign, with no simplicity assumption. -/
theorem inFrame_spectralAbsDirectionalDeriv (hU : (inFrame U X).toMatrix = diagonal d)
    (H : S) (i j : ι) (h : d i ≠ 0 ∨ d j ≠ 0) :
    (inFrame U (spectralAbsDirectionalDeriv X H)).toMatrix i j =
      absDD (d i) (d j) * (inFrame U H).toMatrix i j := by
  rw [absDD_eq h]
  exact (directional_blocks hU H).entry i j h

/-- In the zero eigenspace, take the matrix absolute value *after* compression. -/
theorem kernelCompression_spectralAbsDirectionalDeriv (hU : (inFrame U X).toMatrix = diagonal d)
    (H : S) : kernelCompression d (inFrame U (spectralAbsDirectionalDeriv X H)) =
      (kernelCompression d (inFrame U H)).spectralAbs :=
  (directional_blocks hU H).kernel

/-- In finite dimensions a linear right derivative here is the Fréchet derivative.
For the reverse implication use the Hadamard limit on the compact unit sphere. -/
theorem hasFDerivAt_spectralAbs_iff {L : S →L[ℝ] S} :
    HasFDerivAt spectralAbs L X ↔ ∀ H, L H = spectralAbsDirectionalDeriv X H := by
  constructor
  · intro h H
    have hd : HasDerivAt (fun t : ℝ => (X + t • H).spectralAbs) (L H) 0 := h.hasLineDerivAt H
    exact (uniqueDiffWithinAt_Ici _).eq_deriv _ hd.hasDerivWithinAt (hasDerivWithinAt_spectralAbs X H)
  intro h
  rw [hasFDerivAt_iff_tendsto, ← nhdsNE_sup_pure X, tendsto_sup]
  refine ⟨tendsto_of_subseq_tendsto ?_, ?_⟩
  · intro Y hY
    let u := fun n => ‖Y n - X‖⁻¹ • (Y n - X)
    have ht := (tendsto_norm_sub_self_nhdsNE X).comp hY
    have hu : ∀ᶠ n in atTop, u n ∈ Metric.sphere (0 : S) 1 := by
      filter_upwards [eventually_mem_of_tendsto_nhdsWithin ht] with n hn
      exact mem_sphere_zero_iff_norm.mpr
        (norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp (show 0 < ‖Y n - X‖ from hn)))
    obtain ⟨H, _, φ, hφ, hv⟩ := (isCompact_sphere _ _).tendsto_subseq' hu.frequently
    have ht' := ht.comp hφ.tendsto_atTop
    have hd := (tendsto_spectralAbsDirectionalDeriv_hadamard X H).comp (ht'.prodMk hv)
    have he := (hd.sub ((L.continuous.tendsto _).comp hv)).norm
    rw [h H, sub_self, norm_zero] at he
    refine ⟨φ, he.congr' ?_⟩
    filter_upwards [eventually_mem_of_tendsto_nhdsWithin ht'] with n hn
    have hn' : ‖Y (φ n) - X‖ ≠ 0 := (show 0 < ‖Y (φ n) - X‖ from hn).ne'
    simp only [Function.comp_apply, u, smul_inv_smul₀ hn', add_sub_cancel,
      map_smul, ← smul_sub, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  · rw [tendsto_pure_left]
    intro s hs
    simpa only [sub_self, norm_zero, _root_.inv_zero, zero_mul] using mem_of_mem_nhds hs

/-- At a differentiability point the right derivative is the ordinary derivative. -/
theorem fderiv_spectralAbs_apply (hX : DifferentiableAt ℝ spectralAbs X) (H : S) :
    fderiv ℝ spectralAbs X H = spectralAbsDirectionalDeriv X H :=
  hasFDerivAt_spectralAbs_iff.mp hX.hasFDerivAt H

/-- In any diagonalization, a nontrivial kernel rules out differentiability:
the kernel derivatives along `I` and `-I` coincide instead of being opposite. -/
theorem differentiableAt_spectralAbs_iff_of_frame (hU : (inFrame U X).toMatrix = diagonal d) :
    DifferentiableAt ℝ spectralAbs X ↔ ∀ i, d i ≠ 0 := by
  constructor
  · intro hX i hi
    have hp := kernelCompression_spectralAbsDirectionalDeriv hU 1
    have hn := kernelCompression_spectralAbsDirectionalDeriv hU (-1)
    simp only [← fderiv_spectralAbs_apply hX, map_neg, inFrame_apply_one, kernelCompression_one,
      spectralAbs_neg, spectralAbs_one] at hp hn
    rw [hp] at hn
    have he := congrArg (fun A : SymmetricMatrix {i // d i = 0} =>
      A.toMatrix ⟨i, hi⟩ ⟨i, hi⟩) hn
    norm_num at he
  intro hd
  have he (H : S) (i j : ι) := inFrame_spectralAbsDirectionalDeriv hU H i j (.inl (hd i))
  let L : S →ₗ[ℝ] S := {
    toFun := spectralAbsDirectionalDeriv X
    map_add' := by
      intro A B
      apply (inFrame U).injective
      ext i j
      rw [map_add, toMatrix_add, Matrix.add_apply, he, he, he, map_add, toMatrix_add,
        Matrix.add_apply, mul_add]
    map_smul' := by
      intro c A
      apply (inFrame U).injective
      ext i j
      rw [RingHom.id_apply, map_smul, toMatrix_smul, Matrix.smul_apply, he, he,
        map_smul, toMatrix_smul, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
  exact ⟨L.toContinuousLinearMap, hasFDerivAt_spectralAbs_iff.mpr fun _ => rfl⟩

/-- The matrix absolute value is Fréchet differentiable exactly when zero is not
an eigenvalue. Repeated positive and negative roots are allowed. -/
theorem differentiableAt_spectralAbs_iff (X : S) :
    DifferentiableAt ℝ spectralAbs X ↔ ∀ i, X.isHermitian.eigenvalues i ≠ 0 :=
  differentiableAt_spectralAbs_iff_of_frame X.inFrame_eigenvectorUnitary

/-- Equivalent determinant test, valid also for the empty index type. -/
theorem differentiableAt_spectralAbs_iff_det_ne_zero (X : S) :
    DifferentiableAt ℝ spectralAbs X ↔ X.toMatrix.det ≠ 0 := by
  rw [differentiableAt_spectralAbs_iff, X.isHermitian.det_eq_prod_eigenvalues]
  simp [Finset.prod_ne_zero_iff, RCLike.ofReal_real_eq_id]

/-- Fréchet derivative in any orthonormal eigenframe at a differentiability point. -/
theorem inFrame_fderiv_spectralAbs (hU : (inFrame U X).toMatrix = diagonal d)
    (hX : DifferentiableAt ℝ spectralAbs X) (H : S) (i j : ι) :
    (inFrame U (fderiv ℝ spectralAbs X H)).toMatrix i j =
      absDD (d i) (d j) * (inFrame U H).toMatrix i j := by
  rw [fderiv_spectralAbs_apply hX]
  exact inFrame_spectralAbsDirectionalDeriv hU H i j
    (.inl ((differentiableAt_spectralAbs_iff_of_frame hU).mp hX i))

end Optimlib.SymmetricMatrix
