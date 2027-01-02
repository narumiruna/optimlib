module

public import Optimlib.Analysis.PivotFactors
public import Optimlib.Analysis.SharedFactorization
import Optimlib.Analysis.CorrectedSum
import Optimlib.Analysis.CorrectColumn
import Optimlib.Analysis.TrailingCorrection
import Optimlib.Analysis.PivotOverlap
import Optimlib.Analysis.PivotTolerance
import Optimlib.Analysis.SpectralVariation

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.PairedPivot

open Matrix Finset SharedMeasurements LeadingFactor
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {R F q z : ℝ}

def large (a : Fin n → ℝ) (R F z δ : ℝ) : Finset (Fin n) :=
  univ.filter fun i => δ * F * R ^ 20 < a i * z

variable {H L B B₀ G S Y : Matrix (Fin n) (Fin n) ℝ} {σ : Equiv.Perm (Fin n)}
  {d : Fin n → ℝ} {hB : B.PosDef}

structure Stage (S Y H B₀ B : Matrix (Fin n) (Fin n) ℝ) (R F z q : ℝ) : Prop where
  base : 4 ≤ R
  size : (n : ℝ) ≤ R
  reserve : 1 ≤ F
  threshold : 0 < z
  error : 0 ≤ q
  gap : q * R ^ 100 ≤ z
  product : ‖S * Y‖ ≤ 2 * q
  close : ‖H - Y‖ ≤ R * q
  slack : ‖B - S‖ ≤ F * R ^ 6
  compare : ‖B₀ - B‖ ≤ F * R ^ 7

theorem Stage.pivot (h : Stage S Y H B₀ B R F z q) (ha : B₀.PosSemidef)
    (hb : IsFactorization hB G R) {δ : ℝ} (hd : z ≤ δ) {j : Fin n}
    (hj : j ∈ large (spectrumDesc ha) R F z δ) :
    δ * F * R ^ 18 ≤ LeadingFactor.pivot (Gᵀ * B * G) j * z := by
  have he := (spectrumDesc_le ha hB.posSemidef j).trans (add_le_add le_rfl h.compare)
  exact pivot_lower h.base h.reserve h.threshold hd (mem_filter.mp hj).2 he (hb.bounds j).1

theorem Stage.overlap (h : Stage S Y H B₀ B R F z q) (ha : B₀.PosSemidef)
    (hb : IsFactorization hB G R) (hf : Factors H L σ d R) {l k j : Fin n}
    (hl : l ∈ kept d z) (hk : k ≤ l) (hj : j ∈ large (spectrumDesc ha) R F z (d l)) :
    |((factor G B)ᵀ * L) j k| ≤ z / (d l * R ^ 8) := by
  have hR := h.base
  have h₁ : 1 ≤ R := by linarith
  have hd : z ≤ d l := (mem_filter.mp hl).2
  have hp := h.pivot ha hb hd hj
  have he := h.gap.trans (hd.trans (hf.antitone hk))
  have hq := (mul_le_mul_of_nonneg_left (le_self_pow₀ h₁ (by decide : (100 : ℕ) ≠ 0))
    h.error).trans he
  refine le_of_mul_le_mul_right ?_ (mul_pos (hb.pos j) (hf.pos k))
  exact (overlap_bound hf.unit hb.unit hf.eq hb.eq hf.norm hf.inv hb.norm hb.inv hR h.reserve
    h.slack h.product h.close j k (hb.pos j) (hf.pos k) hq).trans
    (tolerance hR h.reserve h.threshold h.error h.gap hd (hf.antitone hk) hp)

theorem Stage.right_inverse (h : Stage S Y H B₀ B R F z q) (ha : B₀.PosSemidef)
    (hb : IsFactorization hB G R) (hf : Factors H L σ d R) {l : Fin n} (hl : l ∈ kept d z) :
    let I := large (spectrumDesc ha) R F z (d l)
    I.card + (l.val + 1) ≤ n ∧
    ∃ P : Matrix (Fin n) (Fin n) ℝ, ‖P‖ ≤ R ^ 4 ∧
      (∀ i ∈ I, ∀ j, ((factor G B)ᵀ * P) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j) ∧
      (∀ i, (∀ j ∉ Iic l, L i j = 0) → ∀ j, P i j = 0) := by
  intro I
  rw [← Fin.card_Iic]
  refine exists_correction h.base h.size hb.unit hf.unit hb.inv hf.inv hf.norm I _ ?_
  intro i hi j hj
  refine (h.overlap ha hb hf hl (mem_Iic.mp hj) hi).trans ?_
  rw [div_mul_eq_div_div, ← one_div (R ^ 8)]
  exact div_le_div_of_nonneg_right (div_le_one_of_le₀ (mem_filter.mp hl).2 (hf.pos _).le)
    (by positivity)

theorem Stage.column (h : Stage S Y H B₀ B R F z q) (ha : B₀.PosSemidef)
    (hb : IsFactorization hB G R) (hf : Factors H L σ d R) {l : Fin n} (hl : l ∈ kept d z) :
    let I := large (spectrumDesc ha) R F z (d l)
    ∃ v : Fin n → ℝ, (∀ j ≤ l, v (σ j) = (1 : Matrix (Fin n) (Fin n) ℝ) j l) ∧
      (∀ i ∈ I, ((factor G B)ᵀ *ᵥ v) i = 0) ∧
      ‖WithLp.toLp 2 (v - L.col l)‖ ≤ z / (d l * R ^ 3) := by
  obtain ⟨P, hp, hi, hc⟩ := (h.right_inverse ha hb hf hl).2
  obtain ⟨v, hv, hzero, he⟩ := correct_column h.base h.size h.threshold (mem_filter.mp hl).2
    hf.zeros hp hi hc (fun i h' => h.overlap ha hb hf hl le_rfl h')
  refine ⟨v, fun j hj => ?_, hzero, he⟩
  rw [hv j hj]
  rcases eq_or_lt_of_le hj with rfl | hj
  · rw [hf.diag, Matrix.one_apply_eq]
  rw [hf.zeros j l hj, Matrix.one_apply_ne hj.ne]

theorem Stage.fitted (h : Stage S Y H B₀ B R F z q) (ha : B₀.PosSemidef)
    (hb : IsFactorization hB G R) (hf : Factors H L σ d R) :
    ∃ V : Matrix (Fin n) (Fin n) ℝ, (∀ l ∈ kept d z,
      (∀ j ≤ l, V (σ j) l = (1 : Matrix (Fin n) (Fin n) ℝ) j l) ∧
      (∀ i ∈ large (spectrumDesc ha) R F z (d l), ((factor G B)ᵀ * V) i l = 0) ∧
      ‖WithLp.toLp 2 (V.col l - L.col l)‖ ≤ z / (d l * R ^ 3)) ∧
      (open scoped Matrix.Norms.Frobenius in
        ‖(∑ l ∈ kept d z, d l • vecMulVec (V.col l) (V.col l)) - H‖) ≤ z * R ^ 4 := by
  choose! v hv hz he using fun l hl => h.column ha hb hf (l := l) hl
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i l => v l i
  refine ⟨V, fun l hl => ⟨hv l hl, hz l hl, he l hl⟩, ?_⟩
  refine corrected_sum (kept d z) h.base h.size h.threshold (hf.tail z h.threshold).2.2
    (fun _ hi => (mem_filter.mp hi).2) hf.entry ?_
  intro i hi k
  exact (PiLp.norm_apply_le (WithLp.toLp 2 (v i - L.col i)) k).trans (he i hi)

end Optimlib.PairedPivot
