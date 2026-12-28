/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.TangentRetraction
public import Optimlib.Cone.SecondOrder.ProjectionDerivative

/-!
# First-order tangent criteria for the SOC and its complementarity set

The retraction of `(x, y)` onto the complementarity set keeps the difference
`x - y` fixed. Its two components therefore share the same correction.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => WithLp 2 (ℝ × E)
local notation "K" => (secondOrderCone E : Set V)
local notation "Ω" => socComplementaritySet E
local notation "P" => coneProjection (secondOrderCone E)

variable [CompleteSpace E]

theorem coneProjection_soc_mem (x : V) : P x ∈ K :=
  ((coneProjection_eq_iff (secondOrderCone E) x _).mp rfl).1

theorem coneProjection_soc_of_mem (x : V) (hx : x ∈ K) : P x = x := by
  rw [coneProjection_secondOrderCone_eq_socPosPart, socPosPart_of_mem hx]

/-- A retraction, not a nearest-point projection onto the nonconvex set `Ω`. -/
def socComplementarityRetraction (a : V × V) : V × V :=
  let z := a.1 - a.2
  (P z, P z - z)

theorem socComplementarityRetraction_mem (a : V × V) : socComplementarityRetraction a ∈ Ω := by
  simp only [socComplementarityRetraction, mem_socComplementaritySet_iff, sub_sub_cancel]

theorem socComplementarityRetraction_of_mem (a : V × V) (ha : a ∈ Ω) :
    socComplementarityRetraction a = a := by
  obtain ⟨x, y⟩ := a
  simp [socComplementarityRetraction, (mem_socComplementaritySet_iff x y).mp ha]

/-- Transfer a projection limit to both components of the retraction. The center `a`
can be a point or a first-order path, with the corresponding scale `s`. -/
theorem tendsto_socComplementarityRetraction_scaled {a : ℝ → V × V} {s : ℝ → ℝ}
    {p q b : V} (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), s t ≠ 0)
    (hl : Tendsto (fun u : ℝ × V => (s u.1)⁻¹ •
      (P ((a u.1).1 - (a u.1).2 + s u.1 • u.2) - (a u.1).1))
      (𝓝[>] 0 ×ˢ 𝓝 (p - q)) (𝓝 b)) :
    Tendsto (fun u : ℝ × (V × V) => (s u.1)⁻¹ •
      (socComplementarityRetraction (a u.1 + s u.1 • u.2) - a u.1))
      (𝓝[>] 0 ×ˢ 𝓝 (p, q)) (𝓝 (b, b - (p - q))) := by
  have hδ : Tendsto (fun u : ℝ × (V × V) => u.2.1 - u.2.2)
      (𝓝[>] 0 ×ˢ 𝓝 (p, q)) (𝓝 (p - q)) := by
    rw [nhds_prod_eq]
    exact tendsto_snd.fst.sub tendsto_snd.snd
  have h := hl.comp (tendsto_fst.prodMk hδ)
  apply (h.prodMk_nhds (h.sub hδ)).congr'
  filter_upwards [tendsto_fst.eventually hs] with u hu
  simp only [Function.comp_apply, socComplementarityRetraction,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_sub_add_comm, ← smul_sub]
  apply Prod.ext
  · rfl
  · change _ = (s u.1)⁻¹ • (_ - _ - (a u.1).2)
    rw [sub_right_comm, ← sub_sub, sub_sub_sub_cancel_right]
    simp only [smul_sub, inv_smul_smul₀ hu]

/-- Since the difference is preserved, it suffices to match the first coefficient. -/
theorem socRetraction_coeff_eq {F : Type*} [AddCommGroup F] (b p q : F) :
    (b, b - (p - q)) = (p, q) ↔ b = p :=
  ⟨fun h => congrArg Prod.fst h, fun h => by rw [h, sub_sub_cancel]⟩

private theorem soc_tangent_criteria {x : V} (hx : x ∈ K) (d : V) :
    (d ∈ posTangentConeAt K x ↔ socProjectionDirectionalDeriv x d = d) ∧
    (d ∈ innerTangentConeAt K x ↔ socProjectionDirectionalDeriv x d = d) := by
  have h := tendsto_socProjection_slope_hadamard x d
  rw [coneProjection_soc_of_mem x hx] at h
  exact tangentConeAt_iff_of_retraction coneProjection_soc_mem coneProjection_soc_of_mem hx h

theorem mem_posTangentConeAt_soc_iff {x : V} (hx : x ∈ K) (d : V) :
    d ∈ posTangentConeAt K x ↔ socProjectionDirectionalDeriv x d = d :=
  (soc_tangent_criteria hx d).1

theorem innerTangentConeAt_soc_eq {x : V} (hx : x ∈ K) :
    innerTangentConeAt K x = posTangentConeAt K x := by
  ext d
  exact (soc_tangent_criteria hx d).2.trans (soc_tangent_criteria hx d).1.symm

private theorem socComplementarity_tangent_criteria {x y : V} (hxy : (x, y) ∈ Ω) (d w : V) :
    ((d, w) ∈ posTangentConeAt Ω (x, y) ↔ socProjectionDirectionalDeriv (x - y) (d - w) = d) ∧
    ((d, w) ∈ innerTangentConeAt Ω (x, y) ↔ socProjectionDirectionalDeriv (x - y) (d - w) = d) := by
  have h := tendsto_socProjection_slope_hadamard (x - y) (d - w)
  rw [(mem_socComplementaritySet_iff x y).mp hxy] at h
  have hl := tendsto_socComplementarityRetraction_scaled (a := fun _ => (x, y)) (s := id)
    (p := d) (q := w) (eventually_mem_nhdsWithin.mono fun _ ht => (show (0 : ℝ) < _ from ht).ne') h
  simpa only [socRetraction_coeff_eq] using tangentConeAt_iff_of_retraction
    socComplementarityRetraction_mem socComplementarityRetraction_of_mem hxy hl

/-- The projection criterion for first-order complementarity directions. -/
theorem mem_posTangentConeAt_socComplementaritySet_iff {x y : V} (hxy : (x, y) ∈ Ω) (d w : V) :
    (d, w) ∈ posTangentConeAt Ω (x, y) ↔ socProjectionDirectionalDeriv (x - y) (d - w) = d :=
  (socComplementarity_tangent_criteria hxy d w).1

theorem innerTangentConeAt_socComplementaritySet_eq {x y : V} (hxy : (x, y) ∈ Ω) :
    innerTangentConeAt Ω (x, y) = posTangentConeAt Ω (x, y) := by
  ext ⟨d, w⟩
  exact (socComplementarity_tangent_criteria hxy d w).2.trans
    (socComplementarity_tangent_criteria hxy d w).1.symm

end Optimlib
