module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Optimlib.Analysis.Convergence

@[expose] public section

set_option autoImplicit false

open Metric Filter Set
open scoped NNReal Topology

namespace Optimlib

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def HasLipschitzLocalization (P : X → Y → Prop) (a : X) (b : Y) : Prop :=
  ∃ S : X → Y, S a = b ∧ ∃ K, ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 b, LipschitzOnWith K S U ∧
    ∀ r ∈ U, ∀ z, z ∈ V ∧ P r z ↔ z = S r

theorem HasLipschitzLocalization.congr {P Q : X → Y → Prop} {a : X} {b : Y}
    (h : HasLipschitzLocalization P a b)
    (he : ∀ᶠ rz in 𝓝 (a, b), P rz.1 rz.2 ↔ Q rz.1 rz.2) :
    HasLipschitzLocalization Q a b := by
  obtain ⟨S, hs, K, U, hu, V, hv, hl, hg⟩ := h
  rw [nhds_prod_eq] at he
  obtain ⟨U', hu', V', hv', he'⟩ := mem_prod_iff.mp he
  have ht : Tendsto S (𝓝 a) (𝓝 b) := hs ▸ (hl.continuousOn.continuousAt hu).tendsto
  refine ⟨S, hs, K, U ∩ (U' ∩ S ⁻¹' V'), inter_mem hu (inter_mem hu' (ht hv')),
    V ∩ V', inter_mem hv hv', hl.mono inter_subset_left, fun r hr z => ?_⟩
  have heq (hz : z ∈ V') : P r z ↔ Q r z := he' (show (r, z) ∈ U' ×ˢ V' from ⟨hr.2.1, hz⟩)
  refine ⟨fun h => (hg r hr.1 z).mp ⟨h.1.1, (heq h.1.2).mpr h.2⟩, ?_⟩
  rintro rfl
  obtain ⟨hz, hp⟩ := (hg r hr.1 _).mpr rfl
  exact ⟨⟨hz, hr.2.2⟩, (heq hr.2.2).mp hp⟩

theorem HasLipschitzLocalization.restrict {X' Y' : Type*} [MetricSpace X'] [MetricSpace Y']
    {P : X → Y → Prop} {a : X'} {b : Y'} {F : X' → X} {R : Y' → Y} {J : Y → Y'}
    {K L : ℝ≥0} (h : HasLipschitzLocalization P (F a) (R b))
    (hf : LipschitzWith K F) (hr : Continuous R) (hj : LipschitzWith L J)
    (hi : Function.LeftInverse R J) (hb : J (R b) = b) :
    HasLipschitzLocalization (fun r z => z = J (R z) ∧ P (F r) (R z)) a b := by
  obtain ⟨S, hs, M, U, hu, V, hv, hl, hg⟩ := h
  refine ⟨J ∘ S ∘ F, (congrArg J hs).trans hb, _, F ⁻¹' U, hf.continuous.continuousAt hu,
    R ⁻¹' V, hr.continuousAt hv, hj.comp_lipschitzOnWith
      (hl.comp hf.lipschitzOnWith (fun _ h => h)), fun r h z => ?_⟩
  change R z ∈ V ∧ z = J (R z) ∧ P (F r) (R z) ↔ z = J (S (F r))
  constructor
  · exact fun hz => hz.2.1.trans (congrArg J ((hg _ h _).mp ⟨hz.1, hz.2.2⟩))
  · rintro rfl
    rw [hi]
    obtain ⟨hv, hp⟩ := (hg _ h _).mpr rfl
    exact ⟨hv, rfl, hp⟩

section Contraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] in
private theorem uniform_fixedPoint {T : E → E → E} {a b : E} {K : ℝ≥0} {V : Set E}
    (hv : V ∈ 𝓝 b) (hb : T a b = b)
    (hl : ∀ r s, ∀ z ∈ V, ∀ w ∈ V,
      dist (T r z) (T s w) ≤ K * dist r s + dist z w / 2) :
    HasLipschitzLocalization (fun r z => z = T r z) a b := by
  obtain ⟨δ, hδ, hd⟩ := nhds_basis_closedBall.mem_iff.mp hv
  let U := {r | (K : ℝ) * dist r a < δ / 2}
  have hu : U ∈ 𝓝 a := (isOpen_lt (continuous_const.mul (continuous_id.dist continuous_const))
    continuous_const).mem_nhds (by simp [half_pos hδ])
  let B := closedBall b δ
  have hcb : b ∈ B := mem_closedBall_self hδ.le
  have fix (r : E) (hr : r ∈ U) : ∃ z ∈ B, z = T r z := by
    have ht (z : B) : T r z ∈ B := by
      have h := hl r a z (hd z.property) b (hd hcb)
      rw [hb] at h
      change (K : ℝ) * dist r a < δ / 2 at hr
      exact mem_closedBall.mpr (by linarith [mem_closedBall.mp z.property])
    let F : B → B := fun z => ⟨T r z, ht z⟩
    have hF : ContractingWith (1 / 2 : ℝ≥0) F := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
      have h := hl r r z (hd z.property) w (hd w.property)
      rw [Subtype.dist_eq, Subtype.dist_eq]
      simpa [F, div_eq_mul_inv, mul_comm] using h
    let : IsClosed B := isClosed_closedBall
    let : Nonempty B := ⟨⟨b, hcb⟩⟩
    obtain ⟨p, hp, _⟩ := exists_unique_fixedPoint_of_contracting hF
    exact ⟨p, p.property, congrArg Subtype.val hp.symm⟩
  choose! S hs he using fix
  have bound (r : E) (hr : r ∈ U) (s z : E) (hz : z ∈ B) (hz' : z = T s z) :
      dist (S r) z ≤ ↑(2 * K : ℝ≥0) * dist r s := by
    have h := hl r s (S r) (hd (hs r hr)) z (hd hz)
    rw [← he r hr, ← hz'] at h
    push_cast
    linarith
  have unique (r : E) (hr : r ∈ U) (z : E) (hz : z ∈ B) (hz' : z = T r z) : S r = z :=
    dist_le_zero.mp (by simpa using bound r hr r z hz hz')
  refine ⟨S, unique a (mem_of_mem_nhds hu) b hcb hb.symm, 2 * K, U, hu, B,
    closedBall_mem_nhds b hδ, LipschitzOnWith.of_dist_le_mul (fun r hr s hs' =>
      bound r hr s _ (hs s hs') (he s hs')), fun r hr z => ?_⟩
  exact ⟨fun h => (unique r hr z h.1 h.2).symm, fun h => h.symm ▸ And.intro (hs r hr) (he r hr)⟩

theorem lipschitzLocalization_of_strict_remainder {S G : E → E} {K : ℝ≥0} {a b : E}
    (hs : LipschitzWith K S) (hg : HasStrictFDerivAt G (0 : E →L[ℝ] E) b)
    (hb : S (a - G b) = b) :
    HasLipschitzLocalization (fun r z => z = S (r - G z)) a b := by
  let c := (2 * (K + 1))⁻¹
  obtain ⟨V, hv, hd⟩ := hg.approximates_deriv_on_nhds (c := c) (.inr (by unfold c; positivity))
  refine uniform_fixedPoint (K := K) (T := fun r z => S (r - G z)) hv hb ?_
  intro r s z hz w hw
  have h : dist (G z) (G w) ≤ (c : ℝ) * dist z w := by
    simpa [dist_eq_norm] using hd z hz w hw
  have he : (K : ℝ) * c ≤ 1 / 2 := by
    unfold c
    push_cast
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc
    _ ≤ (K : ℝ) * (dist r s + (c : ℝ) * dist z w) := (hs.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_sub_sub_le_of_le le_rfl h) (by positivity))
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right he (dist_nonneg (x := z) (y := w))]

end Contraction

end Optimlib
