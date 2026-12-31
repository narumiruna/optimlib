module

public import Optimlib.Analysis.Semismooth

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace Optimlib

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : X → Y} {x d : X} {v : Y}

def HasHadamardDerivAt (f : X → Y) (x d : X) (v : Y) : Prop :=
  Tendsto (fun a : ℝ × X => a.1⁻¹ • (f (x + a.1 • a.2) - f x))
    (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 v)

theorem HasHadamardDerivAt.hasRightDerivative (hf : HasHadamardDerivAt f x d v) :
    HasRightDerivative f x d v :=
  Tendsto.comp hf (tendsto_id.prodMk tendsto_const_nhds)

theorem HasHadamardDerivAt.unique {w : Y} (hf : HasHadamardDerivAt f x d v)
    (hg : HasHadamardDerivAt f x d w) : v = w :=
  tendsto_nhds_unique hf hg

theorem hasHadamardDerivAt_of_hasFDerivAt {L : X →L[ℝ] Y} (hf : HasFDerivAt f L x) (d : X) :
    HasHadamardDerivAt f x d (L d) := by
  have ht : Tendsto Prod.fst (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  refine (hf.hasFDerivWithinAt (s := Set.univ)).lim (d := fun a : ℝ × X => a.1 • a.2)
    (c := fun a => a.1⁻¹) ?_ (.of_forall fun _ => Set.mem_univ _) ?_
  · simpa only [zero_smul] using ht.smul tendsto_snd
  · apply tendsto_snd.congr'
    filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin] with a (ha : 0 < a.1)
    rw [inv_smul_smul₀ ha.ne']

theorem HasHadamardDerivAt.comp {g : Y → Z} {w : Z} (hg : HasHadamardDerivAt g (f x) v w)
    (hf : HasHadamardDerivAt f x d v) : HasHadamardDerivAt (g ∘ f) x d w := by
  apply (Tendsto.comp hg (tendsto_fst.prodMk hf)).congr'
  filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin] with a (ha : 0 < a.1)
  simp only [Function.comp_apply, smul_inv_smul₀ ha.ne', add_sub_cancel]

theorem HasHadamardDerivAt.prodMk {g : X → Z} {w : Z} (hf : HasHadamardDerivAt f x d v)
    (hg : HasHadamardDerivAt g x d w) : HasHadamardDerivAt (fun y => (f y, g y)) x d (v, w) :=
  Tendsto.prodMk_nhds hf hg

theorem HasHadamardDerivAt.bilevel {ℓ : X × Y → Z} {L : X × Y →L[ℝ] Z}
    (hf : HasHadamardDerivAt f x d v) (hℓ : HasFDerivAt ℓ L (x, f x)) :
    HasHadamardDerivAt (fun y => ℓ (y, f y)) x d (L (d, v)) :=
  (hasHadamardDerivAt_of_hasFDerivAt hℓ (d, v)).comp (f := fun y => (y, f y))
    ((hasHadamardDerivAt_of_hasFDerivAt (hasFDerivAt_id x) d).prodMk hf)

theorem HasHadamardDerivAt.congr_of_eventuallyEq {g : X → Y}
    (hf : HasHadamardDerivAt f x d v) (h : f =ᶠ[𝓝 x] g) : HasHadamardDerivAt g x d v := by
  have ht : Tendsto Prod.fst (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hs : Tendsto (fun a : ℝ × X => x + a.1 • a.2) (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (ht.smul tendsto_snd)
  apply Tendsto.congr' _ hf
  filter_upwards [hs.eventually h] with a ha
  rw [ha, h.self_of_nhds]

end Optimlib
