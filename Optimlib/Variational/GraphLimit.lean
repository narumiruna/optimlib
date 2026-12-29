/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Optimlib.Variational.Coderivative
public import Optimlib.Variational.SetLimit

/-!
# Graphical convergence and semicontinuity

Graphical convergence allows both coordinates to move. In contrast, semicontinuity
compares a fixed fiber with the limits of fibers along prescribed input sequences.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Optimlib

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
variable {F : ℕ → X → Set Y} {G : X → Set Y} {x : X}

/-- Painlevé–Kuratowski convergence of the input-first graphs. -/
def GraphConverges (F : ℕ → X → Set Y) (G : X → Set Y) : Prop :=
  PKConverges (fun n => setValuedGraph (F n)) (setValuedGraph G)

/-- Graphical convergence is equivalent to subsequential closure and recovery of every
limit graph point along the full sequence. Both coordinates may vary in each condition. -/
theorem graphConverges_iff : GraphConverges F G ↔
    (∀ φ : ℕ → ℕ, StrictMono φ → ∀ (u : ℕ → X) (v : ℕ → Y) (a : X) (b : Y),
      Tendsto u atTop (𝓝 a) → Tendsto v atTop (𝓝 b) →
      (∀ᶠ n in atTop, v n ∈ F (φ n) (u n)) → b ∈ G a) ∧
    ∀ a, ∀ b ∈ G a, ∃ (u : ℕ → X) (v : ℕ → Y),
      (∀ᶠ n in atTop, v n ∈ F n (u n)) ∧ Tendsto u atTop (𝓝 a) ∧ Tendsto v atTop (𝓝 b) := by
  constructor
  · intro h
    constructor
    · intro φ hφ u v a b hu hv hm
      have hp := ((WithLp.prod_continuous_toLp 2 X Y).tendsto _).comp (hu.prodMk_nhds hv)
      exact h.1 (mem_outerLimit_of_tendsto hφ hm hp)
    · intro a b hb
      obtain ⟨p, hm, hp⟩ := h.2 (mem_setValuedGraph.mpr hb)
      have hxy := ((WithLp.prod_continuous_ofLp 2 X Y).tendsto _).comp hp
      exact ⟨fun n => (p n).fst, fun n => (p n).snd, hm, hxy.fst_nhds, hxy.snd_nhds⟩
  · rintro ⟨hout, hin⟩
    constructor
    · rintro p ⟨φ, hφ, z, hm, hz⟩
      have hxy := ((WithLp.prod_continuous_ofLp 2 X Y).tendsto _).comp hz
      exact hout φ hφ _ _ _ _ hxy.fst_nhds hxy.snd_nhds (.of_forall hm)
    · intro p hp
      obtain ⟨u, v, hm, hu, hv⟩ := hin p.fst p.snd hp
      exact ⟨fun n => WithLp.toLp 2 (u n, v n), hm,
        ((WithLp.prod_continuous_toLp 2 X Y).tendsto _).comp (hu.prodMk_nhds hv)⟩

/-- Swapping inputs and outputs preserves graphical convergence, with no assumptions
about the domains or ranges of the maps. -/
theorem GraphConverges.inverse (h : GraphConverges F G) :
    GraphConverges (fun n y => {x | y ∈ F n x}) (fun y => {x | y ∈ G x}) := by
  obtain ⟨hout, hin⟩ := graphConverges_iff.mp h
  refine graphConverges_iff.mpr ⟨?_, ?_⟩
  · intro φ hφ v u b a hv hu hm
    exact hout φ hφ u v a b hu hv hm
  · intro b a ha
    obtain ⟨u, v, hm, hu, hv⟩ := hin a b ha
    exact ⟨v, u, hm, hv, hu⟩

/-- Convergence of the inverse graphs is also sufficient. -/
theorem graphConverges_inverse_iff :
    GraphConverges (fun n y => {x | y ∈ F n x}) (fun y => {x | y ∈ G x}) ↔
      GraphConverges F G :=
  ⟨fun h => h.inverse, GraphConverges.inverse⟩

/-- All limiting outputs along convergent input sequences belong to the limiting fiber. -/
def OuterSemicontinuousAt (G : X → Set Y) (x : X) : Prop :=
  ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → outerLimit (G ∘ u) ⊆ G x

/-- Each output has a recovery sequence along every prescribed input sequence. -/
def InnerSemicontinuousAt (G : X → Set Y) (x : X) : Prop :=
  ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → G x ⊆ innerLimit (G ∘ u)

/-- A graph is closed if and only if its map is outer semicontinuous at every input,
including inputs outside the domain. -/
theorem forall_outerSemicontinuousAt_iff_isClosed_setValuedGraph :
    (∀ x, OuterSemicontinuousAt G x) ↔ IsClosed (setValuedGraph G) := by
  constructor
  · intro h
    apply IsSeqClosed.isClosed
    intro z p hm hz
    have hxy := ((WithLp.prod_continuous_ofLp 2 X Y).tendsto _).comp hz
    exact h p.fst _ hxy.fst_nhds ⟨id, strictMono_id, fun n => (z n).snd, hm, hxy.snd_nhds⟩
  · rintro h x u hu y ⟨φ, hφ, v, hm, hv⟩
    have hp := ((WithLp.prod_continuous_toLp 2 X Y).tendsto _).comp
      ((hu.comp hφ.tendsto_atTop).prodMk_nhds hv)
    exact h.mem_of_tendsto hp (.of_forall hm)

/-- Pointwise inner semicontinuity agrees with Mathlib's open-set hit condition. -/
theorem innerSemicontinuousAt_iff_lowerHemicontinuousAt :
    InnerSemicontinuousAt G x ↔ LowerHemicontinuousAt G x := by
  constructor
  · intro h
    rw [lowerHemicontinuousAt_iff]
    rintro V hV ⟨y, hy, hyV⟩
    apply eventually_iff_seq_eventually.mpr
    intro u hu
    have hm := mem_innerLimit_iff_eventually.mp (h u hu hy) V (hV.mem_nhds hyV)
    simpa only [Function.comp_apply, inter_comm V] using hm
  · exact fun h _ hu _ hy => h.exists_seq_tendsto hu hy

end Optimlib
