/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Order.LiminfLimsup
public import Optimlib.Convex.Biconjugate
public import Optimlib.Variational.SetLimit

/-!
# Epi-convergence

Painlevé–Kuratowski convergence of real epigraphs is equivalent to a lower bound
along every convergent sequence and recovery at each point. No properness assumption
is needed: recovery at `⊥` uses a diagonal choice at decreasing real heights.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Optimlib

variable {E : Type*} [MetricSpace E] {F : ℕ → E → EReal} {f : E → EReal}

/-- Epi-convergence means set convergence of epigraphs with real heights. -/
def EpiConverges (F : ℕ → E → EReal) (f : E → EReal) : Prop :=
  PKConverges (fun n => realEpigraph (F n)) (realEpigraph f)

/-- The limit of epi-convergent functions is lower semicontinuous. -/
theorem EpiConverges.lowerSemicontinuous (h : EpiConverges F f) : LowerSemicontinuous f :=
  lowerSemicontinuous_iff_isClosed_realEpigraph.mpr (PKConverges.isClosed h)

/-- The lower estimate holds even along a subsequence of the objectives. -/
theorem EpiConverges.le_liminf_subseq (h : EpiConverges F f) {x : E} {u : ℕ → E} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hu : Tendsto u atTop (𝓝 x)) :
    f x ≤ liminf (fun n => F (φ n) (u n)) atTop := by
  refine EReal.le_of_forall_lt_iff_le.mp fun r hr => ?_
  obtain ⟨ψ, hψ, hm⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h := hr))
  have hx : (x, r) ∈ realEpigraph f :=
    h.1 ⟨φ ∘ ψ, hφ.comp hψ, fun n => (u (ψ n), r), fun n => (hm n).le,
      (hu.comp hψ.tendsto_atTop).prodMk_nhds tendsto_const_nhds⟩
  exact hx

/-- Every sequence converging to `x` gives an asymptotic lower bound at `x`. -/
theorem EpiConverges.le_liminf (h : EpiConverges F f) {x : E} {u : ℕ → E}
    (hu : Tendsto u atTop (𝓝 x)) : f x ≤ liminf (fun n => F n (u n)) atTop :=
  h.le_liminf_subseq strictMono_id hu

private theorem recovery_bot (h : EpiConverges F f) {x : E} (hx : f x = ⊥) :
    ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ Tendsto (fun n => F n (u n)) atTop (𝓝 ⊥) := by
  classical
  obtain ⟨r, _, hr⟩ := (Metric.nhds_basis_ball (x := x)).exists_antitone_subbasis
  let hit (n k : ℕ) := ∃ y ∈ Metric.ball x (r k), F n y < ((-(k : ℝ)) : EReal)
  have hits (k : ℕ) : ∀ᶠ n in atTop, hit n k := by
    have hep : (x, -(k : ℝ) - 1) ∈ realEpigraph f := by simp [mem_realEpigraph, hx]
    have hV := prod_mem_nhds (hr.mem k) (Iio_mem_nhds (sub_lt_self (-(k : ℝ)) one_pos))
    filter_upwards [mem_innerLimit_iff_eventually.mp (h.2 hep) _ hV] with n hn
    obtain ⟨p, hp, hF⟩ := hn
    exact ⟨p.1, hp.1, (mem_realEpigraph.mp hF).trans_lt (EReal.coe_lt_coe hp.2)⟩
  -- At time `n` use the highest precision `k ≤ n` attained at that time.
  let j (n : ℕ) := Nat.findGreatest (hit n) n
  let u (n : ℕ) := if hj : hit n (j n) then hj.choose else x
  have hu (k : ℕ) : ∀ᶠ n in atTop, u n ∈ Metric.ball x (r k) ∧ F n (u n) < ((-(k : ℝ)) : EReal) := by
    filter_upwards [eventually_ge_atTop k, hits k] with n hkn hk
    have hj : hit n (j n) := Nat.findGreatest_spec (P := hit n) hkn hk
    have hkj : k ≤ j n := Nat.le_findGreatest (P := hit n) hkn hk
    rw [show u n = hj.choose from dite_eq_left hj]
    exact ⟨hr.antitone hkj hj.choose_spec.1, hj.choose_spec.2.trans_le
      (EReal.coe_le_coe (neg_le_neg (Nat.cast_le.mpr hkj)))⟩
  refine ⟨u, hr.tendsto_right_iff.mpr fun k _ => (hu k).mono fun _ hn => hn.1,
    EReal.tendsto_nhds_bot_iff_real.mpr fun t => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (-t)
  exact (hu k).mono fun _ hn => hn.2.trans (EReal.coe_lt_coe (neg_lt.mp hk))

/-- A full recovery sequence can attain the limiting value, including either infinity. -/
theorem EpiConverges.recovery (h : EpiConverges F f) (x : E) :
    ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ Tendsto (fun n => F n (u n)) atTop (𝓝 (f x)) := by
  suffices ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ limsup (fun n => F n (u n)) atTop ≤ f x by
    obtain ⟨u, hu, hv⟩ := this
    exact ⟨u, hu, tendsto_of_le_liminf_of_limsup_le (h.le_liminf hu) hv⟩
  cases hx : f x using EReal.rec with
  | top => exact ⟨fun _ => x, tendsto_const_nhds, le_top⟩
  | bot =>
    obtain ⟨u, hu, hv⟩ := recovery_bot h hx
    exact ⟨u, hu, hv.limsup_eq.le⟩
  | coe r =>
    have hep : (x, r) ∈ realEpigraph f := hx.le
    obtain ⟨p, hp, ht⟩ := h.2 hep
    exact ⟨fun n => (p n).1, ht.fst_nhds,
      (limsup_le_limsup (hp.mono fun _ hn => mem_realEpigraph.mp hn)).trans
        (EReal.tendsto_coe.mpr ht.snd_nhds).limsup_eq.le⟩

-- Fill the gaps between the subsequence indices by the limiting point.
private theorem tendsto_extend {φ : ℕ → ℕ} {u : ℕ → E} {x : E} (hφ : StrictMono φ)
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (Function.extend φ u (fun _ => x)) atTop (𝓝 x) := by
  refine tendsto_def.mpr fun s hs => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually_mem hs)
  apply eventually_atTop.2
  refine ⟨φ N, fun n hn => ?_⟩
  change Function.extend φ u (fun _ => x) n ∈ s
  by_cases he : ∃ k, φ k = n
  · obtain ⟨k, rfl⟩ := he
    rw [hφ.injective.extend_apply]
    exact hN k (hφ.le_iff_le.mp hn)
  · rw [Function.extend_apply' _ _ _ he]
    exact mem_of_mem_nhds hs

/-- The sequential criterion for epi-convergence. The lower estimate tests every moving
point, whereas the upper estimate needs only one recovery sequence at each point. -/
theorem epiConverges_iff : EpiConverges F f ↔
    (∀ (x : E) (u : ℕ → E), Tendsto u atTop (𝓝 x) → f x ≤ liminf (fun n => F n (u n)) atTop) ∧
    ∀ x : E, ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ limsup (fun n => F n (u n)) atTop ≤ f x := by
  constructor
  · intro h
    refine ⟨fun _ _ => h.le_liminf, fun x => ?_⟩
    obtain ⟨u, hu, hv⟩ := h.recovery x
    exact ⟨u, hu, hv.limsup_eq.le⟩
  rintro ⟨hl, hr⟩
  constructor
  · rintro p ⟨φ, hφ, q, hq, ht⟩
    let u := Function.extend φ (fun n => (q n).1) (fun _ => p.1)
    have hu : Tendsto u atTop (𝓝 p.1) := tendsto_extend hφ ht.fst_nhds
    refine (hl _ _ hu).trans (hφ.tendsto_atTop.liminf_le_liminf_comp.trans ?_)
    have he : ∀ᶠ n in atTop, F (φ n) (u (φ n)) ≤ ((q n).2 : EReal) := by
      refine .of_forall fun n => ?_
      rw [show u (φ n) = (q n).1 from hφ.injective.extend_apply _ _ n]
      exact hq n
    exact (liminf_le_liminf he).trans (EReal.tendsto_coe.mpr ht.snd_nhds).liminf_eq.le
  · rintro ⟨x, r⟩ hx
    obtain ⟨u, hu, hv⟩ := hr x
    refine mem_innerLimit_iff_eventually.mpr fun V hV => ?_
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hV
    have hcl : r ∈ closure (Ioi r) := by rw [closure_Ioi]; exact le_rfl
    obtain ⟨t, ht, hrt⟩ := mem_closure_iff_nhds.mp hcl B hB
    have hlt := (hv.trans hx).trans_lt (EReal.coe_lt_coe hrt)
    filter_upwards [hu.eventually_mem hA, eventually_lt_of_limsup_lt hlt] with n hn hn'
    exact ⟨(u n, t), hAB ⟨hn, ht⟩, hn'.le⟩

/-- For a joint lower limit, the lower estimate is automatic along any prescribed
parameter sequence. Epi-convergence along that sequence is exactly the recovery test. -/
theorem epiConverges_jointLiminf_iff {ι : Type*} {l : Filter ι} {t : ℕ → ι}
    (G : ι → E → EReal) (ht : Tendsto t atTop l) :
    EpiConverges (fun n => G (t n))
        (fun x => liminf (fun p : ι × E => G p.1 p.2) (l ×ˢ 𝓝 x)) ↔
      ∀ x, ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧
        limsup (fun n => G (t n) (u n)) atTop ≤
          liminf (fun p : ι × E => G p.1 p.2) (l ×ˢ 𝓝 x) := by
  rw [epiConverges_iff]
  refine and_iff_right ?_
  intro x u hu
  exact (ht.prodMk hu).liminf_le_liminf_comp (u := fun p : ι × E => G p.1 p.2)

end Optimlib
