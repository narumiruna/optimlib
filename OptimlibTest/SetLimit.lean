/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! # Set limits, moving graphs and the endpoint of a ray -/

set_option autoImplicit false

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Optimlib.Examples.SetLimit

/-! ## Alternation and finite empty prefixes -/

def alternating (n : ℕ) : Set ℝ := if n % 2 = 0 then {0} else {1}

theorem alternating_outer : outerLimit alternating = {0, 1} := by
  ext x
  constructor
  · rintro ⟨φ, _, u, hu, hx⟩
    have hc : IsClosed ({0, 1} : Set ℝ) := isClosed_singleton.insert _
    refine hc.mem_of_tendsto hx (.of_forall fun n => ?_)
    have hn := hu n
    unfold alternating at hn
    split at hn
    · exact Or.inl hn
    · exact Or.inr hn
  · simp only [mem_insert_iff, mem_singleton_iff]
    intro hx
    refine mem_outerLimit_iff_frequently.mpr fun V hV => frequently_atTop.mpr fun m => ?_
    rcases hx with rfl | rfl
    · exact ⟨2 * m, by omega, 0, mem_of_mem_nhds hV, by simp [alternating]⟩
    · exact ⟨2 * m + 1, by omega, 1, mem_of_mem_nhds hV, by simp [alternating, Nat.add_mod]⟩

theorem alternating_inner : innerLimit alternating = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have hboth (V : Set ℝ) (hV : V ∈ 𝓝 x) : (V ∩ {0}).Nonempty ∧ (V ∩ {1}).Nonempty := by
    obtain ⟨m, hm⟩ := eventually_atTop.mp (mem_innerLimit_iff_eventually.mp hx V hV)
    constructor
    · simpa [alternating] using hm (2 * m) (by omega)
    · simpa [alternating, Nat.add_mod] using hm (2 * m + 1) (by omega)
  have h₀ : x ∈ closure ({0} : Set ℝ) := mem_closure_iff_nhds.mpr fun V hV => (hboth V hV).1
  have h₁ : x ∈ closure ({1} : Set ℝ) := mem_closure_iff_nhds.mpr fun V hV => (hboth V hV).2
  simp only [closure_singleton, mem_singleton_iff] at h₀ h₁
  exact zero_ne_one (h₀.symm.trans h₁)

theorem alternating_no_limit : ¬ ∃ T, PKConverges alternating T := by
  rintro ⟨T, h⟩
  have he := h.outerLimit_eq.trans h.innerLimit_eq.symm
  simp [alternating_outer, alternating_inner] at he

/-- Insert `k` empty sets, retaining the original sequence starting at index `k`. -/
def delayed {E : Type*} (k : ℕ) (S : ℕ → Set E) (n : ℕ) : Set E :=
  if n < k then ∅ else S (n - k)

theorem empty_prefix_limits {E : Type*} [MetricSpace E] (k : ℕ) (S : ℕ → Set E) :
    outerLimit (delayed k S) = outerLimit S ∧ innerLimit (delayed k S) = innerLimit S := by
  constructor
  · ext x
    rw [mem_outerLimit_iff_frequently, mem_outerLimit_iff_frequently]
    refine forall_congr' fun V => forall_congr' fun _ => ?_
    conv_lhs => rw [← map_add_atTop_eq_nat k, frequently_map]
    simp [delayed]
  · ext x
    rw [mem_innerLimit_iff_eventually, mem_innerLimit_iff_eventually]
    refine forall_congr' fun V => forall_congr' fun _ => ?_
    conv_lhs => rw [← map_add_atTop_eq_nat k, eventually_map]
    simp [delayed]

/-- Membership at every index is too strong even for an eventually constant sequence. -/
theorem recovery_without_selection :
    PKConverges (delayed 2 (fun _ => {(1 : ℝ)})) {1} ∧
    ¬ ∃ u : ℕ → ℝ, ∀ n, u n ∈ delayed 2 (fun _ => {1}) n := by
  constructor
  · rw [PKConverges, (empty_prefix_limits _ _).1, (empty_prefix_limits _ _).2]
    constructor
    · rintro x ⟨φ, _, u, hu, hx⟩
      exact isClosed_singleton.mem_of_tendsto hx (.of_forall hu)
    · exact fun x hx => ⟨fun _ => x, .of_forall fun _ => hx, tendsto_const_nhds⟩
  · rintro ⟨u, hu⟩
    simpa [delayed] using hu 0

/-! ## Increasing slopes and an escaping output -/

def steep (n : ℕ) (x : ℝ) : Set ℝ := {(n : ℝ) * x}

def vertical (x : ℝ) : Set ℝ := {_y | x = 0}

theorem steep_graph : GraphConverges steep vertical := by
  apply graphConverges_iff.mpr
  constructor
  · intro φ hφ u v a b hu hv hm
    have hlarge : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
    have hzero : Tendsto u atTop (𝓝 0) := by
      refine (hv.div_atTop hlarge).congr' ?_
      filter_upwards [hm, hlarge.eventually_gt_atTop 0] with n hn hp
      change v n = (φ n : ℝ) * u n at hn
      exact (div_eq_iff hp.ne').mpr (hn.trans (mul_comm _ _))
    exact tendsto_nhds_unique hu hzero
  · intro a b hb
    change a = 0 at hb
    subst a
    have hlarge : Tendsto (fun n : ℕ => max 1 (n : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_natCast_atTop_atTop
    refine ⟨_, fun _ => b, ?_, hlarge.const_div_atTop b, tendsto_const_nhds⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with n hn
    change b = (n : ℝ) * (b / max 1 (n : ℝ))
    rw [max_eq_right hn, mul_div_cancel₀ _ (zero_lt_one.trans_le hn).ne']

theorem steep_inverse_graph :
    GraphConverges (fun n y => {x | y ∈ steep n x}) (fun _ => {(0 : ℝ)}) :=
  steep_graph.inverse

/-- With the input held fixed at zero the graphs would miss every nonzero output. -/
theorem vertical_fiber :
    (∀ n, steep n 0 = {0}) ∧ vertical 0 = univ ∧ vertical 0 ≠ {0} := by
  refine ⟨fun n => by simp [steep], by simp [vertical], ?_⟩
  intro h
  have h₁ : (1 : ℝ) ∈ vertical 0 := rfl
  simp [h] at h₁

/-- The equation for the second branch excludes the input zero without division. -/
def escaping (x : ℝ) : Set ℝ := {y | y = 0 ∨ x * y = 1}

theorem escaping_fibers :
    escaping 0 = {0} ∧ ∀ x : ℝ, x ≠ 0 → escaping x = {0, 1 / x} := by
  constructor
  · ext y
    simp [escaping]
  · intro x hx
    ext y
    simp only [escaping, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, eq_div_iff hx,
      mul_comm x y]

theorem escaping_closed : IsClosed (setValuedGraph escaping) := by
  have hx := WithLp.continuous_fst 2 ℝ ℝ
  have hy := WithLp.continuous_snd 2 ℝ ℝ
  exact (isClosed_eq hy (continuous_const (y := 0))).union
    (isClosed_eq (hx.mul hy) (continuous_const (y := 1)))

theorem escaping_outer : ∀ x, OuterSemicontinuousAt escaping x :=
  forall_outerSemicontinuousAt_iff_isClosed_setValuedGraph.mpr escaping_closed

theorem escaping_lower : LowerHemicontinuousAt escaping 0 := by
  apply innerSemicontinuousAt_iff_lowerHemicontinuousAt.mp
  intro u _ y hy
  rw [escaping_fibers.1, mem_singleton_iff] at hy
  exact ⟨fun _ => y, .of_forall fun _ => Or.inl hy, tendsto_const_nhds⟩

theorem escaping_not_upper : ¬ UpperHemicontinuousAt escaping 0 := by
  intro h
  have hV : escaping 0 ⊆ Iio 1 := by simp [escaping_fibers.1]
  have hev := (h.forall_isOpen _ isOpen_Iio hV).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  obtain ⟨x, hx, hsub⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and hev).exists
  have hm : 1 / x ∈ escaping x := by rw [escaping_fibers.2 x hx.1.ne']; simp
  exact (one_lt_one_div hx.1 hx.2).not_gt (hsub hm)

/-! ## Positive tangents and negative normals -/

theorem ray_outer (t : ℕ → ℝ) (hp : ∀ n, 0 < t n) :
    outerLimit (fun n => {w | (0 : ℝ) + t n • w ∈ Ici 0}) = Ici 0 := by
  have he (n : ℕ) : {w | (0 : ℝ) + t n • w ∈ Ici 0} = Ici 0 := by
    ext w
    simp [smul_eq_mul, mul_nonneg_iff_of_pos_left (hp n)]
  simp_rw [he]
  ext d
  constructor
  · rintro ⟨φ, _, u, hm, hu⟩
    exact isClosed_Ici.mem_of_tendsto hu (.of_forall hm)
  · exact fun hd => ⟨id, strictMono_id, fun _ => d, fun _ => hd, tendsto_const_nhds⟩

theorem ray_tangent : posTangentConeAt (Ici (0 : ℝ)) 0 = Ici 0 := by
  rw [posTangentConeAt_eq_iUnion_outerLimit self_mem_Ici]
  ext d
  simp only [mem_iUnion]
  constructor
  · rintro ⟨t, hp, _, hd⟩
    rwa [ray_outer t hp] at hd
  · intro hd
    obtain ⟨t, _, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    exact ⟨t, hp, ht, by rwa [ray_outer t hp]⟩

theorem ray_regular_normal : regularNormalConeAt (Ici (0 : ℝ)) 0 = Iic 0 := by
  ext v
  rw [mem_regularNormalConeAt_iff_forall_outerLimit self_mem_Ici, mem_Iic]
  constructor
  · intro h
    obtain ⟨t, _, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    have h₁ := h t hp ht 1 (by rw [ray_outer t hp]; simp)
    simpa [Real.inner_apply] using h₁
  · intro hv t hp _ d hd
    rw [ray_outer t hp] at hd
    rw [Real.inner_apply]
    exact mul_nonpos_of_nonpos_of_nonneg hv hd

end Optimlib.Examples.SetLimit

#print axioms Optimlib.outerLimit
#print axioms Optimlib.innerLimit
#print axioms Optimlib.PKConverges
#print axioms Optimlib.mem_outerLimit_iff
#print axioms Optimlib.mem_innerLimit_iff
#print axioms Optimlib.mem_outerLimit_of_tendsto
#print axioms Optimlib.innerLimit_subset_outerLimit
#print axioms Optimlib.mem_outerLimit_iff_frequently
#print axioms Optimlib.mem_innerLimit_iff_eventually
#print axioms Optimlib.isClosed_outerLimit
#print axioms Optimlib.isClosed_innerLimit
#print axioms Optimlib.outerLimit_congr
#print axioms Optimlib.innerLimit_congr
#print axioms Optimlib.PKConverges.outerLimit_eq
#print axioms Optimlib.PKConverges.innerLimit_eq
#print axioms Optimlib.PKConverges.isClosed
#print axioms Optimlib.PKConverges.unique
#print axioms Optimlib.posTangentConeAt_eq_iUnion_outerLimit
#print axioms Optimlib.mem_regularNormalConeAt_iff_forall_outerLimit
#print axioms Optimlib.GraphConverges
#print axioms Optimlib.graphConverges_iff
#print axioms Optimlib.GraphConverges.inverse
#print axioms Optimlib.graphConverges_inverse_iff
#print axioms Optimlib.OuterSemicontinuousAt
#print axioms Optimlib.InnerSemicontinuousAt
#print axioms Optimlib.forall_outerSemicontinuousAt_iff_isClosed_setValuedGraph
#print axioms Optimlib.innerSemicontinuousAt_iff_lowerHemicontinuousAt
#print axioms Optimlib.Examples.SetLimit.alternating
#print axioms Optimlib.Examples.SetLimit.alternating_outer
#print axioms Optimlib.Examples.SetLimit.alternating_inner
#print axioms Optimlib.Examples.SetLimit.alternating_no_limit
#print axioms Optimlib.Examples.SetLimit.delayed
#print axioms Optimlib.Examples.SetLimit.empty_prefix_limits
#print axioms Optimlib.Examples.SetLimit.recovery_without_selection
#print axioms Optimlib.Examples.SetLimit.steep
#print axioms Optimlib.Examples.SetLimit.vertical
#print axioms Optimlib.Examples.SetLimit.steep_graph
#print axioms Optimlib.Examples.SetLimit.steep_inverse_graph
#print axioms Optimlib.Examples.SetLimit.vertical_fiber
#print axioms Optimlib.Examples.SetLimit.escaping
#print axioms Optimlib.Examples.SetLimit.escaping_fibers
#print axioms Optimlib.Examples.SetLimit.escaping_closed
#print axioms Optimlib.Examples.SetLimit.escaping_outer
#print axioms Optimlib.Examples.SetLimit.escaping_lower
#print axioms Optimlib.Examples.SetLimit.escaping_not_upper
#print axioms Optimlib.Examples.SetLimit.ray_outer
#print axioms Optimlib.Examples.SetLimit.ray_tangent
#print axioms Optimlib.Examples.SetLimit.ray_regular_normal
