/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter Metric
open scoped Topology ENNReal RealInnerProductSpace

namespace Optimlib.Examples.MetricRegularity

local notation "Plane" => WithLp 2 (ℝ × ℝ)

/-! ## A fixed right-hand side versus arbitrary nearby right-hand sides -/

def absMap (a : ℝ) : Set ℝ := {|a|}

/-- Distance to the zero fiber of absolute value equals the residual. -/
theorem abs_subregular : MetricSubregularAt absMap 0 0 1 := by
  refine ⟨by simp [absMap], one_pos, 1, one_pos, fun a _ => ?_⟩
  have hf : {z | (0 : ℝ) ∈ absMap z} = {0} := by
    ext z
    simp [absMap, eq_comm]
  rw [hf]
  simp [absMap, edist_dist, Real.dist_eq]

/-- A negative right-hand side has no preimage, however near zero. -/
theorem abs_negative_fiber {b : ℝ} (hb : b < 0) : {z | b ∈ absMap z} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => hb.not_ge ?_
  change b = |z| at hz
  exact (abs_nonneg z).trans hz.ge

theorem abs_not_regular (K : ℝ) : ¬ MetricRegularAt absMap 0 0 K := by
  rintro ⟨_, _, r, hr, h⟩
  have hn : -(r / 2) < 0 := by linarith
  have hb : dist (-(r / 2)) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_neg hn]
    linarith
  have hbad := h 0 _ (by simpa) hb
  rw [abs_negative_fiber hn, infEDist_empty] at hbad
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (infEDist_ne_top (show (absMap 0).Nonempty from ⟨0, by simp [absMap]⟩)) (top_le_iff.mp hbad)

theorem abs_inverse_not_aubin : ¬ AubinAt (fun b => {a | b ∈ absMap a}) 0 0 := by
  rw [← exists_metricRegularAt_iff_aubinAt_inverse]
  exact not_exists.mpr abs_not_regular

/-! ## Zero constant, empty fibers and infinite modulus -/

/-- The constant map admits the exact bound zero. -/
theorem constant_aubin : AubinWithAt (fun _ : ℝ => {(0 : ℝ)}) 0 0 0 := by
  refine ⟨rfl, le_rfl, 1, one_pos, fun a a' b _ _ _ hb => ⟨0, rfl, ?_⟩⟩
  simp [Set.mem_singleton_iff.mp hb]

/-- Even for nonzero output covectors, the input normal of the constant graph vanishes. -/
theorem constant_horizontal_component {u v : ℝ}
    (hu : u ∈ limitingCoderivative (fun _ : ℝ => {(0 : ℝ)}) 0 0 v) : u = 0 := by
  simpa using constant_aubin.norm_le_of_mem_limitingCoderivative hu

theorem constant_unit_direction :
    limitingCoderivative (fun _ : ℝ => {(0 : ℝ)}) 0 0 1 = {0} := by
  ext u
  rw [Set.mem_singleton_iff]
  refine ⟨constant_horizontal_component, ?_⟩
  rintro rfl
  simpa using show (0 : ℝ) ∈ limitingCoderivative (fun a : ℝ => {(0 : ℝ →L[ℝ] ℝ) a}) 0
      ((0 : ℝ →L[ℝ] ℝ) 0) 1 from by
    rw [limitingCoderivative_continuousLinearMap]
    simp

/-- The inverse of the constant map is regular although every nonzero input has empty fiber. -/
theorem vertical_regular : MetricRegularAt (fun a : ℝ => {_b : ℝ | a ∈ ({0} : Set ℝ)}) 0 0 1 :=
  (constant_aubin.mono zero_le_one).metricRegularAt_inverse one_pos

theorem vertical_subregular :
    MetricSubregularAt (fun a : ℝ => {_b : ℝ | a = 0}) 0 0 1 :=
  vertical_regular.subregular

theorem vertical_empty_fiber {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    infEDist b {_z : ℝ | a ∈ ({0} : Set ℝ)} = ∞ := by
  simp [ha]

/-- The vertical graph itself is not Aubin. Both sides of the modulus identity are infinite. -/
theorem vertical_infinite :
    let F := fun a : ℝ => {_b : ℝ | a = 0}
    aubinModulus F 0 0 = ∞ ∧ limitingCoderivativeNorm F 0 0 = ∞ := by
  intro F
  have hcl : IsClosed (setValuedGraph F) :=
    isClosed_eq (WithLp.continuous_fst 2 ℝ ℝ) continuous_const
  have hm := aubinModulus_eq_limitingCoderivativeNorm (F := F) (x := 0) (y := 0) rfl
    (hcl.isLocallyClosed.isLocallyClosedAt rfl)
  suffices h : aubinModulus F 0 0 = ∞ from ⟨h, hm.symm.trans h⟩
  rw [← not_lt_top_iff, aubinModulus_lt_top_iff]
  rintro ⟨L, _, _, r, hr, ha⟩
  have hp : 0 < r / 2 := by positivity
  have hh : dist (r / 2) 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_pos hp]; linarith
  obtain ⟨b, hb, _⟩ := ha 0 _ 0 (by simpa) hh (by simpa) rfl
  exact hp.ne' hb

/-! ## Exact positive modulus and the zero direction -/

def twice (x : ℝ) : Set ℝ := {2 * x}

theorem twice_aubin : AubinWithAt twice 0 0 2 := by
  refine ⟨by simp [twice], by norm_num, 1, one_pos, fun a a' b _ _ _ hb => ⟨2 * a', rfl, ?_⟩⟩
  change b = 2 * a at hb
  rw [hb, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem twice_zero_direction : limitingCoderivative twice 0 0 0 = {0} :=
  AubinAt.limitingCoderivative_zero ⟨2, twice_aubin⟩

/-- The output covector one gives the sharp lower bound. -/
theorem twice_unit_direction : limitingCoderivative twice 0 0 1 = {2} := by
  unfold twice
  simpa [map_smulₛₗ] using
    limitingCoderivative_continuousLinearMap ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 1

theorem twice_exact_modulus :
    aubinModulus twice 0 0 = 2 ∧ limitingCoderivativeNorm twice 0 0 = 2 := by
  have hcl : IsClosed (setValuedGraph twice) :=
    isClosed_eq (WithLp.continuous_snd 2 ℝ ℝ)
      (continuous_const.mul (WithLp.continuous_fst 2 ℝ ℝ))
  have hm := aubinModulus_eq_limitingCoderivativeNorm twice_aubin.1
    (hcl.isLocallyClosed.isLocallyClosedAt twice_aubin.1)
  have hu : (2 : ℝ) ∈ limitingCoderivative twice 0 0 1 := by rw [twice_unit_direction]; rfl
  have hlo : 2 ≤ limitingCoderivativeNorm twice 0 0 :=
    le_iSup₂_of_le 1 (by simp) (le_iSup₂_of_le 2 hu (by norm_num))
  have he : aubinModulus twice 0 0 = 2 := le_antisymm
    (by simpa using twice_aubin.aubinModulus_le) (hm ▸ hlo)
  exact ⟨he, hm.symm.trans he⟩

/-! ## An exact modulus need not be an admissible constant -/

def squareMap (x : ℝ) : Set ℝ := {x ^ 2}

theorem square_positive {L : ℝ} (hL : 0 < L) : AubinWithAt squareMap 0 0 L := by
  refine ⟨by simp [squareMap], hL.le, L / 2, by positivity, fun a a' b ha ha' _ hb =>
    ⟨a' ^ 2, rfl, ?_⟩⟩
  change b = a ^ 2 at hb
  rw [hb, Real.dist_eq, Real.dist_eq, sq_sub_sq, abs_mul]
  rw [Real.dist_eq, sub_zero] at ha ha'
  exact mul_le_mul_of_nonneg_right (by linarith [abs_add_le a a']) (abs_nonneg _)

theorem square_modulus_not_attained :
    aubinModulus squareMap 0 0 = 0 ∧ ¬ AubinWithAt squareMap 0 0 0 := by
  constructor
  · rcases eq_zero_or_pos (aubinModulus squareMap 0 0) with h | h
    · exact h
    obtain ⟨L, _, hL, hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    exact (hlt.not_ge (square_positive (ENNReal.ofReal_pos.mp hL)).aubinModulus_le).elim
  · rintro ⟨_, _, r, hr, hw⟩
    have hp : 0 < r / 2 := by positivity
    have hh : dist (r / 2) 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_pos hp]; linarith
    obtain ⟨b, hb, hd⟩ := hw 0 _ 0 (by simpa) hh (by simpa) (by simp [squareMap])
    change b = (r / 2) ^ 2 at hb
    rw [hb, zero_mul] at hd
    exact (dist_pos.mpr (sq_pos_of_pos hp).ne).not_ge hd

/-! ## Local closedness suffices -/

def openIdentity (a : ℝ) : Set ℝ := {b | a ∈ Set.Ioo (-1 : ℝ) 1 ∧ b = a}

theorem openIdentity_germ :
    setValuedGraph openIdentity =ᶠ[𝓝 (0 : Plane)] setValuedGraph (fun a : ℝ => {a}) := by
  rw [eventuallyEqSet_iff]
  have hf := (WithLp.continuous_fst 2 ℝ ℝ).tendsto (0 : Plane)
  filter_upwards [hf.eventually (Ioo_mem_nhds (a := -1) (b := 1) (by norm_num) (by norm_num))]
    with p hp
  exact and_iff_right hp

theorem openIdentity_locallyClosed : IsLocallyClosedAt (setValuedGraph openIdentity) 0 :=
  isLocallyClosedAt_iff_exists_isClosed_eventuallyEqSet.mpr
    ⟨_, isClosed_eq (WithLp.continuous_snd 2 ℝ ℝ) (WithLp.continuous_fst 2 ℝ ℝ), openIdentity_germ⟩

theorem openIdentity_not_closed : ¬ IsClosed (setValuedGraph openIdentity) := by
  intro h
  have hd : Continuous (fun a : ℝ => WithLp.toLp 2 (a, a)) :=
    (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp (continuous_id.prodMk continuous_id)
  have hs : IsClosed (Set.Ioo (-1 : ℝ) 1) := by
    have hpre : (fun a : ℝ => WithLp.toLp 2 (a, a)) ⁻¹' setValuedGraph openIdentity =
        Set.Ioo (-1 : ℝ) 1 := by
      ext a
      simp [openIdentity]
    rw [← hpre]
    exact h.preimage hd
  have he := hs.closure_eq
  rw [closure_Ioo (by norm_num)] at he
  have h1 : (1 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := he ▸ Set.right_mem_Icc.mpr (by norm_num)
  exact lt_irrefl _ h1.2

theorem openIdentity_coderivative (v : ℝ) : limitingCoderivative openIdentity 0 0 v = {v} := by
  have h := limitingCoderivative_continuousLinearMap (ContinuousLinearMap.id ℝ ℝ) 0 v
  rw [ContinuousLinearMap.adjoint_id] at h
  refine Eq.trans ?_ h
  ext u
  rw [mem_limitingCoderivative_iff, mem_limitingCoderivative_iff]
  exact Iff.of_eq (congrArg (fun s => WithLp.toLp 2 (u, -v) ∈ s)
    (limitingNormalConeAt_congr openIdentity_germ))

/-- Apply the locally closed graph criterion without replacing the map by a closed extension. -/
theorem openIdentity_aubin : AubinAt openIdentity 0 0 :=
  (aubinAt_iff_limitingCoderivative_zero (by norm_num [openIdentity])
    openIdentity_locallyClosed).mpr (openIdentity_coderivative 0)

/-- The inverse witnesses also prove metric regularity with the same constant. -/
theorem openIdentity_regular : MetricRegularAt openIdentity 0 0 1 := by
  rw [metricRegularAt_iff_aubinWithAt_inverse one_pos openIdentity_locallyClosed]
  refine ⟨by norm_num [openIdentity], zero_le_one, 1, one_pos, fun a a' b _ ha' _ hb => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_lt] at ha'
  change a ∈ openIdentity b at hb
  exact ⟨a', ⟨ha', rfl⟩, by rw [hb.2, one_mul]⟩

/-! ## Dropping local closedness invalidates the converse -/

/-- At zero the fiber is `{0}`; at every other input it is the open positive ray. -/
def punctured (a : ℝ) : Set ℝ := {b | (a = 0 ∧ b = 0) ∨ (a ≠ 0 ∧ 0 < b)}

theorem punctured_origin : (0 : Plane) ∈ setValuedGraph punctured := Or.inl ⟨rfl, rfl⟩

theorem punctured_interior {p : Plane} (hp : p ∈ setValuedGraph punctured) (hne : p ≠ 0) :
    p ∈ interior (setValuedGraph punctured) := by
  rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact (hne (WithLp.ofLp_injective 2 (Prod.ext ha hb))).elim
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [((WithLp.continuous_fst 2 ℝ ℝ).tendsto p).eventually_ne ha,
    ((WithLp.continuous_snd 2 ℝ ℝ).tendsto p).eventually_const_lt hb] with q hq hq'
  exact Or.inr ⟨hq, hq'⟩

/-- Perturb horizontal and vertical boundary directions before taking the tangent limit. -/
theorem punctured_tangent :
    posTangentConeAt (setValuedGraph punctured) 0 = {d : Plane | 0 ≤ d.snd} := by
  ext d
  rw [mem_posTangentConeAt_iff_exists_tendsto punctured_origin]
  constructor
  · rintro ⟨t, ht, w, hw, hm⟩
    refine ge_of_tendsto (((WithLp.continuous_snd 2 ℝ ℝ).tendsto d).comp hw) ?_
    filter_upwards [(tendsto_nhdsWithin_iff.mp ht).2, hm] with n hn hmem
    apply (mul_nonneg_iff_of_pos_left (show 0 < t n from hn)).mp
    rw [zero_add] at hmem
    exact hmem.elim (fun h => h.2.ge) (fun h => h.2.le)
  · intro hd
    obtain ⟨t, ht⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
    obtain ⟨ht₀, hpos⟩ := tendsto_nhdsWithin_iff.mp ht
    let a (n : ℕ) := if d.fst = 0 then t n else d.fst
    have ha : Tendsto a atTop (𝓝 d.fst) := by
      by_cases h : d.fst = 0
      · simpa [a, h] using ht₀
      · simp [a, h]
    have hb : Tendsto (fun n => d.snd + t n) atTop (𝓝 d.snd) := by
      simpa using ht₀.const_add d.snd
    refine ⟨t, ht, fun n => WithLp.toLp 2 (a n, d.snd + t n),
      ((WithLp.prod_continuous_toLp 2 ℝ ℝ).tendsto _).comp (ha.prodMk_nhds hb), ?_⟩
    filter_upwards [hpos] with n hn
    change 0 < t n at hn
    have han : a n ≠ 0 := by unfold a; split <;> first | assumption | exact hn.ne'
    rw [zero_add]
    exact Or.inr ⟨mul_ne_zero hn.ne' han, mul_pos hn (add_pos_of_nonneg_of_pos hd hn)⟩

theorem punctured_regular_fst {p w : Plane}
    (hw : w ∈ regularNormalConeAt (setValuedGraph punctured) p) : w.fst = 0 := by
  by_cases h : p = 0
  · subst p
    have ht : WithLp.toLp 2 (w.fst, (0 : ℝ)) ∈ posTangentConeAt (setValuedGraph punctured) 0 := by
      rw [punctured_tangent]
      exact (le_rfl : (0 : ℝ) ≤ 0)
    have hi := inner_nonpos_of_mem_regularNormalConeAt hw ht
    rw [WithLp.prod_inner_apply] at hi
    change ⟪w.fst, w.fst⟫ + ⟪w.snd, (0 : ℝ)⟫ ≤ 0 at hi
    rwa [inner_zero_right, add_zero, real_inner_self_nonpos] at hi
  rw [regularNormalConeAt_of_mem_interior (punctured_interior hw.1 h), Set.mem_singleton_iff] at hw
  rw [hw]
  rfl

/-- The horizontal normal test passes at the origin. -/
theorem punctured_zero_direction : limitingCoderivative punctured 0 0 0 = {0} := by
  ext u
  rw [mem_limitingCoderivative_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, p, w, _, hw, hm⟩
    exact tendsto_nhds_unique_of_eventuallyEq (((WithLp.continuous_fst 2 ℝ ℝ).tendsto _).comp hw)
      tendsto_const_nhds (.of_forall fun n => punctured_regular_fst (hm n))
  · rintro rfl
    rw [neg_zero]
    exact regularNormalConeAt_subset_limitingNormalConeAt _ _
      (zero_mem_regularNormalConeAt_iff.mpr punctured_origin)

/-- A fixed small output cannot follow the input to zero. -/
theorem punctured_not_aubin : ¬ AubinAt punctured 0 0 := by
  rintro ⟨L, _, _, r, hr, ha⟩
  obtain ⟨t, ht⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨ht₀, hpos⟩ := tendsto_nhdsWithin_iff.mp ht
  have hp : 0 < r / 2 := by positivity
  have hb : dist (r / 2) 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_pos hp]; linarith
  have hz : r / 2 ≤ L * dist (0 : ℝ) 0 := by
    refine ge_of_tendsto ((ht₀.dist tendsto_const_nhds).const_mul L) ?_
    filter_upwards [ht₀.eventually (ball_mem_nhds 0 hr), hpos] with n hn htn
    obtain ⟨b, hmem, hdist⟩ := ha (t n) 0 (r / 2) hn (by simpa) hb
      (Or.inr ⟨(show 0 < t n from htn).ne', hp⟩)
    have he : b = 0 := (hmem.resolve_right fun h => h.1 rfl).2
    rwa [he, Real.dist_eq, sub_zero, abs_of_pos hp] at hdist
  rw [dist_self, mul_zero] at hz
  exact hp.not_ge hz

theorem punctured_not_locallyClosed : ¬ IsLocallyClosedAt (setValuedGraph punctured) 0 := by
  intro hc
  exact punctured_not_aubin ((aubinAt_iff_limitingCoderivative_zero
    (F := punctured) (x := 0) (y := 0) punctured_origin hc).mpr punctured_zero_direction)

end Optimlib.Examples.MetricRegularity

#print axioms Optimlib.MetricRegularAt
#print axioms Optimlib.MetricSubregularAt
#print axioms Optimlib.AubinWithAt
#print axioms Optimlib.AubinAt
#print axioms Optimlib.aubinModulus
#print axioms Optimlib.AubinWithAt.aubinModulus_le
#print axioms Optimlib.aubinModulus_lt_top_iff
#print axioms Optimlib.AubinWithAt.mono
#print axioms Optimlib.MetricRegularAt.subregular
#print axioms Optimlib.MetricRegularAt.aubinWithAt_inverse
#print axioms Optimlib.AubinWithAt.metricRegularAt_inverse
#print axioms Optimlib.exists_metricRegularAt_iff_aubinAt_inverse

#print axioms Optimlib.limitingCoderivativeNorm
#print axioms Optimlib.prodL2_dist_le
#print axioms Optimlib.AubinWithAt.norm_le_of_mem_limitingCoderivative
#print axioms Optimlib.AubinAt.limitingCoderivative_zero
#print axioms Optimlib.limitingCoderivativeNorm_le_aubinModulus
#print axioms Optimlib.limitingCoderivativeNorm_lt_top_of_zero
#print axioms Optimlib.eventually_norm_lt_of_limitingCoderivativeNorm_lt

#print axioms Optimlib.aubinWithAt_of_limitingCoderivativeNorm_lt
#print axioms Optimlib.aubinAt_iff_limitingCoderivative_zero
#print axioms Optimlib.aubinModulus_eq_limitingCoderivativeNorm
#print axioms Optimlib.metricRegularAt_iff_aubinWithAt_inverse

#print axioms Optimlib.Examples.MetricRegularity.absMap
#print axioms Optimlib.Examples.MetricRegularity.abs_subregular
#print axioms Optimlib.Examples.MetricRegularity.abs_negative_fiber
#print axioms Optimlib.Examples.MetricRegularity.abs_not_regular
#print axioms Optimlib.Examples.MetricRegularity.abs_inverse_not_aubin
#print axioms Optimlib.Examples.MetricRegularity.constant_aubin
#print axioms Optimlib.Examples.MetricRegularity.constant_horizontal_component
#print axioms Optimlib.Examples.MetricRegularity.constant_unit_direction
#print axioms Optimlib.Examples.MetricRegularity.vertical_regular
#print axioms Optimlib.Examples.MetricRegularity.vertical_subregular
#print axioms Optimlib.Examples.MetricRegularity.vertical_empty_fiber
#print axioms Optimlib.Examples.MetricRegularity.vertical_infinite
#print axioms Optimlib.Examples.MetricRegularity.twice
#print axioms Optimlib.Examples.MetricRegularity.twice_aubin
#print axioms Optimlib.Examples.MetricRegularity.twice_zero_direction
#print axioms Optimlib.Examples.MetricRegularity.twice_unit_direction
#print axioms Optimlib.Examples.MetricRegularity.twice_exact_modulus
#print axioms Optimlib.Examples.MetricRegularity.squareMap
#print axioms Optimlib.Examples.MetricRegularity.square_positive
#print axioms Optimlib.Examples.MetricRegularity.square_modulus_not_attained
#print axioms Optimlib.Examples.MetricRegularity.openIdentity
#print axioms Optimlib.Examples.MetricRegularity.openIdentity_germ
#print axioms Optimlib.Examples.MetricRegularity.openIdentity_locallyClosed
#print axioms Optimlib.Examples.MetricRegularity.openIdentity_not_closed
#print axioms Optimlib.Examples.MetricRegularity.openIdentity_coderivative
#print axioms Optimlib.Examples.MetricRegularity.openIdentity_aubin
#print axioms Optimlib.Examples.MetricRegularity.openIdentity_regular
#print axioms Optimlib.Examples.MetricRegularity.punctured
#print axioms Optimlib.Examples.MetricRegularity.punctured_origin
#print axioms Optimlib.Examples.MetricRegularity.punctured_interior
#print axioms Optimlib.Examples.MetricRegularity.punctured_tangent
#print axioms Optimlib.Examples.MetricRegularity.punctured_regular_fst
#print axioms Optimlib.Examples.MetricRegularity.punctured_zero_direction
#print axioms Optimlib.Examples.MetricRegularity.punctured_not_aubin
#print axioms Optimlib.Examples.MetricRegularity.punctured_not_locallyClosed
