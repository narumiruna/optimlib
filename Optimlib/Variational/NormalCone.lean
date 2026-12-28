/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.TangentSet
public import Optimlib.Cone.Moreau

/-!
# Normal cones and moving-base tangency

The Fréchet condition controls the error relative to the displacement. In finite dimension,
compactness of the unit sphere identifies these regular normals with the polar of the outer
positive tangent cone. Limiting normals allow both point and normal to vary. Clarke tangency
allows the base point to vary independently of the step size.

All three normal cones are empty at infeasible points.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology RealInnerProductSpace

namespace Optimlib

section Tangents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {x : E}

/-- Clarke tangent directions work along every sequence of feasible base points and every
sequence of positive steps tending to zero. -/
def clarkeTangentConeAt (S : Set E) (x : E) : Set E :=
  {d | x ∈ S ∧ ∀ y : ℕ → E, Tendsto y atTop (𝓝 x) → (∀ n, y n ∈ S) →
    ∀ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] 0) →
      ∃ u : ℕ → E, Tendsto u atTop (𝓝 d) ∧ ∀ᶠ n in atTop, y n + h n • u n ∈ S}

theorem clarkeTangentConeAt_subset_innerTangentConeAt (S : Set E) (x : E) :
    clarkeTangentConeAt S x ⊆ innerTangentConeAt S x :=
  fun _ hd => hd.2 (fun _ => x) tendsto_const_nhds (fun _ => hd.1)

theorem clarkeTangentConeAt_subset_posTangentConeAt (S : Set E) (x : E) :
    clarkeTangentConeAt S x ⊆ posTangentConeAt S x :=
  fun _ hd => innerTangentConeAt_subset_posTangentConeAt hd.1
    (clarkeTangentConeAt_subset_innerTangentConeAt S x hd)

theorem clarkeTangentConeAt_of_mem_interior (hx : x ∈ interior S) :
    clarkeTangentConeAt S x = Set.univ := by
  refine Set.eq_univ_of_forall fun d => ⟨interior_subset hx, fun y hy _ h hh => ?_⟩
  refine ⟨fun _ => d, tendsto_const_nhds, ?_⟩
  have hlim : Tendsto (fun n => y n + h n • d) atTop (𝓝 x) := by
    simpa using hy.add ((tendsto_nhdsWithin_iff.mp hh).1.smul_const d)
  exact hlim.eventually (mem_interior_iff_mem_nhds.mp hx)

end Tangents

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {S : Set H} {x v d : H}

/-- The regular (Fréchet) normal cone, with a nonpositive first-order upper bound. -/
def regularNormalConeAt (S : Set H) (x : H) : Set H :=
  {v | x ∈ S ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[S] x, ⟪v, y - x⟫ ≤ ε * ‖y - x‖}

theorem mem_regularNormalConeAt_iff : v ∈ regularNormalConeAt S x ↔
    x ∈ S ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[S] x, ⟪v, y - x⟫ ≤ ε * ‖y - x‖ := Iff.rfl

/-- The limiting (Mordukhovich) normal cone consists of limits of nearby regular normals. -/
def limitingNormalConeAt (S : Set H) (x : H) : Set H :=
  {v | x ∈ S ∧ ∃ y w : ℕ → H, Tendsto y atTop (𝓝 x) ∧ Tendsto w atTop (𝓝 v) ∧
    ∀ n, w n ∈ regularNormalConeAt S (y n)}

theorem mem_limitingNormalConeAt_iff : v ∈ limitingNormalConeAt S x ↔
    x ∈ S ∧ ∃ y w : ℕ → H, Tendsto y atTop (𝓝 x) ∧ Tendsto w atTop (𝓝 v) ∧
      ∀ n, w n ∈ regularNormalConeAt S (y n) := Iff.rfl

/-- Clarke normals pair nonpositively with all moving-base tangents. -/
def clarkeNormalConeAt (S : Set H) (x : H) : Set H :=
  {v | x ∈ S ∧ ∀ d ∈ clarkeTangentConeAt S x, ⟪v, d⟫ ≤ 0}

theorem mem_clarkeNormalConeAt_iff : v ∈ clarkeNormalConeAt S x ↔
    x ∈ S ∧ ∀ d ∈ clarkeTangentConeAt S x, ⟪v, d⟫ ≤ 0 := Iff.rfl

theorem clarkeNormalConeAt_eq_conePolar [CompleteSpace H] (hx : x ∈ S) :
    clarkeNormalConeAt S x = (conePolar (clarkeTangentConeAt S x) : Set H) := by
  ext v
  rw [SetLike.mem_coe, mem_conePolar, mem_clarkeNormalConeAt_iff, and_iff_right hx]

theorem regularNormalConeAt_subset_limitingNormalConeAt (S : Set H) (x : H) :
    regularNormalConeAt S x ⊆ limitingNormalConeAt S x :=
  fun v hv => ⟨hv.1, fun _ => x, fun _ => v, tendsto_const_nhds, tendsto_const_nhds,
    fun _ => hv⟩

private theorem inner_le_of_scaled_bound {ε t : ℝ} (ht : 0 < t)
    (h : ⟪v, x + t • d - x⟫ ≤ ε * ‖x + t • d - x‖) : ⟪v, d⟫ ≤ ε * ‖d‖ := by
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le,
    mul_left_comm ε] at h
  exact le_of_mul_le_mul_left h ht

/-- The easy direction of tangent polarity does not need finite dimension. -/
theorem inner_nonpos_of_mem_regularNormalConeAt (hv : v ∈ regularNormalConeAt S x)
    (hd : d ∈ posTangentConeAt S x) : ⟪v, d⟫ ≤ 0 := by
  obtain ⟨h, hh, u, hu, hS⟩ := (mem_posTangentConeAt_iff_exists_tendsto hv.1).mp hd
  obtain ⟨hh₀, hpos⟩ := tendsto_nhdsWithin_iff.mp hh
  have hy : Tendsto (fun n => x + h n • u n) atTop (𝓝[S] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hS⟩
    simpa using (tendsto_const_nhds (x := x)).add (hh₀.smul hu)
  have hε : Tendsto (fun ε : ℝ => ε * ‖d‖) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using hi.mul_const ‖d‖
  refine ge_of_tendsto hε ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε₀
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.inner hu) (hu.norm.const_mul ε) ?_
  filter_upwards [hpos, hy.eventually (hv.2 ε hε₀)] with n hn hbound
  exact inner_le_of_scaled_bound hn hbound

/-- A violated Fréchet estimate gives a sequence of unit secants. In finite dimension a
subsequence converges to a tangent direction that violates polarity. -/
theorem regularNormalConeAt_eq_conePolar [FiniteDimensional ℝ H] (hx : x ∈ S) :
    regularNormalConeAt S x = (conePolar (posTangentConeAt S x) : Set H) := by
  ext v
  rw [SetLike.mem_coe, mem_conePolar]
  refine ⟨fun hv _ hd => inner_nonpos_of_mem_regularNormalConeAt hv hd, fun hv => ⟨hx, ?_⟩⟩
  intro ε hε
  by_contra h
  obtain ⟨y, hy, hbad⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp h).and_eventually eventually_mem_nhdsWithin)
  have hne (n : ℕ) : y n - x ≠ 0 := by
    intro he
    exact (hbad n).1 (by simp [he])
  let u (n : ℕ) := ‖y n - x‖⁻¹ • (y n - x)
  have hu (n : ℕ) : u n ∈ Metric.sphere (0 : H) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) (hne n)
  obtain ⟨d, _, φ, hφ, hd⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hu
  have ht : Tendsto (fun i => ‖y (φ i) - x‖) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun i => norm_pos_iff.mpr (hne _)⟩
    simpa using (((tendsto_nhdsWithin_iff.mp hy).1.comp hφ.tendsto_atTop).sub_const x).norm
  have hdS : d ∈ posTangentConeAt S x := by
    refine mem_posTangentConeAt_of_tendsto ht hd (.of_forall fun i => ?_)
    simp only [Function.comp_apply, u, smul_inv_smul₀ (norm_ne_zero_iff.mpr (hne _)),
      add_sub_cancel]
    exact (hbad _).2
  refine not_lt_of_ge (hv d hdS) (hε.trans_le (ge_of_tendsto (tendsto_const_nhds.inner hd) ?_))
  refine .of_forall fun i => ?_
  simp only [Function.comp_apply, u, real_inner_smul_right]
  rw [le_inv_mul_iff₀ (norm_pos_iff.mpr (hne _)), mul_comm]
  exact (not_le.mp (hbad _).1).le

/-- Choose a step small enough for the Fréchet estimate to hold for every feasible
perturbation with a given bound on its velocity. -/
private theorem exists_regularNormalConeAt_step (hv : v ∈ regularNormalConeAt S x)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ∃ t : ℝ, 0 < t ∧ t ≤ ε ∧ ∀ u : H, ‖u‖ ≤ R → x + t • u ∈ S → ⟪v, u⟫ ≤ ε * ‖u‖ := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hv.2 ε hε))
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hε (div_pos hδ hR))
  obtain ⟨htε, htδ⟩ := lt_min_iff.mp ht'
  refine ⟨t, ht, htε.le, fun u hu hS => inner_le_of_scaled_bound ht (h ?_ hS)⟩
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
  exact (mul_le_mul_of_nonneg_left hu ht.le).trans_lt ((lt_div_iff₀ hR).mp htδ)

/-- The moving-base quantifier lets us choose steps after seeing the radii of the local
Fréchet estimates. Thus even the limits of regular normals are Clarke normals. -/
theorem limitingNormalConeAt_subset_clarkeNormalConeAt (S : Set H) (x : H) :
    limitingNormalConeAt S x ⊆ clarkeNormalConeAt S x := by
  rintro v ⟨hx, y, w, hy, hw, hreg⟩
  refine ⟨hx, fun d hd => ?_⟩
  obtain ⟨ε, _, hpos, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hR : 0 < ‖d‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  choose t ht htε hbound using fun n => exists_regularNormalConeAt_step (hreg n) (hpos n) hR
  have ht₀ : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun n => (ht n).le) htε,
      .of_forall ht⟩
  obtain ⟨u, hu, hS⟩ := hd.2 y hy (fun n => (hreg n).1) t ht₀
  have hlim := hε.mul hu.norm
  rw [zero_mul] at hlim
  refine le_of_tendsto_of_tendsto (hw.inner hu) hlim ?_
  filter_upwards [hu.norm.eventually_lt_const (lt_add_one _), hS] with n hn hnS
  exact hbound n (u n) hn.le hnS

@[simp] theorem zero_mem_regularNormalConeAt_iff : (0 : H) ∈ regularNormalConeAt S x ↔ x ∈ S := by
  refine ⟨fun h => h.1, fun hx => ⟨hx, fun ε hε => .of_forall fun y => ?_⟩⟩
  rw [inner_zero_left]
  exact mul_nonneg hε.le (norm_nonneg _)

theorem clarkeNormalConeAt_of_mem_interior (hx : x ∈ interior S) :
    clarkeNormalConeAt S x = {0} := by
  ext v
  rw [mem_clarkeNormalConeAt_iff, clarkeTangentConeAt_of_mem_interior hx,
    and_iff_right (interior_subset hx), Set.mem_singleton_iff]
  exact ⟨fun h => real_inner_self_nonpos.mp (h v trivial), by rintro rfl; simp⟩

theorem limitingNormalConeAt_of_mem_interior (hx : x ∈ interior S) :
    limitingNormalConeAt S x = {0} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ?_)
  · rw [← clarkeNormalConeAt_of_mem_interior hx]
    exact limitingNormalConeAt_subset_clarkeNormalConeAt S x
  · exact regularNormalConeAt_subset_limitingNormalConeAt S x
      (zero_mem_regularNormalConeAt_iff.mpr (interior_subset hx))

theorem regularNormalConeAt_of_mem_interior (hx : x ∈ interior S) :
    regularNormalConeAt S x = {0} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    (zero_mem_regularNormalConeAt_iff.mpr (interior_subset hx)))
  rw [← limitingNormalConeAt_of_mem_interior hx]
  exact regularNormalConeAt_subset_limitingNormalConeAt S x

end Optimlib
