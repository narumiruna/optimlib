module

public import Optimlib.Algorithm.Simplex
public import Optimlib.Convex.PolyhedralVertex

@[expose] public section
set_option autoImplicit false
open Filter Topology
namespace Optimlib.LPBasis

variable {ι : Type*} [Fintype ι] {Y : Type*} [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {A : EuclideanSpace ℝ ι →L[ℝ] Y} {b : Y} {x : EuclideanSpace ℝ ι}
local notation "X" => EuclideanSpace ℝ ι

private def coords (s : Set ι) : Submodule ℝ X where
  carrier := {z | ∀ i, i ∉ s → z i = 0}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  smul_mem' := by
    intro a x hx i hi
    simp [hx i hi]

private theorem extend (hA : Function.Surjective A)
    (hk : ∀ v : X, A v = 0 → (∀ i, x i = 0 → v i = 0) → v = 0) :
    ∃ B : LPBasis A, B.solve (A x) = x := by
  let f := fun s => A.toLinearMap.domRestrict (coords s)
  let P := {s | x ∈ coords s ∧ Function.Surjective (f s)}
  have hu : Set.univ ∈ P := by
    refine ⟨fun i hi => False.elim (hi trivial), fun y => ?_⟩
    obtain ⟨z, hz⟩ := hA y
    exact ⟨⟨z, fun i hi => False.elim (hi trivial)⟩, hz⟩
  obtain ⟨s, ⟨hx, hs⟩, hm⟩ := P.exists_min_image Set.ncard (Set.toFinite _) ⟨_, hu⟩
  have hinj : Function.Injective (f s) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change A v = 0 at hv
    apply Subtype.ext
    refine hk v hv fun i hi => ?_
    by_contra hn
    have his : i ∈ s := by_contra fun h => hn (v.property i h)
    have hp : s \ {i} ∈ P := by
      constructor
      · intro j hj
        by_cases he : j = i
        · exact he.symm ▸ hi
        · exact hx j (fun h => hj ⟨h, he⟩)
      intro y
      obtain ⟨z, hz⟩ := hs y
      refine ⟨⟨z.val - (z.val i / v.val i) • v.val, ?_⟩, ?_⟩
      · intro j hj
        change z.val j - z.val i / v.val i * v.val j = 0
        by_cases he : j = i
        · rw [he, div_mul_cancel₀ _ hn, sub_self]
        have ho : j ∉ s := fun h => hj ⟨h, he⟩
        rw [z.property j ho, v.property j ho, mul_zero, sub_zero]
      · change A (z.val - _ • v.val) = y
        rw [map_sub, map_smul, hv, smul_zero, sub_zero]
        exact hz
    have hmin := hm _ hp
    have he := Set.ncard_sdiff_singleton_add_one his
    omega
  let e := LinearEquiv.ofBijective (f s) ⟨hinj, hs⟩
  let g := ((coords s).subtype.comp e.symm.toLinearMap).toContinuousLinearMap
  have hl : ∀ z, (∀ i, i ∉ s → z i = 0) → g (A z) = z := fun z hz =>
    congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)
  exact ⟨⟨s, g, fun y => e.apply_symm_apply y, fun y => (e.symm y).property, hl⟩, hl x hx⟩

theorem exists_basis (hA : Function.Surjective A) : Nonempty (LPBasis A) := by
  obtain ⟨B, _⟩ := extend (x := 0) hA (fun v _ hv => by ext i; exact hv i rfl)
  exact ⟨B⟩

theorem extreme_iff (hA : Function.Surjective A) (hx : x ∈ lpFeasible A b) :
    x ∈ (lpFeasible A b).extremePoints ℝ ↔ ∃ B : LPBasis A, B.solve b = x := by
  have hc : Convex ℝ (lpFeasible A b) := by
    intro u hu v hv r t hr ht hrt
    obtain ⟨eu, pu⟩ := mem_lpFeasible_iff.mp hu
    obtain ⟨ev, pv⟩ := mem_lpFeasible_iff.mp hv
    refine mem_lpFeasible_iff.mpr ⟨?_, fun i => add_nonneg (mul_nonneg hr (pu i))
      (mul_nonneg ht (pv i))⟩
    rw [map_add, map_smul, map_smul, eu, ev, ← add_smul, hrt, one_smul]
  rw [hc.mem_extremePoints_iff_forall_add_sub]
  obtain ⟨ex, px⟩ := mem_lpFeasible_iff.mp hx
  constructor
  · intro he
    rw [← ex]
    apply extend hA
    intro v hv hz
    have hrows : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ x i + t * v i := by
      refine eventually_all.mpr fun i => ?_
      rcases (show 0 ≤ x i from px i).eq_or_lt with h | h
      · exact Eventually.of_forall fun t => by rw [hz i h.symm, mul_zero, add_zero, h]
      have ht : Continuous (fun t : ℝ => x i + t * v i) := by fun_prop
      exact (ht.tendsto 0).eventually_const_le (by simpa using h)
    obtain ⟨ε, hε, hs⟩ := Metric.eventually_nhds_iff.mp hrows
    obtain ⟨t, ht, hlt⟩ := exists_between hε
    have hp := hs (y := t) (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht])
    have hm := hs (y := -t) (by rwa [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht])
    apply (smul_eq_zero.mp (he.2 (t • v) _ _)).resolve_left ht.ne'
    · exact mem_lpFeasible_iff.mpr ⟨by rw [map_add, map_smul, hv, smul_zero, add_zero, ex], hp⟩
    · rw [sub_eq_add_neg, ← neg_smul]
      exact mem_lpFeasible_iff.mpr ⟨by rw [map_add, map_smul, hv, smul_zero, add_zero, ex], hm⟩
  · rintro ⟨B, h⟩
    refine ⟨hx, fun v hp hm => ?_⟩
    obtain ⟨ev, pv⟩ := mem_lpFeasible_iff.mp hp
    rw [map_add, ex, add_eq_left] at ev
    have hs : ∀ i, i ∉ B.basic → v i = 0 := by
      intro i hi
      have hz : x i = 0 := by rw [← h, B.support _ _ hi]
      have h₁ : 0 ≤ x i + v i := pv i
      have h₂ : 0 ≤ x i - v i := (mem_lpFeasible_iff.mp hm).2 i
      linarith
    rw [← B.leftInv v hs, ev, map_zero]

theorem extreme (B : LPBasis A) (hb : 0 ≤ B.solve b) :
    B.solve b ∈ (lpFeasible A b).extremePoints ℝ :=
  (extreme_iff (fun y => ⟨_, B.rightInv y⟩) (B.feasible hb)).mpr ⟨B, rfl⟩

variable [DecidableEq ι] (B : LPBasis A) {i j : ι}

theorem pivot_extreme (hb : 0 ≤ B.solve b) (hj : j ∉ B.basic) (hl : B.Leaves b j i) :
    (B.pivot hj hl.1).solve b ∈ (lpFeasible A b).extremePoints ℝ :=
  (B.pivot hj hl.1).extreme (B.pivot_feasible hb hj hl)

omit [FiniteDimensional ℝ Y] in
theorem pivot_ne_iff (hb : 0 ≤ B.solve b) (hj : j ∉ B.basic) (hi : B.direction j i < 0) :
    (B.pivot hj hi).solve b ≠ B.solve b ↔ 0 < B.solve b i := by
  constructor
  · intro h
    refine lt_of_le_of_ne (hb i) fun he => h ?_
    have hz : B.solve b i = 0 := he.symm
    rw [pivot_solve, hz, zero_div, zero_smul, add_zero]
  · intro hp he
    have hz := (B.pivot hj hi).support b i (fun h => h.2 rfl)
    rw [he] at hz
    exact hp.ne' hz

end Optimlib.LPBasis
