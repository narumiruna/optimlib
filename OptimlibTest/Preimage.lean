/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

private theorem preimage_singleton_clarke :
    ((⊥ : Submodule ℝ ℝ) : Set ℝ) = clarkeTangentConeAt {0} 0 := by
  ext d
  rw [SetLike.mem_coe, Submodule.mem_bot]
  constructor
  · rintro rfl
    simpa using sub_mem_clarkeTangentConeAt_of_convex (convex_singleton (0 : ℝ))
      (Set.mem_singleton_self (0 : ℝ)) (Set.mem_singleton_self (0 : ℝ))
  · intro hd
    have hn : d ∈ clarkeNormalConeAt {0} 0 :=
      (mem_clarkeNormalConeAt_iff_of_convex (convex_singleton _)).mpr ⟨rfl, by simp⟩
    exact real_inner_self_nonpos.mp (hn.2 d hd)

/-- On the parabola `y = x²`, minimizing `y` gives multiplier `-1` for `y - x² = 0`.
The horizontal unit vector is critical and the Lagrangian curvature there is two. -/
theorem preimage_parabola_min :
    let f := WithLp.sndL 2 ℝ ℝ ℝ
    let F := fun z : WithLp 2 (ℝ × ℝ) => z.snd - z.fst ^ 2
    let d := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
    normalMultiplierSet f (fderiv ℝ F 0) 0 (regularNormalConeAt {0} 0) = {-1} ∧
      d ∈ preimageCriticalCone f F {0} 0 ∧
      supportFunction (secondOrderTangentSet {0} 0 0) (-1 : ℝ) ≤
        (directionalSecond (preimageLagrangian f F (-1)) 0 d : EReal) ∧
      directionalSecond (preimageLagrangian f F (-1)) 0 d = 2 := by
  intro f F d
  let g := WithLp.fstL 2 ℝ ℝ ℝ
  have hf : ContDiffAt ℝ 2 f 0 := f.contDiff.contDiffAt
  have hF : ContDiffAt ℝ 2 F 0 := hf.sub (g.contDiff.contDiffAt.pow 2)
  have h₀ : F 0 = 0 := by simp [F]
  have hD : fderiv ℝ F 0 = f := by
    simpa using! (f.hasFDerivAt.sub ((g.hasFDerivAt (x := 0)).pow 2)).fderiv
  have hmin : IsMinOn f (F ⁻¹' {0}) 0 := by
    intro z hz
    change f z - g z ^ 2 = 0 at hz
    change f 0 ≤ f z
    rw [map_zero, sub_eq_zero.mp hz]
    exact sq_nonneg _
  have hnd (z : ℝ) : ∃ p, ∃ l ∈ (⊥ : Submodule ℝ ℝ), z = fderiv ℝ F 0 p + l :=
    ⟨WithLp.toLp 2 (0, z), 0, Submodule.zero_mem _, by rw [hD, add_zero]; rfl⟩
  obtain ⟨w, hr, _, _, hb⟩ := secondOrder_preimage isClosed_singleton h₀ hf hF
    hmin.isLocalMinOn ⊥ (by rw [h₀]; exact preimage_singleton_clarke) hnd
    (by simp)
  have hw : w = -1 := by
    have hs := (Set.eq_singleton_iff_unique_mem.mp hr).1.2 (WithLp.toLp 2 (0, 1))
    rw [hD, f.hasFDerivAt.fderiv, Real.inner_apply] at hs
    change 1 + w * 1 = 0 at hs
    linarith
  subst w
  have hd : d ∈ preimageCriticalCone f F {0} 0 := by
    refine ⟨?_, ?_⟩
    · rw [f.hasFDerivAt.fderiv]
      exact le_rfl
    · rw [hD, h₀]
      exact clarkeTangentConeAt_subset_posTangentConeAt _ _
        (preimage_singleton_clarke.subset (Submodule.zero_mem _))
  rw [h₀] at hr
  refine ⟨hr, hd, ?_, ?_⟩
  · simpa only [h₀, hD, show f d = 0 from rfl] using hb d hd
  · rw [directionalSecond_preimageLagrangian hf hF, ← iteratedDeriv_two_line hf,
      ← iteratedDeriv_two_line hF, Real.inner_apply]
    simp [F, f, d]

/-- For `min x` subject to `x² = 0`, the only feasible point is a minimum.
The range condition fails, and even the Clarke multiplier set is empty. -/
theorem preimage_square_no_multiplier :
    let F := fun x : ℝ => x ^ 2
    IsLocalMinOn id (F ⁻¹' {0}) 0 ∧
      ¬ (∀ z : ℝ, ∃ d : ℝ, ∃ l ∈ clarkeTangentConeAt {0} (F 0),
        z = fderiv ℝ F 0 d + l) ∧
      normalMultiplierSet id (fderiv ℝ F 0) 0 (clarkeNormalConeAt {0} (F 0)) = ∅ := by
  intro F
  have hD : fderiv ℝ F 0 = 0 := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).pow 2).fderiv
  refine ⟨IsMinOn.isLocalMinOn ?_, ?_, ?_⟩
  · intro z hz
    change z ^ 2 = 0 at hz
    exact le_of_eq (sq_eq_zero_iff.mp hz).symm
  · intro hnd
    obtain ⟨d, l, hl, he⟩ := hnd 1
    rw [show F 0 = 0 by simp [F], ← preimage_singleton_clarke, SetLike.mem_coe,
      Submodule.mem_bot] at hl
    simp [hD, hl] at he
  · apply Set.eq_empty_of_forall_notMem
    intro w hw
    simpa [hD, fderiv_id] using hw.2 1

end Optimlib.Examples

#print axioms Optimlib.preimageCriticalCone
#print axioms Optimlib.preimageLagrangian
#print axioms Optimlib.directionalSecond_preimageLagrangian
#print axioms Optimlib.secondOrder_preimage
#print axioms Optimlib.Examples.preimage_parabola_min
#print axioms Optimlib.Examples.preimage_square_no_multiplier
