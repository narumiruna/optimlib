module

public import Optimlib.Cone.PositiveSemidefinite.Feasibility
public import Optimlib.Cone.PositiveSemidefinite.TraceMin
import Optimlib.Convex.DualNorm
import Mathlib.Topology.Sion

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace Optimlib

private theorem exists_minimizer_positivePart
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Set U} {Y Z : Set V} {p : V → ℝ} {q : U → ℝ} {m : ℝ}
    (f : U → V → ℝ) (cX : Convex ℝ X) (kX : IsCompact X)
    (cY : Convex ℝ Y) (kY : IsCompact Y) (h0 : 0 ∈ Y) (hZ : Z ⊆ Y)
    (hrad : ∀ y ∈ Y, y ≠ 0 → ∃ r : ℝ, 1 ≤ r ∧ r • y ∈ Z)
    (hc : Continuous (Function.uncurry f))
    (hconv : ∀ y, ConvexOn ℝ X (fun x => f x y))
    (hconc : ∀ x, ConcaveOn ℝ Y (f x))
    (hsmul : ∀ x (r : ℝ) y, f x (r • y) = r * f x y)
    (hmin : ∀ y, IsLeast ((fun x => f x y) '' X) (p y))
    (hmax : ∀ x, IsGreatest (f x '' Y) (q x))
    (hm : IsGreatest (p '' Z) m) : ∃ x ∈ X, q x = max m 0 := by
  obtain ⟨x, hx, y, hy, h⟩ := Sion.exists_isSaddlePointOn (f := f)
    (image_nonempty.mp (hmin 0).nonempty) cX kX
    (fun z _ => (hc.uncurry_right z).continuousOn.lowerSemicontinuousOn)
    (fun z _ => (hconv z).quasiconvexOn) cY ⟨0, h0⟩ kY
    (fun w _ => (hc.uncurry_left w).continuousOn.upperSemicontinuousOn)
    (fun w _ => (hconc w).quasiconcaveOn)
  have hz (w : U) : f w 0 = 0 := by simpa using hsmul w 0 0
  have hn : 0 ≤ q x := (hz x).ge.trans ((hmax x).2 ⟨0, h0, rfl⟩)
  refine ⟨x, hx, le_antisymm ?_ (max_le ?_ hn)⟩
  · obtain ⟨v, hv, he⟩ := (hmax x).1
    by_cases hy0 : y = 0
    · subst y
      exact he.ge.trans ((h x hx v hv).trans ((hz x).le.trans (le_max_right _ _)))
    obtain ⟨r, hr, hrz⟩ := hrad y hy hy0
    obtain ⟨w, hw, hw'⟩ := (hmin (r • y)).1
    calc
      q x ≤ r * q x := le_mul_of_one_le_left hn hr
      _ ≤ r * f w y := mul_le_mul_of_nonneg_left (he.ge.trans (h w hw v hv))
        (zero_le_one.trans hr)
      _ = p (r • y) := (hsmul w r y).symm.trans hw'
      _ ≤ max m 0 := (hm.2 ⟨_, hrz, rfl⟩).trans (le_max_left _ _)
  · obtain ⟨z, hz', rfl⟩ := hm.1
    exact ((hmin z).2 ⟨x, hx, rfl⟩).trans ((hmax x).2 ⟨z, hZ hz', rfl⟩)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]

local notation "S" => SymmetricMatrix ι
local notation "E" => EuclideanSpace ℝ κ

private def marginBox (κ : Type*) [Fintype κ] : Set (EuclideanSpace ℝ κ) :=
  {x | ‖x.ofLp‖ ≤ 1}

private theorem convex_marginBox (κ : Type*) [Fintype κ] : Convex ℝ (marginBox κ) := by
  simpa only [mem_univ, true_and] using!
    (VectorNorm.linfty κ).toSeminorm.convexOn.convex_le 1

private theorem isCompact_marginBox (κ : Type*) [Fintype κ] : IsCompact (marginBox κ) :=
  (VectorNorm.linfty κ).isCompact_unitBall

private theorem isGreatest_marginBox (v : E) :
    IsGreatest ((fun x => ⟪v, x⟫) '' marginBox κ) (∑ i, |v i|) := by
  change IsGreatest _ (VectorNorm.l1 κ v)
  rw [← dualNorm_linfty]
  obtain ⟨x, hx, he⟩ := exists_inner_eq_dualNorm (VectorNorm.linfty κ) v
  refine ⟨⟨x, hx, he⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (dualNorm_le_iff _).mp le_rfl y hy

private theorem isGreatest_dualBox (a : ℝ) (v : E) :
    IsGreatest ((fun p : ℝ × E => p.1 * a + ⟪v, p.2⟫) '' (Icc 0 1 ×ˢ marginBox κ))
      (max a 0 + ∑ i, |v i|) := by
  obtain ⟨x, hx, he⟩ := (isGreatest_marginBox v).1
  constructor
  · rcases le_total a 0 with ha | ha
    · exact ⟨(0, x), ⟨left_mem_Icc.mpr zero_le_one, hx⟩, by simp [he, max_eq_right ha]⟩
    · exact ⟨(1, x), ⟨right_mem_Icc.mpr zero_le_one, hx⟩, by simp [he, max_eq_left ha]⟩
  · rintro _ ⟨⟨t, y⟩, ⟨⟨ht, ht'⟩, hy⟩, rfl⟩
    exact add_le_add ((mul_le_mul_of_nonneg_left (le_max_left a 0) ht).trans
      (mul_le_of_le_one_left (le_max_right _ _) ht')) ((isGreatest_marginBox v).2 ⟨y, hy, rfl⟩)

private theorem dualSphere_subset_box :
    {p : ℝ × E | 0 ≤ p.1 ∧ ‖(p.1, p.2.ofLp)‖ = 1} ⊆ Icc 0 1 ×ˢ marginBox κ := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have hn : max ‖t‖ ‖x.ofLp‖ ≤ 1 := hx.le
  exact ⟨⟨ht, (le_abs_self t).trans (max_le_iff.mp hn).1⟩, (max_le_iff.mp hn).2⟩

private theorem dualBox_radial (p : ℝ × E) (hp : p ∈ Icc 0 1 ×ˢ marginBox κ) (hp0 : p ≠ 0) :
    ∃ r : ℝ, 1 ≤ r ∧ r • p ∈ {q : ℝ × E | 0 ≤ q.1 ∧ ‖(q.1, q.2.ofLp)‖ = 1} := by
  rcases p with ⟨t, x⟩
  obtain ⟨⟨ht, ht'⟩, hx⟩ := hp
  have hn : (t, x.ofLp) ≠ 0 := by simpa using hp0
  have hb : ‖(t, x.ofLp)‖ ≤ 1 := by
    rw [Prod.norm_def, Real.norm_of_nonneg ht]
    exact max_le ht' hx
  exact ⟨_, (one_le_inv₀ (norm_pos_iff.mpr hn)).mpr hb,
    mul_nonneg (by positivity) ht, norm_smul_inv_norm (𝕜 := ℝ) hn⟩

section Primal

private def primalSlice (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (SymmetricMatrix ι × ℝ) :=
  {p | p.1.toMatrix.PosSemidef ∧ 0 ≤ p.2 ∧ ⟪(1 : SymmetricMatrix ι), p.1⟫ + p.2 = 1}

omit [Nonempty ι] in
private theorem convex_primalSlice : Convex ℝ (primalSlice ι) := by
  rintro p ⟨hp, hu, ht⟩ q ⟨hq, hv, hs⟩ a b ha hb hab
  refine ⟨convex_positiveSemidefiniteCone ι hp hq ha hb hab,
    add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv), ?_⟩
  rw [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_fst, Prod.smul_snd, Prod.smul_snd,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, smul_eq_mul, smul_eq_mul,
    add_add_add_comm, ← mul_add, ← mul_add, ht, hs, mul_one, mul_one, hab]

omit [Nonempty ι] in
private theorem isCompact_primalSlice : IsCompact (primalSlice ι) := by
  apply (isCompact_closedBall (0 : S × ℝ) 1).of_isClosed_subset
  · exact ((isClosed_positiveSemidefiniteCone ι).preimage continuous_fst).and
      ((isClosed_le continuous_const continuous_snd).and (isClosed_eq (by fun_prop) continuous_const))
  · rintro p ⟨hp, hu, ht⟩
    have hn := p.1.norm_le_inner_one_of_posSemidef hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_of_nonneg hu]
    exact max_le (by linarith) (by linarith [norm_nonneg p.1])

private theorem isLeast_primalSlice (A : S →L[ℝ] E) (b x : E) :
    IsLeast ((fun p : S × ℝ => ⟪A p.1 - p.2 • b, x⟫) '' primalSlice ι)
      (min (A.adjoint x).minEigenvalue (-⟪b, x⟫)) := by
  have he (Y : S) (u : ℝ) : ⟪A Y - u • b, x⟫ = ⟪A.adjoint x, Y⟫ + u * (-⟪b, x⟫) := by
    rw [inner_sub_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      real_inner_comm x (A Y), mul_neg, sub_eq_add_neg]
  constructor
  · rcases le_total (A.adjoint x).minEigenvalue (-⟪b, x⟫) with h | h
    · obtain ⟨Y, hp, ht, _, hY⟩ := (A.adjoint x).exists_trace_minimizer
      refine ⟨(Y, 0), ⟨hp, le_rfl, by simpa using ht⟩, ?_⟩
      simp only [he, hY, zero_mul, add_zero, min_eq_left h]
    · refine ⟨(0, 1), ⟨Matrix.PosSemidef.zero, zero_le_one, by simp⟩, ?_⟩
      simp [min_eq_right h]
  · rintro _ ⟨⟨Y, u⟩, ⟨hp, hu, ht⟩, rfl⟩
    have hn := (norm_nonneg Y).trans (Y.norm_le_inner_one_of_posSemidef hp)
    let m := min (A.adjoint x).minEigenvalue (-⟪b, x⟫)
    calc
      m = m * ⟪(1 : S), Y⟫ + u * m := by rw [mul_comm u, ← mul_add, ht, mul_one]
      _ ≤ ⟪A.adjoint x, Y⟫ + u * (-⟪b, x⟫) := add_le_add
        ((mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans
          ((A.adjoint x).minEigenvalue_mul_trace_le_inner Y hp))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hu)
      _ = _ := (he Y u).symm

/-- Tang and Lim (2026), arXiv:2612.27844, equation (83). -/
theorem exists_sdpPrimalMargin_minimizer (A : S →L[ℝ] E) (b : E) :
    ∃ (Y : S) (u : ℝ), Y.toMatrix.PosSemidef ∧ 0 ≤ u ∧ ⟪(1 : S), Y⟫ + u = 1 ∧
      ∑ i, |A Y i - u * b i| = max (sdpPrimalMargin A b) 0 := by
  cases isEmpty_or_nonempty κ with
  | inl h =>
    have hs : {x : E | ‖x.ofLp‖ = 1} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x
      rw [Subsingleton.elim x 0]
      simp
    exact ⟨0, 1, Matrix.PosSemidef.zero, zero_le_one, by simp, by simp [sdpPrimalMargin, hs]⟩
  | inr h =>
    suffices ∃ p ∈ primalSlice ι, (∑ i, |(A p.1 - p.2 • b) i|) = max (sdpPrimalMargin A b) 0 by
      obtain ⟨p, ⟨hp, hu, ht⟩, he⟩ := this
      exact ⟨p.1, p.2, hp, hu, ht, he⟩
    refine exists_minimizer_positivePart (Z := {x : E | ‖x.ofLp‖ = 1})
      (fun p x => ⟪A p.1 - p.2 • b, x⟫)
      convex_primalSlice isCompact_primalSlice (convex_marginBox κ) (isCompact_marginBox κ)
      (by simp [marginBox]) (fun _ hx => hx.le) ?_ (by unfold Function.uncurry; fun_prop)
      ?_ ?_ (fun _ _ _ => real_inner_smul_right ..) (isLeast_primalSlice A b)
      (fun p => isGreatest_marginBox (A p.1 - p.2 • b)) (isGreatest_sdpPrimalMargin A b)
    · intro x hx hx0
      have hn := (WithLp.ofLp_eq_zero 2).not.mpr hx0
      exact ⟨_, (one_le_inv₀ (norm_pos_iff.mpr hn)).mpr hx, norm_smul_inv_norm (𝕜 := ℝ) hn⟩
    · intro x
      refine ⟨convex_primalSlice, fun p _ q _ a b _ _ _ => le_of_eq ?_⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul,
        inner_sub_left, inner_add_left, real_inner_smul_left, smul_eq_mul]
      ring
    · intro p
      refine ⟨convex_marginBox κ, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
      simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]

end Primal

section Dual

private def dualSlice (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (SymmetricMatrix ι) :=
  {Y | Y.toMatrix.PosSemidef ∧ ⟪(1 : SymmetricMatrix ι), Y⟫ = 1}

omit [Nonempty ι] in
private theorem convex_dualSlice : Convex ℝ (dualSlice ι) := by
  rintro Y ⟨hY, ht⟩ Z ⟨hZ, hs⟩ a b ha hb hab
  refine ⟨convex_positiveSemidefiniteCone ι hY hZ ha hb hab, ?_⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ht, hs, mul_one, mul_one, hab]

omit [Nonempty ι] in
private theorem isCompact_dualSlice : IsCompact (dualSlice ι) := by
  apply (isCompact_closedBall (0 : S) 1).of_isClosed_subset
  · exact (isClosed_positiveSemidefiniteCone ι).and (isClosed_eq (by fun_prop) continuous_const)
  · rintro Y ⟨hY, ht⟩
    exact mem_closedBall_zero_iff.mpr ((Y.norm_le_inner_one_of_posSemidef hY).trans_eq ht)

private theorem isLeast_dualSlice (A : S →L[ℝ] E) (c : S) (p : ℝ × E) :
    IsLeast ((fun Y => p.1 * ⟪c, Y⟫ + ⟪A Y, p.2⟫) '' dualSlice ι)
      (p.1 • c + A.adjoint p.2).minEigenvalue := by
  let X := p.1 • c + A.adjoint p.2
  have he (Y : S) : p.1 * ⟪c, Y⟫ + ⟪A Y, p.2⟫ = ⟪X, Y⟫ := by
    unfold X
    rw [inner_add_left, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, real_inner_comm p.2 (A Y)]
  constructor
  · obtain ⟨Y, hY, ht, _, h⟩ := X.exists_trace_minimizer
    exact ⟨Y, ⟨hY, ht⟩, (he Y).trans h⟩
  · rintro _ ⟨Y, ⟨hY, ht⟩, rfl⟩
    simpa only [ht, mul_one, he] using X.minEigenvalue_mul_trace_le_inner Y hY

/-- Tang and Lim (2026), arXiv:2612.27844, equation (139). -/
theorem exists_sdpDualMargin_minimizer (A : S →L[ℝ] E) (c : S) :
    ∃ Y : S, Y.toMatrix.PosSemidef ∧ ⟪(1 : S), Y⟫ = 1 ∧
      max ⟪c, Y⟫ 0 + ∑ i, |A Y i| = max (sdpDualMargin A c) 0 := by
  suffices ∃ Y ∈ dualSlice ι, max ⟪c, Y⟫ 0 + ∑ i, |A Y i| = max (sdpDualMargin A c) 0 by
    obtain ⟨Y, ⟨hY, ht⟩, he⟩ := this
    exact ⟨Y, hY, ht, he⟩
  refine exists_minimizer_positivePart (fun Y p => p.1 * ⟪c, Y⟫ + ⟪A Y, p.2⟫)
    convex_dualSlice isCompact_dualSlice ((convex_Icc 0 1).prod (convex_marginBox κ))
    (isCompact_Icc.prod (isCompact_marginBox κ)) (by simp [marginBox]) dualSphere_subset_box
    dualBox_radial (by unfold Function.uncurry; fun_prop) ?_ ?_ ?_ (isLeast_dualSlice A c)
    (fun Y => isGreatest_dualBox ⟪c, Y⟫ (A Y)) (isGreatest_sdpDualMargin A c)
  · intro p
    refine ⟨convex_dualSlice, fun Y _ Z _ a b _ _ _ => le_of_eq ?_⟩
    simp only [map_add, map_smul, inner_add_right, inner_add_left, real_inner_smul_left,
      real_inner_smul_right, smul_eq_mul]
    ring
  · intro Y
    refine ⟨(convex_Icc 0 1).prod (convex_marginBox κ), fun p _ q _ a b _ _ _ => le_of_eq ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, inner_add_right,
      real_inner_smul_right, smul_eq_mul]
    ring
  · intro Y r p
    rw [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul, mul_assoc, mul_add]

end Dual

end Optimlib
