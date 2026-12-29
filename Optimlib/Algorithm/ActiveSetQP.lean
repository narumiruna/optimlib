/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.EqualityConstrainedNewton
public import Optimlib.Algorithm.WorkingSetRows
public import Optimlib.Problem.QuadraticProgram

/-!
# Active-set steps for quadratic programs

The working rows include all equalities and a subset of the tight inequalities.
Solve the tangent quadratic, then shorten the step at the first blocking row. A
zero direction calls for a multiplier test, not the blocking test. These are
single-step guarantees; other tight rows can prevent a positive step.
-/

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a : ι → E} {b : ι → ℝ} {d : κ → E} {e : κ → ℝ} {W : Finset ι}
  {Q : E →L[ℝ] E} {c x p : E}

/-- Keep the inequality indices so that equal rows still count separately. -/
def workingRows (a : ι → E) (d : κ → E) (W : Finset ι) : W ⊕ κ → E :=
  Sum.elim (fun i => a i) d

/-- A feasible point and an independent choice of tight rows. -/
structure WorkingSet (a : ι → E) (b : ι → ℝ) (d : κ → E) (e : κ → ℝ)
    (W : Finset ι) (x : E) : Prop where
  feasible : x ∈ qpFeasible a b d e
  tight : ∀ i ∈ W, ⟪a i, x⟫ = b i
  independent : LinearIndependent ℝ (workingRows a d W)

/-- Dropping inequalities preserves the working-set conditions. -/
theorem WorkingSet.subset (hW : WorkingSet a b d e W x) {V : Finset ι} (h : V ⊆ W) :
    WorkingSet a b d e V x := by
  refine ⟨hW.feasible, fun i hi => hW.tight i (h hi), ?_⟩
  let f : V → W := fun i => ⟨i, h i.property⟩
  have hf : Function.Injective f := fun _ _ he =>
    Subtype.ext (congrArg (fun j : W => j.val) he)
  have he : workingRows a d V = workingRows a d W ∘ Sum.map f id := by
    funext i
    cases i <;> rfl
  rw [he]
  exact hW.independent.comp _ (hf.sumMap Function.injective_id)

/-- Tangency means zero slope for each working inequality and every equality. -/
theorem workingRows_tangent_iff :
    rowMap (workingRows a d W) p = 0 ↔
      (∀ i ∈ W, ⟪a i, p⟫ = 0) ∧ ∀ j, ⟪d j, p⟫ = 0 := by
  simp only [PiLp.ext_iff, rowMap_apply, PiLp.zero_apply, Sum.forall, Subtype.forall,
    workingRows, Sum.elim_inl, Sum.elim_inr]

section Blocking

variable [Fintype ι]

/-- `none` provides the full-step cap even if no inequality has positive slope. -/
noncomputable def blockingStepLimit (a : ι → E) (b : ι → ℝ) (x p : E) :
    Option {i // 0 < ⟪a i, p⟫} → ℝ
  | none => 1
  | some i => (b i - ⟪a i, x⟫) / ⟪a i, p⟫

/-- The minimum of one and all ratios of slack to strictly positive slope. -/
noncomputable def blockingStep (a : ι → E) (b : ι → ℝ) (x p : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (blockingStepLimit a b x p)

/-- Along a ray from a feasible point the cap and the inequalities are the only bounds. -/
theorem le_blockingStep_iff (hx : ∀ i, ⟪a i, x⟫ ≤ b i) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ blockingStep a b x p ↔ t ≤ 1 ∧ ∀ i, ⟪a i, x + t • p⟫ ≤ b i := by
  rw [blockingStep, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, forall_true_left, Option.forall, blockingStepLimit, inner_add_right,
    real_inner_smul_right]
  refine and_congr_right fun _ => ⟨fun h i => ?_, fun h i => ?_⟩
  · rcases lt_or_ge 0 ⟪a i, p⟫ with hi | hi
    · exact le_sub_iff_add_le'.mp ((le_div_iff₀ hi).mp (h ⟨i, hi⟩))
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hi)).trans (hx i)
  · exact (le_div_iff₀ i.property).mpr (le_sub_iff_add_le'.mpr (h i))

private theorem exists_blocker (ht : blockingStep a b x p < 1) :
    ∃ i, 0 < ⟪a i, p⟫ ∧ ⟪a i, x + blockingStep a b x p • p⟫ = b i := by
  obtain ⟨_ | i, _, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (blockingStepLimit a b x p)
  · exact (ht.ne he).elim
  · change blockingStep a b x p = (b i - ⟪a i, x⟫) / ⟪a i, p⟫ at he
    refine ⟨i, i.property, ?_⟩
    rw [inner_add_right, real_inner_smul_right, he, div_mul_cancel₀ _ i.property.ne',
      add_sub_cancel]

end Blocking

variable [FiniteDimensional ℝ E] [Fintype κ] {w : EuclideanSpace ℝ (W ⊕ κ)}

/-- The primal direction `p` and working multipliers `w` solve the tangent KKT system. -/
abbrev WorkingStep (Q : E →L[ℝ] E) (c : E) (a : ι → E) (d : κ → E) (W : Finset ι)
    (x p : E) (w : EuclideanSpace ℝ (W ⊕ κ)) : Prop :=
  EqualityNewtonDirection (rowMap (workingRows a d W)) Q (Q x - c) p w

/-- Row independence and positive curvature give a unique direction and multipliers. -/
theorem WorkingSet.existsUnique_direction (hW : WorkingSet a b d e W x)
    (hQ : ∀ u, u ≠ 0 → 0 < ⟪Q u, u⟫) (c : E) :
    ∃! z : E × EuclideanSpace ℝ (W ⊕ κ), WorkingStep Q c a d W x z.1 z.2 :=
  existsUnique_equalityNewtonDirection (surjective_rowMap_iff.mpr hW.independent)
    (fun u _ => hQ u) _

/-- The direction is the unique minimizer of the quadratic on the working tangent space. -/
theorem WorkingStep.minimizers_model (hp : WorkingStep Q c a d W x p w)
    (hs : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫) (hQ : ∀ u, u ≠ 0 → 0 < ⟪Q u, u⟫) :
    minimizers (quadraticObjective Q (-(Q x - c))) {u | rowMap (workingRows a d W) u = 0} =
      {p} := by
  rw [← EqualityNewtonDirection.minimizers_model hp hs (fun u _ => hQ u)]
  congr 1
  funext u
  rw [quadraticObjective, inner_neg_left, sub_neg_eq_add, add_comm]

/-- Every positive fraction of a nonzero working direction strictly decreases the objective. -/
theorem WorkingStep.strict_decrease (hp : WorkingStep Q c a d W x p w)
    (hs : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫) (hQ : ∀ u, u ≠ 0 → 0 < ⟪Q u, u⟫)
    (hn : p ≠ 0) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    quadraticObjective Q c (x + t • p) < quadraticObjective Q c x := by
  have h := hp.inner_eq
  rw [inner_sub_left] at h
  have hpos := mul_pos (mul_pos ht.1 (show 0 < 2 - t by linarith [ht.2])) (hQ p hn)
  simp only [quadraticObjective, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [hs p x, real_inner_comm (Q x) p]
  linarith only [hpos, congrArg (t * ·) h]

/-- A row with nonzero slope on the working tangent space is independent of the old rows.
Prescribe the old coordinates first, then correct just the new one along `p`. -/
private theorem independent_insert_of_pos [DecidableEq ι]
    (h : LinearIndependent ℝ (workingRows a d W))
    (ht : rowMap (workingRows a d W) p = 0) {i : ι} (hi : 0 < ⟪a i, p⟫) :
    LinearIndependent ℝ (workingRows a d (insert i W)) := by
  rw [← surjective_rowMap_iff]
  intro y
  let f : W → ↥(insert i W) := fun j => ⟨j, Finset.mem_insert_of_mem j.property⟩
  let y' : EuclideanSpace ℝ (W ⊕ κ) := WithLp.toLp 2 fun k => y (Sum.map f id k)
  obtain ⟨u, hu⟩ := surjective_rowMap_iff.mpr h y'
  let t := (y (.inl ⟨i, Finset.mem_insert_self i W⟩) - ⟪a i, u⟫) / ⟪a i, p⟫
  have hfix (k : W ⊕ κ) : ⟪workingRows a d W k, u + t • p⟫ = y (Sum.map f id k) := by
    change rowMap (workingRows a d W) (u + t • p) k = _
    rw [map_add, map_smul, ht, smul_zero, add_zero, hu]
  refine ⟨u + t • p, PiLp.ext ?_⟩
  rintro (⟨j, hj⟩ | j)
  · rcases Finset.mem_insert.mp hj with rfl | hj'
    · change ⟪a j, u + t • p⟫ = _
      dsimp only [t]
      rw [inner_add_right, real_inner_smul_right, div_mul_cancel₀ _ hi.ne', add_sub_cancel]
    · exact hfix (.inl ⟨j, hj'⟩)
  · exact hfix (.inr j)

section FiniteRows

variable [Fintype ι]

/-- The blocking step is the largest feasible fraction in `[0,1]`, possibly zero. -/
theorem blockingStep_maximal (hW : WorkingSet a b d e W x) (hp : WorkingStep Q c a d W x p w) :
    IsGreatest {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ x + t • p ∈ qpFeasible a b d e}
      (blockingStep a b x p) := by
  obtain ⟨ha, hd⟩ := mem_qpFeasible_iff.mp hW.feasible
  have h0 : 0 ≤ blockingStep a b x p := (le_blockingStep_iff ha le_rfl).mpr
    ⟨zero_le_one, by simpa using ha⟩
  obtain ⟨h1, hb⟩ := (le_blockingStep_iff ha h0).mp le_rfl
  refine ⟨⟨⟨h0, h1⟩, mem_qpFeasible_iff.mpr ⟨hb, fun j => ?_⟩⟩, ?_⟩
  · rw [inner_add_right, real_inner_smul_right, (workingRows_tangent_iff.mp hp.tangent).2 j,
      mul_zero, add_zero, hd]
  · rintro t ⟨ht, hf⟩
    exact (le_blockingStep_iff ha ht.1).mpr ⟨ht.2, (mem_qpFeasible_iff.mp hf).1⟩

/-- A truncated step makes a new blocking row tight. It can be added even in a tie. -/
theorem WorkingSet.insert_blocker [DecidableEq ι] (hW : WorkingSet a b d e W x)
    (hp : WorkingStep Q c a d W x p w) (ht : blockingStep a b x p < 1) :
    ∃ i ∉ W, 0 < ⟪a i, p⟫ ∧
      WorkingSet a b d e (insert i W) (x + blockingStep a b x p • p) := by
  obtain ⟨i, hi, he⟩ := exists_blocker ht
  have hzero := (workingRows_tangent_iff.mp hp.tangent).1
  refine ⟨i, fun h => hi.ne' (hzero i h), hi, (blockingStep_maximal hW hp).1.2, ?_,
    independent_insert_of_pos hW.independent hp.tangent hi⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact he
  · rw [inner_add_right, real_inner_smul_right, hzero j hj, mul_zero, add_zero, hW.tight j hj]

end FiniteRows

/-! ## The multiplier test at a zero direction -/

variable [DecidableEq ι]

/-- Extend the working inequality multipliers by zero on all omitted rows. -/
noncomputable def workingMultiplier (W : Finset ι) (w : EuclideanSpace ℝ (W ⊕ κ)) (i : ι) : ℝ :=
  if hi : i ∈ W then w (.inl ⟨i, hi⟩) else 0

/-- A zero direction with nonnegative working inequality multipliers certifies optimality.
The equality multipliers are unrestricted and the Hessian need only be semidefinite. -/
theorem workingSet_zero_step [Fintype ι] (hW : WorkingSet a b d e W x)
    (hz : WorkingStep Q c a d W x 0 w) (hw : ∀ i : W, 0 ≤ w (.inl i))
    (hs : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫) (hQ : ∀ u, 0 ≤ ⟪Q u, u⟫) :
    QPCertificate Q c a b d e x (workingMultiplier W w) (fun j => w (.inr j)) ∧
      x ∈ minimizers (quadraticObjective Q c) (qpFeasible a b d e) := by
  have hsum : ∑ i : W, w (.inl i) • a i = ∑ i, workingMultiplier W w i • a i := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro i hi
      have hn : i ∉ W := fun h => hi ⟨⟨i, h⟩, rfl⟩
      simp [workingMultiplier, hn]
    · intro i
      simp [workingMultiplier, i.property]
  have hc : QPCertificate Q c a b d e x (workingMultiplier W w) (fun j => w (.inr j)) := by
    refine ⟨hW.feasible, ?_, ?_, ?_⟩
    · intro i
      unfold workingMultiplier
      split
      · exact hw _
      · exact le_rfl
    · intro i
      by_cases hi : i ∈ W
      · rw [hW.tight i hi, sub_self, mul_zero]
      · simp [workingMultiplier, hi]
    · have h := hz.stationarity
      rw [map_zero, zero_add, adjoint_rowMap_apply, Fintype.sum_sum_type] at h
      rw [← hsum, add_assoc, add_comm, ← eq_neg_iff_add_eq_zero]
      exact h
  exact ⟨hc, hc.mem_minimizers hs hQ⟩

/-- Delete a row with negative multiplier and solve the reduced system. The new direction
is nonzero and points strictly inside this row, but another tight row can still block it. -/
theorem workingSet_drop_negative (hW : WorkingSet a b d e W x)
    (hz : WorkingStep Q c a d W x 0 w) (hQ : ∀ u, u ≠ 0 → 0 < ⟪Q u, u⟫)
    (i : W) (hi : w (.inl i) < 0) :
    ∃! z : E × EuclideanSpace ℝ (↥(W.erase i.val) ⊕ κ),
      WorkingStep Q c a d (W.erase i.val) x z.1 z.2 ∧ z.1 ≠ 0 ∧ ⟪a i, z.1⟫ < 0 := by
  have hV := hW.subset (Finset.erase_subset i.val W)
  obtain ⟨⟨p, v⟩, hp, huq⟩ := hV.existsUnique_direction hQ c
  change WorkingStep Q c a d (W.erase i.val) x p v at hp
  -- On the reduced tangent space, only the deleted row contributes to old stationarity.
  have pairing {u : E} (hu : rowMap (workingRows a d (W.erase i.val)) u = 0) :
      w (.inl i) * ⟪a i, u⟫ = ⟪Q p, u⟫ := by
    have h := hz.stationarity
    rw [map_zero, zero_add] at h
    have he : ⟪w, rowMap (workingRows a d W) u⟫ = ⟪Q p, u⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, h, inner_neg_left,
        hp.inner_eq_of_tangent hu, neg_neg]
    obtain ⟨ha, hd⟩ := workingRows_tangent_iff.mp hu
    rw [← he, PiLp.inner_apply, Finset.sum_eq_single_of_mem (Sum.inl i) (Finset.mem_univ _)]
    · exact (Real.inner_apply _ _).symm
    · rintro (j | j) _ hj
      · have hne : j.val ≠ i.val := fun h => hj (congrArg Sum.inl (Subtype.ext h))
        change ⟪w (.inl j), ⟪a j, u⟫⟫ = 0
        rw [ha j (Finset.mem_erase.mpr ⟨hne, j.property⟩), inner_zero_right]
      · change ⟪w (.inr j), ⟪d j, u⟫⟫ = 0
        rw [hd j, inner_zero_right]
  -- Independence gives a test direction of unit slope on the deleted row alone.
  let y : EuclideanSpace ℝ (W ⊕ κ) :=
    WithLp.toLp 2 (Sum.elim (fun j : W => if j.val = i.val then 1 else 0) 0)
  obtain ⟨u, hu⟩ := surjective_rowMap_iff.mpr hW.independent y
  have ha (j : W) : ⟪a j, u⟫ = if j.val = i.val then 1 else 0 :=
    PiLp.ext_iff.mp hu (.inl j)
  have ht : rowMap (workingRows a d (W.erase i.val)) u = 0 := by
    refine workingRows_tangent_iff.mpr ⟨fun j hj => ?_, fun j => PiLp.ext_iff.mp hu (.inr j)⟩
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hj
    exact (ha ⟨j, hm⟩).trans (ite_eq_right hne)
  have hn : p ≠ 0 := by
    intro h
    have he := pairing ht
    rw [ha i, ite_eq_left rfl, mul_one, h, map_zero, inner_zero_left] at he
    exact hi.ne he
  have hpos : 0 < w (.inl i) * ⟪a i, p⟫ := by
    rw [pairing hp.tangent]
    exact hQ p hn
  exact ⟨(p, v), ⟨hp, hn, neg_of_mul_pos_right hpos hi.le⟩, fun z hz => huq z hz.1⟩

end Optimlib
