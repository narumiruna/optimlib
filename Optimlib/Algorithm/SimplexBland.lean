module

public import Optimlib.Algorithm.Simplex

@[expose] public section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Relation
namespace Optimlib.LPBasis

variable {ι : Type*} [Fintype ι] {Y : Type*} [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {A : EuclideanSpace ℝ ι →L[ℝ] Y} {B C D : LPBasis A} {b : Y} {c : EuclideanSpace ℝ ι}

instance : Finite (LPBasis A) := by
  apply Finite.of_injective basic
  rintro ⟨s, f, hf, sf, lf⟩ ⟨t, g, hg, sg, lg⟩ (h : s = t)
  subst t
  have he : f = g := by
    apply ContinuousLinearMap.ext
    intro y
    simpa only [hg] using lf (g y) (sg y)
  subst g
  rfl

theorem nondegenerate_termination [DecidableEq ι] (b : Y) (c : EuclideanSpace ℝ ι)
    (hn : ∀ B : LPBasis A, 0 ≤ B.solve b → ∀ i ∈ B.basic, 0 < B.solve b i) :
    WellFounded (fun C B : LPBasis A => 0 ≤ B.solve b ∧
      ∃ j i, ∃ hc : B.reducedCost c j < 0, ∃ hl : B.Leaves b j i,
        C = B.pivot (B.entering hc) hl.1) := by
  let T := fun C B : LPBasis A => ⟪c, C.solve b⟫ < ⟪c, B.solve b⟫
  let : IsTrans _ T := ⟨fun _ _ _ p q => lt_trans p q⟩
  let : Std.Irrefl T := ⟨fun _ => lt_irrefl _⟩
  refine Subrelation.wf ?_ (Finite.wellFounded_of_trans_of_irrefl T)
  rintro C B ⟨hb, j, i, hc, hl, rfl⟩
  have hi : i ∈ B.basic := by
    by_contra h
    have he := hl.1
    rw [direction_outside _ h] at he
    split at he <;> linarith
  unfold T
  rw [pivot_cost]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (div_pos (hn B hb i hi) (neg_pos.mpr hl.1)) hc)

variable [LinearOrder ι] {j i : ι}

structure Rule (b : Y) (c : EuclideanSpace ℝ ι) (B : LPBasis A) (j i : ι) : Prop where
  feasible : 0 ≤ B.solve b
  neg : B.reducedCost c j < 0
  first : ∀ k, B.reducedCost c k < 0 → j ≤ k
  leaves : B.Leaves b j i
  tie : ∀ k, B.Leaves b j k → i ≤ k

noncomputable def Rule.next (h : Rule b c B j i) := B.pivot (B.entering h.neg) h.leaves.1

def Bland (b : Y) (c : EuclideanSpace ℝ ι) (B C : LPBasis A) : Prop :=
  ∃ j i, ∃ h : Rule b c B j i, C = h.next

theorem Rule.out (h : Rule b c B j i) : i ∈ B.basic := by
  by_contra hi
  have hn := h.leaves.1
  rw [direction_outside _ hi] at hn
  split at hn <;> linarith

theorem Rule.move (h : Rule b c B j i) :
    0 ≤ h.next.solve b ∧ ⟪c, h.next.solve b⟫ ≤ ⟪c, B.solve b⟫ ∧
    (⟪c, B.solve b⟫ ≤ ⟪c, h.next.solve b⟫ → h.next.solve b = B.solve b) := by
  have ht := div_nonneg (show 0 ≤ B.solve b i from h.feasible i) (neg_nonneg.mpr h.leaves.1.le)
  refine ⟨B.pivot_feasible h.feasible _ h.leaves, ?_⟩
  unfold next
  rw [pivot_cost]
  refine ⟨add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht h.neg.le), fun he => ?_⟩
  rcases ht.eq_or_lt with hz | hp
  · rw [pivot_solve, ← hz, zero_smul, add_zero]
  · exact False.elim (he.not_gt (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hp h.neg)))

private theorem path (h : ReflTransGen (Bland b c) B C) :
    ⟪c, C.solve b⟫ ≤ ⟪c, B.solve b⟫ ∧
    (⟪c, B.solve b⟫ ≤ ⟪c, C.solve b⟫ → C.solve b = B.solve b) := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ => rfl⟩
  | tail _ e ih =>
    obtain ⟨j, i, r, rfl⟩ := e
    exact ⟨r.move.2.1.trans ih.1, fun h => (r.move.2.2 (ih.1.trans h)).trans
      (ih.2 (h.trans r.move.2.1))⟩

private theorem cross (r : Rule b c B j i) {k : ι}
    (s : Rule b c C i k) (he : B.solve b = C.solve b)
    (hj : j ≤ i) (hm : ∀ l ∈ B.basic, l ∉ C.basic → l ≤ i) : False := by
  have hn : ⟪C.reducedCost c, B.direction j⟫ < 0 := by
    rw [reducedCost, inner_sub_left, A.adjoint_inner_left, map_direction, inner_zero_right,
      sub_zero, cost_direction]
    exact r.neg
  apply hn.not_ge
  rw [PiLp.inner_apply]
  apply Finset.sum_nonneg
  intro l _
  rw [Real.inner_apply, mul_comm]
  by_cases hl : l ∈ C.basic
  · have hz : C.direction l = 0 := sub_eq_zero.mpr (C.leftInv _ fun m h => by
      simp [show m ≠ l from fun e => h (e ▸ hl)]).symm
    rw [← C.cost_direction, hz, inner_zero_right, mul_zero]
  by_cases ho : l ∈ B.basic
  · rcases (hm l ho hl).eq_or_lt with h | h
    · subst l
      exact mul_nonneg_of_nonpos_of_nonpos r.leaves.1.le s.neg.le
    have hz : B.solve b l = 0 := by rw [he, C.support _ _ hl]
    have hd : 0 ≤ B.direction j l := by
      by_contra! hd
      apply h.not_ge
      apply r.tie l
      refine ⟨hd, fun m hm' => ?_⟩
      rw [hz, zero_div]
      exact div_nonneg (r.feasible m) (neg_nonneg.mpr hm'.le)
    exact mul_nonneg hd (le_of_not_gt fun hneg => h.not_ge (s.first l hneg))
  rw [B.direction_outside ho]
  split
  · next heq =>
      subst l
      have hji : j < i := lt_of_le_of_ne hj fun e => B.entering r.neg (e.symm ▸ r.out)
      exact mul_nonneg zero_le_one (le_of_not_gt fun hn' => hji.not_ge (s.first j hn'))
  · simp

private theorem cut {P : LPBasis A → Prop} (h : ReflTransGen (Bland b c) B C)
    (hp : P B) (hn : ¬ P C) : ∃ D E, ReflTransGen (Bland b c) B D ∧ Bland b c D E ∧
      ReflTransGen (Bland b c) E C ∧ P D ∧ ¬ P E := by
  induction h with
  | refl => contradiction
  | @tail D E p e ih =>
    by_cases hd : P D
    · exact ⟨D, E, p, e, .refl, hd, hn⟩
    obtain ⟨F, G, a, f, g, u, v⟩ := ih hd
    exact ⟨F, G, a, f, g.tail e, u, v⟩

theorem no_cycle (B : LPBasis A) (b : Y) (c : EuclideanSpace ℝ ι) :
    ¬ TransGen (Bland b c) B B := by
  intro loop
  let R := ReflTransGen (Bland (A := A) b c)
  let S := fun D => R B D ∧ R D B
  let F := {l | ∃ D E, S D ∧ S E ∧ l ∈ D.basic ∧ l ∉ E.basic}
  have hn : F.Nonempty := by
    obtain ⟨E, ⟨j, i, r, rfl⟩, p⟩ := TransGen.head'_iff.mp loop
    exact ⟨i, B, r.next, ⟨.refl, .refl⟩, ⟨.single ⟨j, i, r, rfl⟩, p⟩, r.out, fun h => h.2 rfl⟩
  obtain ⟨i, ⟨U, V, hu, hv, u, v⟩, hm⟩ := F.exists_max_image id (Set.toFinite _) hn
  obtain ⟨D, E, a, ⟨j, l, r, rfl⟩, z, hD, hE⟩ := cut (P := fun W => i ∈ W.basic)
    (hu.2.trans hv.1) u v
  have hil : i = l := by
    by_contra h
    exact hE ⟨Set.mem_insert_of_mem _ hD, h⟩
  subst l
  obtain ⟨C, G, a', ⟨m, k, s, rfl⟩, z', hC, hG⟩ := cut (P := fun W => i ∉ W.basic)
    (hv.2.trans hu.1) v (not_not.mpr u)
  have him : i = m := (Set.mem_insert_iff.mp (not_not.mp hG).1).resolve_right hC
  subst m
  have ed : R D r.next := .single ⟨j, i, r, rfl⟩
  have ec : R C s.next := .single ⟨i, k, s, rfl⟩
  have sd : S D := ⟨hu.1.trans a, ed.trans (z.trans hv.2)⟩
  have sc : S C := ⟨hv.1.trans a', ec.trans (z'.trans hu.2)⟩
  have hj : j ≠ i := fun e => D.entering r.neg (e.symm ▸ r.out)
  have sj : S r.next := ⟨sd.1.trans ed, z.trans hv.2⟩
  exact cross r s ((path (sc.2.trans sd.1)).2 (path (sd.2.trans sc.1)).1)
    (hm j ⟨r.next, D, sj, sd, ⟨Set.mem_insert_self _ _, hj⟩, D.entering r.neg⟩)
    (fun l hl hl' => hm l ⟨D, C, sd, sc, hl, hl'⟩)

theorem termination (b : Y) (c : EuclideanSpace ℝ ι) :
    WellFounded (fun C B : LPBasis A => Bland b c B C) := by
  let T := fun C B : LPBasis A => TransGen (Bland b c) B C
  let : IsTrans _ T := ⟨fun _ _ _ p q => q.trans p⟩
  let : Std.Irrefl T := ⟨fun B => no_cycle B b c⟩
  exact Subrelation.wf (fun h => TransGen.single h) (Finite.wellFounded_of_trans_of_irrefl T)

def HasRay (B : LPBasis A) (c : EuclideanSpace ℝ ι) : Prop :=
  ∃ j, B.reducedCost c j < 0 ∧ (∀ k, B.reducedCost c k < 0 → j ≤ k) ∧ 0 ≤ B.direction j

theorem phaseII (hb : 0 ≤ B.solve b) (c : EuclideanSpace ℝ ι) :
    ∃ C, ReflTransGen (Bland b c) B C ∧ 0 ≤ C.solve b ∧
      (0 ≤ C.reducedCost c ∨ C.HasRay c ∧
        optimalValue (fun x => ⟪c, x⟫) (lpFeasible A b) = ⊥) := by
  induction B using (termination (A := A) b c).induction with
  | h B ih =>
    by_cases hn : {j | B.reducedCost c j < 0}.Nonempty
    · obtain ⟨j, hj, hmin⟩ := Set.exists_min_image _ id (Set.toFinite _) hn
      by_cases hd : 0 ≤ B.direction j
      · exact ⟨B, .refl, hb, .inr ⟨⟨j, hj, hmin, hd⟩, B.unbounded hb hj hd⟩⟩
      obtain ⟨i, hi, ht⟩ := Set.exists_min_image {k | B.Leaves b j k} id (Set.toFinite _)
        (B.exists_leaving b hd)
      let r : Rule b c B j i := ⟨hb, hj, hmin, hi, ht⟩
      have e : Bland b c B r.next := ⟨j, i, r, rfl⟩
      obtain ⟨C, p, hc⟩ := ih r.next e r.move.1
      exact ⟨C, p.head e, hc⟩
    · exact ⟨B, .refl, hb, .inl fun j => le_of_not_gt fun h => hn ⟨j, h⟩⟩

end Optimlib.LPBasis
