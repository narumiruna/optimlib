module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Optimlib.Algorithm.Proximal
public import Optimlib.Convex.ConvexOperations
public import Optimlib.Convex.Epigraph

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} {E : ι → Type*} {g : ∀ i, E i → EReal} {x : PiLp 2 E}

section Replace

variable [∀ i, NormedAddCommGroup (E i)] [DecidableEq ι]

noncomputable def blockReplace (x : PiLp 2 E) (i : ι) (z : E i) : PiLp 2 E :=
  x + PiLp.single 2 i (z - x i)

@[simp] theorem blockReplace_apply_same (x : PiLp 2 E) (i : ι) (z : E i) :
    blockReplace x i z i = z := by
  simp [blockReplace]

@[simp] theorem blockReplace_apply_of_ne (x : PiLp 2 E) {i j : ι} (z : E i) (h : j ≠ i) :
    blockReplace x i z j = x j := by
  simp [blockReplace, h]

variable [Fintype ι]

theorem sum_blockReplace_sub (f : ∀ i, E i → ℝ) (x : PiLp 2 E) (i : ι) (z : E i) :
    (∑ j, f j (blockReplace x i z j)) - ∑ j, f j (x j) = f i z - f i (x i) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    blockReplace_apply_same]
  intro j _ h
  rw [blockReplace_apply_of_ne x z h, sub_self]

theorem norm_blockReplace_sub (x : PiLp 2 E) (i : ι) (z : E i) :
    ‖blockReplace x i z - x‖ = ‖z - x i‖ := by
  rw [blockReplace, add_sub_cancel_left, PiLp.norm_single]

theorem norm_sub_sq_blockReplace_sub (x p : PiLp 2 E) (i : ι) (z : E i) :
    ‖blockReplace x i z - p‖ ^ 2 - ‖x - p‖ ^ 2 = ‖z - p i‖ ^ 2 - ‖x i - p i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact sum_blockReplace_sub (fun j y => ‖y - p j‖ ^ 2) x i z

theorem inner_blockReplace_sub [∀ i, InnerProductSpace ℝ (E i)]
    (u x : PiLp 2 E) (i : ι) (z : E i) :
    ⟪u, blockReplace x i z - x⟫ = ⟪u i, z - x i⟫ := by
  rw [inner_sub_right, PiLp.inner_apply, PiLp.inner_apply, inner_sub_right]
  exact sum_blockReplace_sub (fun j y => ⟪u j, y⟫) x i z

end Replace

private theorem sum_ne_bot (hg : ∀ i, IsProperFunction (g i)) (s : Finset ι) (x : PiLp 2 E) :
    ∑ i ∈ s, g i (x i) ≠ ⊥ :=
  Finset.sum_induction _ (· ≠ ⊥) (fun _ _ ha hb => EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩)
    EReal.zero_ne_bot fun i _ => (hg i).ne_bot _

variable [Fintype ι]

noncomputable def separableSum (g : ∀ i, E i → EReal) (x : PiLp 2 E) : EReal :=
  ∑ i, g i (x i)

theorem mem_effectiveDomain_separableSum_iff (hg : ∀ i, IsProperFunction (g i)) :
    x ∈ effectiveDomain (separableSum g) ↔ ∀ i, x i ∈ effectiveDomain (g i) := by
  simpa [mem_effectiveDomain, separableSum] using Set.ext_iff.mp (effectiveDomain_weightedSum
    (s := Finset.univ) (w := fun _ : ι => 1) (F := fun i (y : PiLp 2 E) => g i (y i))
    (fun _ _ => zero_le_one) (fun i _ _ y => (hg i).ne_bot (y i))) x

theorem isProperFunction_separableSum (hg : ∀ i, IsProperFunction (g i)) :
    IsProperFunction (separableSum g) := by
  choose y hy using fun i => (hg i).nonempty
  exact ⟨sum_ne_bot hg Finset.univ, WithLp.toLp 2 y,
    (mem_effectiveDomain_separableSum_iff hg).mpr hy⟩

theorem isProperFunction_separableSum_iff :
    IsProperFunction (separableSum g) ↔ ∀ i, IsProperFunction (g i) := by
  classical
  refine ⟨fun hp => ?_, isProperFunction_separableSum⟩
  obtain ⟨x, hx⟩ := hp.nonempty
  have h (y : PiLp 2 E) (i : ι) : g i (y i) ≠ ⊥ ∧
      ∑ j ∈ Finset.univ.erase i, g j (y j) ≠ ⊥ := by
    rw [← EReal.add_ne_bot_iff, Finset.add_sum_erase _ (fun j => g j (y j)) (Finset.mem_univ i)]
    exact hp.ne_bot _
  intro i
  refine ⟨fun z => ?_, x i, fun he => hx ?_⟩
  · simpa using (h (WithLp.toLp 2 (Function.update x.ofLp i z)) i).1
  · rw [separableSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact EReal.add_eq_top_iff.mpr (.inl ⟨he, (h x i).2⟩)

theorem toReal_separableSum (hg : ∀ i, IsProperFunction (g i))
    (hx : x ∈ effectiveDomain (separableSum g)) :
    (separableSum g x).toReal = ∑ i, (g i (x i)).toReal := by
  apply EReal.coe_injective
  rw [(isProperFunction_separableSum hg).coe_toReal hx, separableSum]
  refine Eq.trans ?_ (map_sum Real.toERealAddHom _ _).symm
  exact Finset.sum_congr rfl fun i _ => ((hg i).coe_toReal
    ((mem_effectiveDomain_separableSum_iff hg).mp hx i)).symm

variable [∀ i, NormedAddCommGroup (E i)]

theorem lowerSemicontinuous_separableSum (hg : ∀ i, IsProperFunction (g i))
    (hl : ∀ i, LowerSemicontinuous (g i)) : LowerSemicontinuous (separableSum g) := by
  classical
  suffices ∀ s : Finset ι, LowerSemicontinuous (fun y : PiLp 2 E => ∑ i ∈ s, g i (y i)) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact lowerSemicontinuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((hl i).comp (PiLp.continuous_apply 2 E i)).add' ih fun y =>
      EReal.continuousAt_add (.inr (sum_ne_bot hg s y)) (.inl ((hg i).ne_bot (y i)))

section Replace

variable [DecidableEq ι] {i : ι} {z : E i}

theorem blockReplace_mem_effectiveDomain (hg : ∀ i, IsProperFunction (g i))
    (hx : x ∈ effectiveDomain (separableSum g)) (hz : z ∈ effectiveDomain (g i)) :
    blockReplace x i z ∈ effectiveDomain (separableSum g) := by
  rw [mem_effectiveDomain_separableSum_iff hg] at hx ⊢
  intro j
  by_cases h : j = i
  · subst j
    rwa [blockReplace_apply_same]
  · rw [blockReplace_apply_of_ne x z h]
    exact hx j

theorem toReal_separableSum_blockReplace_sub (hg : ∀ i, IsProperFunction (g i))
    (hx : x ∈ effectiveDomain (separableSum g)) (hz : z ∈ effectiveDomain (g i)) :
    (separableSum g (blockReplace x i z)).toReal - (separableSum g x).toReal =
      (g i z).toReal - (g i (x i)).toReal := by
  rw [toReal_separableSum hg (blockReplace_mem_effectiveDomain hg hx hz),
    toReal_separableSum hg hx]
  exact sum_blockReplace_sub (fun j y => (g j y).toReal) x i z

end Replace

private theorem exists_separableSum_slice [DecidableEq ι] (hg : ∀ i, IsProperFunction (g i))
    (i : ι) : ∃ (x : PiLp 2 E) (c : ℝ),
      g i = fun z => separableSum g (blockReplace x i z) + (c : EReal) := by
  obtain ⟨x, hx⟩ := (isProperFunction_separableSum hg).nonempty
  let s := Finset.univ.erase i
  have hc : ∑ j ∈ s, g j (x j) ≠ ⊤ := by
    intro he
    apply hx
    rw [separableSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact EReal.add_eq_top_iff.mpr (.inr ⟨(hg i).ne_bot _, he⟩)
  obtain ⟨c, he⟩ : ∃ c : ℝ, ∑ j ∈ s, g j (x j) = (c : EReal) :=
    ⟨_, (EReal.coe_toReal hc (sum_ne_bot hg s x)).symm⟩
  refine ⟨x, -c, ?_⟩
  funext z
  have h : ∑ j ∈ s, g j (blockReplace x i z j) = ∑ j ∈ s, g j (x j) :=
    Finset.sum_congr rfl fun j hj => by rw [blockReplace_apply_of_ne x z (Finset.mem_erase.mp hj).1]
  rw [separableSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), blockReplace_apply_same,
    h, he, EReal.coe_neg, ← sub_eq_add_neg, EReal.add_sub_cancel_right]

theorem lowerSemicontinuous_separableSum_iff (hg : ∀ i, IsProperFunction (g i)) :
    LowerSemicontinuous (separableSum g) ↔ ∀ i, LowerSemicontinuous (g i) := by
  classical
  refine ⟨fun h i => ?_, lowerSemicontinuous_separableSum hg⟩
  obtain ⟨x, c, he⟩ := exists_separableSum_slice hg i
  have hemb : Isometry (blockReplace x i) := by
    apply Isometry.of_dist_eq
    intro a b
    simp [blockReplace, PiLp.dist_single_same]
  rw [he]
  exact (h.comp hemb.continuous).add' lowerSemicontinuous_const fun _ =>
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot c)) (.inr (EReal.coe_ne_top c))

variable [∀ i, InnerProductSpace ℝ (E i)]

theorem convex_realEpigraph_separableSum (hg : ∀ i, IsProperFunction (g i))
    (hc : ∀ i, Convex ℝ (realEpigraph (g i))) : Convex ℝ (realEpigraph (separableSum g)) := by
  unfold separableSum
  simpa using convex_realEpigraph_weightedSum (s := Finset.univ)
    (w := fun _ : ι => 1) (F := fun i (y : PiLp 2 E) => g i (y i))
    (fun _ _ => zero_le_one) (fun i _ _ y => (hg i).ne_bot (y i))
    (fun i _ _ => convex_realEpigraph_comp_affineMap
      (PiLp.projₗ 2 (𝕜 := ℝ) E i).toAffineMap (hc i))

theorem convex_realEpigraph_separableSum_iff (hg : ∀ i, IsProperFunction (g i)) :
    Convex ℝ (realEpigraph (separableSum g)) ↔ ∀ i, Convex ℝ (realEpigraph (g i)) := by
  classical
  refine ⟨fun h i => ?_, convex_realEpigraph_separableSum hg⟩
  obtain ⟨x, c, he⟩ := exists_separableSum_slice hg i
  let L : E i →ₗ[ℝ] PiLp 2 E :=
    { toFun := PiLp.single 2 i
      map_add' := fun _ _ => PiLp.single_add _ _
      map_smul' := fun a z => by
        ext j
        by_cases hj : j = i
        · subst j
          simp
        · simp [hj] }
  let A : E i →ᵃ[ℝ] PiLp 2 E := AffineMap.const ℝ _ x +
    L.toAffineMap.comp (AffineMap.id ℝ _ - AffineMap.const ℝ _ (x i))
  rw [he]
  exact convex_realEpigraph_add (f := separableSum g ∘ A) (g := fun _ => (c : EReal))
    (fun _ => (isProperFunction_separableSum hg).ne_bot _) (fun _ => EReal.coe_ne_bot _)
    (convex_realEpigraph_comp_affineMap A h)
    (convex_realEpigraph_coe_iff.mpr (convexOn_const _ convex_univ))

theorem mem_convexSubdiff_separableSum_iff (hg : ∀ i, IsProperFunction (g i)) {u : PiLp 2 E} :
    u ∈ convexSubdiff (separableSum g) x ↔ ∀ i, u i ∈ convexSubdiff (g i) (x i) := by
  classical
  have hp := isProperFunction_separableSum hg
  constructor
  · intro hu i
    have hx : x ∈ effectiveDomain (separableSum g) := hu.1
    refine subgradient_of_support_on_domain (hg i)
      ((mem_effectiveDomain_separableSum_iff hg).mp hx i) fun z hz => ?_
    have h := (mem_convexSubdiff_iff_on_domain hp hx).mp hu _
      (blockReplace_mem_effectiveDomain hg hx hz)
    rw [inner_blockReplace_sub, add_comm, ← le_sub_iff_add_le,
      toReal_separableSum_blockReplace_sub hg hx hz] at h
    exact (add_comm _ _).trans_le (le_sub_iff_add_le.mp h)
  · intro hu
    have hx := (mem_effectiveDomain_separableSum_iff hg).mpr fun i => (hu i).1
    refine subgradient_of_support_on_domain hp hx fun y hy => ?_
    rw [toReal_separableSum hg hx, toReal_separableSum hg hy, PiLp.inner_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (mem_convexSubdiff_iff_on_domain (hg i) (hu i).1).mp
      (hu i) _ ((mem_effectiveDomain_separableSum_iff hg).mp hy i)

theorem prox_separableSum_apply [∀ i, FiniteDimensional ℝ (E i)] {t : ℝ}
    (hg : ∀ i, IsProperFunction (g i)) (hc : ∀ i, Convex ℝ (realEpigraph (g i)))
    (hl : ∀ i, LowerSemicontinuous (g i)) (ht : 0 < t) (x : PiLp 2 E) (i : ι) :
    prox (separableSum g) t x i = prox (g i) t (x i) := by
  apply ((prox_eq_iff (hg i) (hc i) (hl i) ht (x i) _).mpr _).symm
  exact (mem_convexSubdiff_separableSum_iff hg).mp
    (prox_mem_convexSubdiff (isProperFunction_separableSum hg)
      (convex_realEpigraph_separableSum hg hc) (lowerSemicontinuous_separableSum hg hl) ht x) i

end Optimlib
