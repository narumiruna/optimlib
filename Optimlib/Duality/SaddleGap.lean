module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Optimlib.Duality.FenchelGap

import Optimlib.Convex.Differentiability
import Optimlib.Convex.SubdiffSum

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

noncomputable def saddleValue (f : H → EReal) (g : K → EReal) (h : H → ℝ) (A : H →L[ℝ] K)
    (x : H) (y : K) : ℝ :=
  (f x).toReal + h x + ⟪A x, y⟫ - (fenchelConjugate g y).toReal

noncomputable def restrictedSaddleGap (f : H → EReal) (g : K → EReal) (h : H → ℝ)
    (A : H →L[ℝ] K) (X : Set H) (Y : Set K) (x : H) (y : K) : EReal :=
  ⨆ a ∈ X, ⨆ b ∈ Y, (↑(saddleValue f g h A x b - saddleValue f g h A a y) : EReal)

def IsFenchelSaddle (f : H → EReal) (g : K → EReal) (h : H → ℝ) (A : H →L[ℝ] K)
    (x : H) (y : K) : Prop :=
  x ∈ effectiveDomain f ∧ y ∈ effectiveDomain (fenchelConjugate g) ∧
    (∀ b ∈ effectiveDomain (fenchelConjugate g), saddleValue f g h A x b ≤ saddleValue f g h A x y) ∧
    (∀ a ∈ effectiveDomain f, saddleValue f g h A x y ≤ saddleValue f g h A a y)

variable {f : H → EReal} {g : K → EReal} {h : H → ℝ} {A : H →L[ℝ] K}
  {X : Set H} {Y : Set K} {x p : H} {y q : K}

theorem restrictedSaddleGap_le_iff {r : EReal} :
    restrictedSaddleGap f g h A X Y x y ≤ r ↔ ∀ a ∈ X, ∀ b ∈ Y,
      (↑(saddleValue f g h A x b - saddleValue f g h A a y) : EReal) ≤ r := by
  simp only [restrictedSaddleGap, iSup₂_le_iff]

theorem le_restrictedSaddleGap (hp : p ∈ X) (hq : q ∈ Y) :
    (↑(saddleValue f g h A x q - saddleValue f g h A p y) : EReal) ≤
      restrictedSaddleGap f g h A X Y x y :=
  restrictedSaddleGap_le_iff.mp le_rfl p hp q hq

theorem restrictedSaddleGap_nonneg (hs : IsFenchelSaddle f g h A p q) (hp : p ∈ X) (hq : q ∈ Y)
    (hx : x ∈ effectiveDomain f) (hy : y ∈ effectiveDomain (fenchelConjugate g)) :
    0 ≤ restrictedSaddleGap f g h A X Y x y :=
  (EReal.coe_nonneg.mpr (sub_nonneg.mpr ((hs.2.2.1 y hy).trans (hs.2.2.2 x hx)))).trans
    (le_restrictedSaddleGap hp hq)

private theorem effectiveDomain_add_coe {α : Type*} (f : α → EReal) (h : α → ℝ) :
    effectiveDomain (f + fun z => (h z : EReal)) = effectiveDomain f := by
  ext z
  simp only [mem_effectiveDomain, Pi.add_apply]
  exact ⟨fun hz he => hz (by rw [he, EReal.top_add_coe]),
    fun hz => EReal.add_ne_top hz (EReal.coe_ne_top _)⟩

private theorem proper_add_coe {α : Type*} {f : α → EReal} (hf : IsProperFunction f) (h : α → ℝ) :
    IsProperFunction (f + fun z => (h z : EReal)) := by
  refine ⟨fun z => EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot z, EReal.coe_ne_bot _⟩, ?_⟩
  rw [effectiveDomain_add_coe]
  exact hf.nonempty

private theorem saddle_dual_iff (hg : IsProperFunction g)
    (hy : y ∈ effectiveDomain (fenchelConjugate g)) :
    (∀ b ∈ effectiveDomain (fenchelConjugate g), saddleValue f g h A x b ≤ saddleValue f g h A x y) ↔
      A x ∈ convexSubdiff (fenchelConjugate g) y := by
  have hg' : IsProperFunction (fenchelConjugate g) := ⟨hg.fenchelConjugate_ne_bot, y, hy⟩
  rw [mem_convexSubdiff_iff_on_domain hg' hy]
  refine forall_congr' fun b => forall_congr' fun _ => ?_
  rw [saddleValue, saddleValue, inner_sub_right]
  constructor <;> intro he <;> linarith

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]

private theorem saddle_primal_iff (hf : IsProperFunction f) (hfc : Convex ℝ (realEpigraph f))
    (hc : ConvexOn ℝ Set.univ h) (hd : Differentiable ℝ h) (hx : x ∈ effectiveDomain f) :
    (∀ a ∈ effectiveDomain f, saddleValue f g h A x y ≤ saddleValue f g h A a y) ↔
      -(gradient h x + A.adjoint y) ∈ convexSubdiff f x := by
  have hsub : -(A.adjoint y) ∈ convexSubdiff (f + fun z => (h z : EReal)) x ↔
      -(gradient h x + A.adjoint y) ∈ convexSubdiff f x := by
    rw [convexSubdiff_add hf (isProperFunction_coe h) hfc (convex_realEpigraph_coe_iff.mpr hc)
      hx (EReal.coe_ne_top _) ⟨x, hx, EReal.coe_ne_top _,
        (continuous_coe_real_ereal.comp hd.continuous).continuousAt⟩,
      (hasGradientAt_iff_convexSubdiff_coe_eq_singleton hc).mp (hd x).hasGradientAt,
      Set.add_singleton]
    simp only [Set.mem_image, ← eq_sub_iff_add_eq, exists_eq_right, neg_add_rev, sub_eq_add_neg]
  rw [← hsub, mem_convexSubdiff_iff_on_domain (proper_add_coe hf h)
    (EReal.add_ne_top hx (EReal.coe_ne_top _)), effectiveDomain_add_coe]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [saddleValue, saddleValue, Pi.add_apply, Pi.add_apply,
    EReal.toReal_add hx (hf.ne_bot x) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_add ha (hf.ne_bot a) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe, EReal.toReal_coe, inner_neg_left, real_inner_comm _ (A.adjoint y),
    A.adjoint_inner_right, map_sub, inner_sub_left]
  constructor <;> intro he <;> linarith

theorem isFenchelSaddle_iff (hf : IsProperFunction f) (hfc : Convex ℝ (realEpigraph f))
    (hg : IsProperFunction g) (hc : ConvexOn ℝ Set.univ h) (hd : Differentiable ℝ h) :
    IsFenchelSaddle f g h A x y ↔
      -(gradient h x + A.adjoint y) ∈ convexSubdiff f x ∧ A x ∈ convexSubdiff (fenchelConjugate g) y := by
  constructor
  · rintro ⟨hx, hy, hdual, hprimal⟩
    exact ⟨(saddle_primal_iff hf hfc hc hd hx).mp hprimal, (saddle_dual_iff hg hy).mp hdual⟩
  · rintro ⟨hprimal, hdual⟩
    exact ⟨hprimal.1, hdual.1, (saddle_dual_iff hg hdual.1).mpr hdual,
      (saddle_primal_iff hf hfc hc hd hprimal.1).mpr hprimal⟩

theorem restrictedSaddleGap_eq_fenchelGap (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
    (hx : x ∈ effectiveDomain f) (hy : y ∈ effectiveDomain (fenchelConjugate g)) :
    restrictedSaddleGap f g h A (effectiveDomain f) (effectiveDomain (fenchelConjugate g)) x y =
      fenchelGap (fun z => f z + ↑(h z)) g A.toLinearMap x y := by
  let F := fun z => f z + (h z : EReal)
  let c := (f x).toReal + h x + (fenchelConjugate g y).toReal
  have hF : IsProperFunction F := proper_add_coe hf h
  have hg' : IsProperFunction (fenchelConjugate g) := ⟨hg.fenchelConjugate_ne_bot, y, hy⟩
  have hgap : fenchelGap F g A.toLinearMap x y = fenchelConjugate F (-(A.adjoint y)) +
      fenchelConjugate (fenchelConjugate g) (A x) + (c : EReal) := by
    rw [fenchelGap, fenchelDual, A.adjoint_toLinearMap, ContinuousLinearMap.coe_coe,
      ← EReal.neg_add (.inl (hF.fenchelConjugate_ne_bot _)) (.inr (hg.fenchelConjugate_ne_bot _)),
      sub_eq_add_neg, neg_neg, fenchelMoreau hg hgc hgl]
    dsimp only [c, F]
    rw [EReal.coe_add, EReal.coe_add, hf.coe_toReal hx, hg'.coe_toReal hy]
    ac_rfl
  have he (a : H) (ha : a ∈ effectiveDomain f) (b : K)
      (hb : b ∈ effectiveDomain (fenchelConjugate g)) :
      (↑(saddleValue f g h A x b - saddleValue f g h A a y) : EReal) =
        ((⟪-(A.adjoint y), a⟫ : EReal) - F a) +
          ((⟪A x, b⟫ : EReal) - fenchelConjugate g b) + (c : EReal) := by
    dsimp only [saddleValue, F, c]
    rw [inner_neg_left, real_inner_comm _ (A.adjoint y), A.adjoint_inner_right,
      ← hf.coe_toReal ha, ← hg'.coe_toReal hb]
    simp only [EReal.toReal_coe, ← EReal.coe_add, ← EReal.coe_sub]
    congr 1
    ring
  rw [hgap]
  refine le_antisymm (restrictedSaddleGap_le_iff.mpr fun a ha b hb => ?_) ?_
  · rw [he a ha b hb]
    exact add_le_add (add_le_add (inner_sub_le_fenchelConjugate F a _)
      (inner_sub_le_fenchelConjugate _ b _)) le_rfl
  rw [← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  apply EReal.add_le_of_forall_lt
  intro s hs t ht
  obtain ⟨a, ha⟩ := lt_iSup_iff.mp hs
  obtain ⟨b, hb⟩ := lt_iSup_iff.mp ht
  by_cases hfa : f a = ⊤
  · simp [F, hfa] at ha
  by_cases hgb : fenchelConjugate g b = ⊤
  · simp [hgb] at hb
  refine (add_le_add ha.le hb.le).trans ?_
  rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← he a hfa b hgb]
  exact le_restrictedSaddleGap hfa hgb

end Optimlib
