module

public import Optimlib.Algorithm.FrankWolfe
public import Optimlib.Algorithm.FrankWolfeGeometry

@[expose] public section

set_option autoImplicit false

open scoped NNReal RealInnerProductSpace

namespace Optimlib.FrankWolfe

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {A : ι → H} {s : ι} {g : H}

theorem IsFWAtom.isLinearMinOracle (hs : IsFWAtom A g s) :
    IsLinearMinOracle (convexHull ℝ (Set.range A)) g (A s) :=
  ⟨subset_convexHull ℝ _ (Set.mem_range_self _), fun _ hy => hs.le_of_mem hy⟩

variable [CompleteSpace H] {f : H → ℝ} {L : ℝ≥0} {B : ℝ}

noncomputable def pairwiseGap (A : ι → H) (f : H → ℝ) (a : ι → ℝ) (s v : ι) : ℝ :=
  ⟪gradient f (barycenter A a), A v - A s⟫

structure IsSmoothModel (A : ι → H) (f : H → ℝ) (L : ℝ≥0) (B : ℝ) : Prop where
  pos : 0 < B
  bound : (L : ℝ) * Metric.diam (convexHull ℝ (Set.range A)) ^ 2 ≤ B
  diff : ∀ x ∈ convexHull ℝ (Set.range A), DifferentiableAt ℝ f x
  lip : LipschitzOnWith L (gradient f) (convexHull ℝ (Set.range A))

theorem IsSmoothModel.decrease (h : IsSmoothModel A f L B) {x y u w : H} {γ : ℝ}
    (hx : x ∈ convexHull ℝ (Set.range A)) (hy : y ∈ convexHull ℝ (Set.range A))
    (hu : u ∈ convexHull ℝ (Set.range A)) (hw : w ∈ convexHull ℝ (Set.range A))
    (he : y = x + γ • (u - w)) (hγ : 0 ≤ γ) (hle : γ ≤ ⟪gradient f x, w - u⟫ / B) :
    f y ≤ f x - γ * ⟪gradient f x, w - u⟫ / 2 := by
  subst y
  have hb := ((Set.finite_range A).isCompact_convexHull ℝ).isBounded
  have hd := frankWolfe_descent (convex_convexHull ℝ _) hb h.diff h.lip hx hu hw hy
  rw [show ⟪gradient f x, u - w⟫ = -⟪gradient f x, w - u⟫ by
    rw [← inner_neg_right, neg_sub]] at hd
  linarith only [hd, mul_le_mul_of_nonneg_left h.bound (sq_nonneg γ),
    mul_le_mul_of_nonneg_left ((le_div_iff₀ h.pos).mp hle) hγ]

theorem contraction_of_decrease {z z' p d μA B : ℝ} (hB : 0 < B) (hp : p ≤ z)
    (hd : z' ≤ z - d / B * d / 2) (hg : 2 * μA * (z - p) ≤ d ^ 2) :
    z' - p ≤ (1 - min (1 / 2) (μA / B)) * (z - p) := by
  have hm := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (μA / B)) (sub_nonneg.mpr hp)
  have h : z' - p ≤ (1 - μA / B) * (z - p) := by
    field_simp at hd ⊢
    linarith only [hd, hg]
  linarith only [h, hm]

structure IsAtomOrbit (A : ι → H) (f : H → ℝ) (step : (ι → ℝ) → ι → ι → ι → ℝ)
    (a : ℕ → ι → ℝ) (s v : ℕ → ι) : Prop where
  initial : IsWeights (a 0)
  fw : ∀ k, IsFWAtom A (gradient f (barycenter A (a k))) (s k)
  away : ∀ k, IsAwayAtom A (a k) (gradient f (barycenter A (a k))) (v k)
  update : ∀ k, a (k + 1) = step (a k) (s k) (v k)

variable {step : (ι → ℝ) → ι → ι → ι → ℝ}

def PreservesWeights (A : ι → H) (f : H → ℝ) (step : (ι → ℝ) → ι → ι → ι → ℝ) : Prop :=
  ∀ {a : ι → ℝ} {s v : ι}, IsWeights a → IsFWAtom A (gradient f (barycenter A a)) s →
    IsAwayAtom A a (gradient f (barycenter A a)) v → IsWeights (step a s v)

theorem IsAtomOrbit.isWeights {a : ℕ → ι → ℝ} {s v : ℕ → ι}
    (h : IsAtomOrbit A f step a s v) (hs : PreservesWeights A f step) (k : ℕ) :
    IsWeights (a k) := by
  induction k with
  | zero => exact h.initial
  | succ k ih =>
    rw [h.update]
    exact hs ih (h.fw k) (h.away k)

theorem exists_atomOrbit {a₀ : ι → ℝ} (ha : IsWeights a₀) (h : PreservesWeights A f step) :
    ∃ a s v, a 0 = a₀ ∧ IsAtomOrbit A f step a s v := by
  let W := {b : ι → ℝ // IsWeights b}
  obtain ⟨i, _⟩ := ha.support_nonempty
  let _ : Nonempty ι := ⟨i⟩
  choose s hs using fun b : W => exists_fwAtom A (gradient f (barycenter A b.val))
  choose v hv using fun b : W => b.property.exists_awayAtom A (gradient f (barycenter A b.val))
  let next (b : W) : W := ⟨step b.val (s b) (v b), h b.property (hs b) (hv b)⟩
  let a : ℕ → W := Nat.rec ⟨a₀, ha⟩ fun _ b => next b
  exact ⟨fun k => (a k).val, s ∘ a, v ∘ a, rfl, ha, fun k => hs (a k),
    fun k => hv (a k), fun _ => rfl⟩

end Optimlib.FrankWolfe
