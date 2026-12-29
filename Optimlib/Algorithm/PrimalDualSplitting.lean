module

public import Optimlib.Algorithm.GradientMapping
public import Optimlib.Algorithm.MoreauEnvelope
public import Optimlib.Duality.SaddleGap

@[expose] public section

set_option autoImplicit false

namespace Optimlib

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]

def IsPrimalDualStep (f : H → EReal) (g : K → EReal) (h : H → ℝ) (A : H →L[ℝ] K)
    (τ σ : ℝ) (x : H) (y : K) (p : H) (q : K) : Prop :=
  p = prox f τ (x - τ • (gradient h x + A.adjoint y)) ∧
    q = prox (fenchelConjugate g) σ (y + σ • A ((2 : ℝ) • p - x))

def IsPrimalDualOrbit (f : H → EReal) (g : K → EReal) (h : H → ℝ) (A : H →L[ℝ] K)
    (τ σ : ℝ) (x : ℕ → H) (y : ℕ → K) : Prop :=
  ∀ n, IsPrimalDualStep f g h A τ σ (x n) (y n) (x (n + 1)) (y (n + 1))

variable {f : H → EReal} {g : K → EReal} {h : H → ℝ} {A : H →L[ℝ] K}
  {τ σ : ℝ} {x p : H} {y q : K}

theorem isPrimalDualStep_iff (hf : IsProperFunction f) (hfc : Convex ℝ (realEpigraph f))
    (hfl : LowerSemicontinuous f) (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g))
    (hgl : LowerSemicontinuous g) (hτ : 0 < τ) (hσ : 0 < σ) :
    IsPrimalDualStep f g h A τ σ x y p q ↔
      τ⁻¹ • (x - p) - (gradient h x + A.adjoint y) ∈ convexSubdiff f p ∧
      σ⁻¹ • (y - q) + A ((2 : ℝ) • p - x) ∈ convexSubdiff (fenchelConjugate g) q := by
  rw [IsPrimalDualStep, eq_comm (a := p), eq_comm (a := q), prox_eq_iff hf hfc hfl hτ,
    prox_eq_iff (hg.fenchelConjugate hgc hgl) (convex_realEpigraph_fenchelConjugate g)
      (lowerSemicontinuous_fenchelConjugate g) hσ,
    sub_right_comm, smul_sub, inv_smul_smul₀ hτ.ne', add_sub_right_comm, smul_add,
    inv_smul_smul₀ hσ.ne']

theorem isPrimalDualStep_self_iff (hf : IsProperFunction f) (hfc : Convex ℝ (realEpigraph f))
    (hfl : LowerSemicontinuous f) (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g))
    (hgl : LowerSemicontinuous g) (hc : ConvexOn ℝ Set.univ h) (hd : Differentiable ℝ h)
    (hτ : 0 < τ) (hσ : 0 < σ) :
    IsPrimalDualStep f g h A τ σ x y x y ↔ IsFenchelSaddle f g h A x y := by
  rw [isPrimalDualStep_iff hf hfc hfl hg hgc hgl hτ hσ, isFenchelSaddle_iff hf hfc hg hc hd]
  simp only [sub_self, smul_zero, zero_sub, zero_add, two_smul ℝ x, add_sub_cancel_right]

theorem isPrimalDualStep_zero_iff :
    IsPrimalDualStep f g (fun _ => 0) A τ σ x y p q ↔
      p = prox f τ (x - τ • A.adjoint y) ∧
      q = prox (fenchelConjugate g) σ (y + σ • A ((2 : ℝ) • p - x)) := by
  rw [IsPrimalDualStep, show gradient (fun _ : H => (0 : ℝ)) x = 0 from gradient_const x 0,
    zero_add]

theorem isPrimalDualStep_zero_map_iff :
    IsPrimalDualStep f g h 0 τ σ x y p q ↔
      p = proximalGradientStep h f τ x ∧ q = prox (fenchelConjugate g) σ y := by
  simp [IsPrimalDualStep, proximalGradientStep]

theorem IsPrimalDualStep.dual_eq_moreau (hs : IsPrimalDualStep f g h A τ σ x y p q)
    (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
    (hσ : 0 < σ) :
    q = y + σ • A ((2 : ℝ) • p - x) -
      σ • prox g σ⁻¹ (σ⁻¹ • y + A ((2 : ℝ) • p - x)) := by
  let z := y + σ • A ((2 : ℝ) • p - x)
  have he := congrArg (σ • ·)
    (prox_add_smul_prox_fenchelConjugate hg hgc hgl (inv_pos.mpr hσ) (σ⁻¹ • z))
  rw [inv_inv, smul_inv_smul₀ hσ.ne', smul_add, smul_inv_smul₀ hσ.ne'] at he
  rw [hs.2, eq_sub_iff_add_eq']
  simpa only [z, smul_add, inv_smul_smul₀ hσ.ne'] using he

end Optimlib
