module

public import Optimlib.Algorithm.Proximal
public import Optimlib.Convex.EpsilonSubdiff

@[expose] public section

set_option autoImplicit false

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {f : H → EReal} {x u : H} {ε t r : ℝ}

theorem prox_correction_of_mem_epsilonSubdiff (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f)
    (hu : u ∈ epsilonSubdiff f x ε) (ht : 0 < t) :
    let y := prox f t (x + t • u)
    u + t⁻¹ • (x - y) ∈ convexSubdiff f y ∧ ‖x - y‖ ^ 2 ≤ t * ε := by
  intro y
  have hv : u + t⁻¹ • (x - y) ∈ convexSubdiff f y := by
    have h := prox_mem_convexSubdiff hf hc hl ht (x + t • u)
    rw [add_sub_right_comm, smul_add, inv_smul_smul₀ ht.ne'] at h
    rw [add_comm]
    exact h
  refine ⟨hv, ?_⟩
  have hxy := hu.2.2 y
  rw [← hf.coe_toReal hu.1, ← hf.coe_toReal hv.1, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff, ← neg_sub x y, inner_neg_right] at hxy
  have hyx := (mem_convexSubdiff_iff_on_domain hf hv.1).mp hv x hu.1
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hyx
  rw [← inv_mul_le_iff₀ ht]
  linarith only [hxy, hyx]

theorem exists_mem_convexSubdiff_of_mem_epsilonSubdiff (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f)
    (hu : u ∈ epsilonSubdiff f x ε) (hε : 0 ≤ ε) (hr : 0 < r) :
    ∃ y v, v ∈ convexSubdiff f y ∧ ‖y - x‖ ≤ r ∧ ‖v - u‖ ≤ ε / r := by
  rcases hε.eq_or_lt with h | h
  · subst ε
    rw [epsilonSubdiff_zero] at hu
    exact ⟨x, u, hu, by simpa using hr.le, by simp⟩
  let t := r ^ 2 / ε
  have ht : 0 < t := by unfold t; positivity
  let y := prox f t (x + t • u)
  obtain ⟨hv, hs⟩ := prox_correction_of_mem_epsilonSubdiff hf hc hl hu ht
  have hxy : ‖x - y‖ ≤ r :=
    (sq_le_sq₀ (norm_nonneg _) hr.le).mp (hs.trans_eq (div_mul_cancel₀ _ h.ne'))
  refine ⟨y, _, hv, by rwa [norm_sub_rev], ?_⟩
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le]
  refine (mul_le_mul_of_nonneg_left hxy (inv_pos.mpr ht).le).trans_eq ?_
  unfold t
  field_simp

theorem closure_domain_convexSubdiff (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) :
    closure {x | (convexSubdiff f x).Nonempty} = closure (effectiveDomain f) := by
  refine Set.Subset.antisymm (closure_mono fun _ ⟨_, hu⟩ => hu.1)
    (closure_minimal (fun x hx => Metric.mem_closure_iff.mpr ?_) isClosed_closure)
  intro r hr
  obtain ⟨u, hu⟩ := epsilonSubdiff_nonempty hf hc hl hx zero_lt_one
  obtain ⟨y, v, hv, hxy, _⟩ :=
    exists_mem_convexSubdiff_of_mem_epsilonSubdiff hf hc hl hu zero_le_one (half_pos hr)
  exact ⟨y, ⟨v, hv⟩, by rw [dist_eq_norm, norm_sub_rev]; exact hxy.trans_lt (half_lt_self hr)⟩

theorem exists_mem_convexSubdiff_of_epsilon_min (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f)
    (hx : ∀ z, f x ≤ f z + ε) (hε : 0 ≤ ε) (hr : 0 < r) :
    ∃ y v, v ∈ convexSubdiff f y ∧ ‖y - x‖ ≤ r ∧ ‖v‖ ≤ ε / r := by
  simpa only [sub_zero] using exists_mem_convexSubdiff_of_mem_epsilonSubdiff hf hc hl
    ((zero_mem_epsilonSubdiff_iff hf).mpr hx) hε hr

end Optimlib
