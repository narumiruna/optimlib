/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Optimlib.Analysis.Convergence

/-!
# Semismooth Newton iteration with a family of linear models

The family need not be a generalized Jacobian. Closedness at the root and local
boundedness transfer invertibility there to a uniform inverse bound nearby.
Uniform remainder estimates then control every choice of the model at every step.
-/

@[expose] public section

set_option autoImplicit false

open Filter Metric Set
open scoped Topology

namespace Optimlib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {J : E → Set (E →L[ℝ] F)} {p : E}

/-- Local hypotheses on a Newton family, separate from invertibility and the
quality of the models. Only the graph above `p` needs to be closed. -/
structure IsNewtonFamilyAt (J : E → Set (E →L[ℝ] F)) (p : E) : Prop where
  nonempty : ∀ᶠ x in 𝓝 p, (J x).Nonempty
  bounded : ∃ M : ℝ, ∀ᶠ x in 𝓝 p, ∀ V ∈ J x, ‖V‖ ≤ M
  closed : ∀ {x : ℕ → E} {V : ℕ → E →L[ℝ] F} {W : E →L[ℝ] F},
    Tendsto x atTop (𝓝 p) → Tendsto V atTop (𝓝 W) → (∀ᶠ k in atTop, V k ∈ J (x k)) → W ∈ J p

section Regularity

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

namespace IsNewtonFamilyAt

/-- Every sequence of models along points tending to `p` has a subsequence
converging to a model at `p`. -/
theorem exists_subseq (hJ : IsNewtonFamilyAt J p) {x : ℕ → E} {V : ℕ → E →L[ℝ] F}
    (hx : Tendsto x atTop (𝓝 p)) (hV : ∀ᶠ k in atTop, V k ∈ J (x k)) :
    ∃ W ∈ J p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (V ∘ φ) atTop (𝓝 W) := by
  obtain ⟨M, hM⟩ := hJ.bounded
  have hb : ∀ᶠ k in atTop, V k ∈ closedBall 0 M := by
    filter_upwards [hx.eventually hM, hV] with k hk hv
    simpa [mem_closedBall] using hk _ hv
  obtain ⟨W, -, φ, hφ, hW⟩ := (isCompact_closedBall _ _).tendsto_subseq' hb.frequently
  exact ⟨W, hJ.closed (hx.comp hφ.tendsto_atTop) hW (hφ.tendsto_atTop.eventually hV), φ, hφ, hW⟩

variable {D : Type*} [NormedAddCommGroup D] {g : D → E} {q : D}

-- A property near every model at the limit holds uniformly nearby. At the
-- same time a real-valued continuous function of the point and model is bounded.
private theorem uniform_near (hJ : IsNewtonFamilyAt J (g q)) (hg : ContinuousAt g q)
    (P : D × (E →L[ℝ] F) → Prop) (a : D × (E →L[ℝ] F) → ℝ)
    (hP : ∀ W ∈ J (g q), ∀ᶠ z in 𝓝 (q, W), P z)
    (ha : ∀ W ∈ J (g q), ContinuousAt a (q, W)) :
    ∃ M > 0, ∀ᶠ x in 𝓝 q, ∀ V ∈ J (g x), P (x, V) ∧ a (x, V) ≤ M := by
  have h : ∀ᶠ b in (atTop : Filter ℝ) ×ˢ 𝓝 q,
      ∀ V ∈ J (g b.2), P (b.2, V) ∧ a (b.2, V) ≤ b.1 := by
    by_contra hn
    obtain ⟨b, hb, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
    simp only [not_forall, exists_prop] at hbad
    choose V hV hfail using hbad
    obtain ⟨W, hW, φ, hφ, hlim⟩ := hJ.exists_subseq (hg.tendsto.comp hb.snd)
      (V := V) (Eventually.of_forall hV)
    have hz := (hb.snd.comp hφ.tendsto_atTop).prodMk_nhds hlim
    have hlt := ((ha W hW).tendsto.comp hz).eventually_lt_const (lt_add_one _)
    have hge := (hb.fst.comp hφ.tendsto_atTop).eventually_ge_atTop (a (q, W) + 1)
    obtain ⟨k, hk, hk', hk''⟩ := ((hz.eventually (hP W hW)).and (hlt.and hge)).exists
    exact hfail (φ k) ⟨hk, hk'.le.trans hk''⟩
  obtain ⟨_, h₁, _, h₂, h₃⟩ := eventually_prod_iff.mp h
  obtain ⟨M, hM, hm⟩ := ((eventually_gt_atTop 0).and h₁).exists
  exact ⟨M, hM, h₂.mono fun _ hx => h₃ hm hx⟩

variable [NormedSpace ℝ D] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A continuous change of input and a continuous transformation of the
matrices preserve the local family hypotheses, even for a different system. -/
theorem image {A : D → (E →L[ℝ] F) → (D →L[ℝ] G)}
    (hJ : IsNewtonFamilyAt J (g q)) (hg : ContinuousAt g q)
    (hA : ∀ V ∈ J (g q), ContinuousAt (Function.uncurry A) (q, V)) :
    IsNewtonFamilyAt (fun x => A x '' J (g x)) q := by
  refine ⟨(hg.eventually hJ.nonempty).mono fun x hx => hx.image (A x), ?_, ?_⟩
  · obtain ⟨M, -, hM⟩ := hJ.uniform_near hg (fun _ => True) (fun z => ‖A z.1 z.2‖)
      (fun _ _ => Eventually.of_forall fun _ => trivial) (fun W hW => (hA W hW).norm)
    refine ⟨M, hM.mono fun x hx => ?_⟩
    rintro _ ⟨V, hV, rfl⟩
    exact (hx V hV).2
  · intro x U T hx hU hm
    choose! V hV he using fun k (hk : U k ∈ A (x k) '' J (g (x k))) => hk
    obtain ⟨W, hW, φ, hφ, hlim⟩ := hJ.exists_subseq (hg.tendsto.comp hx) (V := V) (hm.mono hV)
    refine ⟨W, hW, tendsto_nhds_unique ?_ (hU.comp hφ.tendsto_atTop)⟩
    exact ((hA W hW).tendsto.comp ((hx.comp hφ.tendsto_atTop).prodMk_nhds hlim)).congr'
      (hφ.tendsto_atTop.eventually (hm.mono he))

end IsNewtonFamilyAt

/-- Regularity of every model at `p` gives one closed ball and one inverse
bound for all selections. The family is nonempty throughout the ball. -/
theorem newtonFamily_regular_near (hJ : IsNewtonFamilyAt J p) (hi : ∀ V ∈ J p, V.IsInvertible) :
    ∃ r > 0, ∃ M > 0, ∀ x ∈ closedBall p r, (J x).Nonempty ∧
      ∀ V ∈ J x, V.IsInvertible ∧ ‖V.inverse‖ ≤ M := by
  obtain ⟨M, hM, hb⟩ := IsNewtonFamilyAt.uniform_near (q := p) (g := id) hJ continuousAt_id
    (fun z => z.2.IsInvertible) (fun z => ‖z.2.inverse‖)
    (fun W hW => continuousAt_snd.eventually (hi W hW).eventually_nhds)
    (fun W hW => (((hi W hW).contDiffAt_map_inverse (n := 0)).continuousAt.comp
      (continuousAt_snd (p := (p, W)))).norm)
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (hJ.nonempty.and hb)
  exact ⟨r, hr, M, hM, fun _ hx => h hx⟩

end Regularity

variable {f : E → F} {x y : E} {V : E →L[ℝ] F} {M r C : ℝ}

/-- Any solution of the Newton equation has error bounded by the inverse norm
bound times the model remainder. -/
theorem semismoothNewton_step_bound (hp : f p = 0) (hi : V.IsInvertible)
    (hM : ‖V.inverse‖ ≤ M) (hstep : V (y - x) = -f x) :
    dist y p ≤ M * ‖f x - f p - V (x - p)‖ := by
  have he : V (p - y) = f x - f p - V (x - p) := by
    rw [hp, sub_zero, ← neg_eq_iff_eq_neg.mpr hstep, ← map_neg, ← map_sub, neg_sub,
      sub_sub_sub_cancel_left]
  rw [dist_comm, dist_eq_norm, ← hi.inverse_apply_self (p - y), he]
  exact V.inverse.le_of_opNorm_le hM _

/-- An exact Newton trajectory records the chosen model at each index.
Choices need not be the same when an iterate is repeated. -/
structure IsSemismoothNewtonOrbit (f : E → F) (J : E → Set (E →L[ℝ] F))
    (x : ℕ → E) (V : ℕ → E →L[ℝ] F) : Prop where
  mem : ∀ k, V k ∈ J (x k)
  step : ∀ k, V k (x (k + 1) - x k) = -f (x k)

/-- On a positive-radius closed ball, each model is invertible and each step
at least halves the error. Nearer the center the factor is arbitrarily small. -/
structure SemismoothNewtonBall (f : E → F) (J : E → Set (E →L[ℝ] F))
    (p : E) (r : ℝ) : Prop where
  radius_pos : 0 < r
  root : f p = 0
  nonempty : ∀ ⦃x⦄, x ∈ closedBall p r → (J x).Nonempty
  isInvertible : ∀ ⦃x⦄, x ∈ closedBall p r → ∀ ⦃V⦄, V ∈ J x → V.IsInvertible
  dist_le_half : ∀ ⦃x⦄, x ∈ closedBall p r → ∀ ⦃V⦄, V ∈ J x → ∀ ⦃y⦄,
    V (y - x) = -f x → dist y p ≤ 1 / 2 * dist x p
  smallStep : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 p, ∀ V ∈ J x, ∀ y,
    V (y - x) = -f x → dist y p ≤ ε * dist x p

/-- A single quadratic coefficient works on the whole ball, for all models. -/
structure SemismoothNewtonQuadraticBall (f : E → F) (J : E → Set (E →L[ℝ] F))
    (p : E) (r C : ℝ) : Prop extends SemismoothNewtonBall f J p r where
  C_pos : 0 < C
  dist_le_sq : ∀ ⦃x⦄, x ∈ closedBall p r → ∀ ⦃V⦄, V ∈ J x → ∀ ⦃y⦄,
    V (y - x) = -f x → dist y p ≤ C * dist x p ^ 2

section Local

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Local superlinear Newton convergence for any regular family with uniform
little-o remainder at the root. See `SemismoothNewtonBall.superlinear`. -/
theorem semismoothNewton_local (hp : f p = 0) (hJ : IsNewtonFamilyAt J p)
    (hi : ∀ V ∈ J p, V.IsInvertible)
    (hrem : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 p, ∀ V ∈ J x,
      ‖f x - f p - V (x - p)‖ ≤ ε * ‖x - p‖) :
    ∃ r, SemismoothNewtonBall f J p r := by
  obtain ⟨s, hs, M, hM, hreg⟩ := newtonFamily_regular_near hJ hi
  have hmem := eventually_mem_set.mpr (closedBall_mem_nhds p hs)
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ x in 𝓝 p, ∀ V ∈ J x, ∀ y,
      V (y - x) = -f x → dist y p ≤ ε * dist x p := by
    filter_upwards [hmem, hrem (ε / M) (div_pos hε hM)] with x hx h
    intro V hV y hstep
    obtain ⟨hinv, hb⟩ := (hreg x hx).2 V hV
    refine (semismoothNewton_step_bound hp hinv hb hstep).trans ?_
    refine (mul_le_mul_of_nonneg_left (h V hV) hM.le).trans ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hM.ne', dist_eq_norm]
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (hmem.and (hsmall (1 / 2) (by norm_num)))
  exact ⟨r, hr, hp, fun x hx => (hreg x (h hx).1).1,
    fun x hx V hV => ((hreg x (h hx).1).2 V hV).1,
    fun _ hx V hV => (h hx).2 V hV, hsmall⟩

/-- A uniform quadratic remainder gives a quadratic error bound without any
additional little-o hypothesis. -/
theorem semismoothNewton_local_quadratic (hp : f p = 0) (hJ : IsNewtonFamilyAt J p)
    (hi : ∀ V ∈ J p, V.IsInvertible)
    (hrem : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 p, ∀ V ∈ J x,
      ‖f x - f p - V (x - p)‖ ≤ C * ‖x - p‖ ^ 2) :
    ∃ r C, SemismoothNewtonQuadraticBall f J p r C := by
  obtain ⟨s, hs, M, hM, hreg⟩ := newtonFamily_regular_near hJ hi
  obtain ⟨K, hK, hrem⟩ := hrem
  have hmem := eventually_mem_set.mpr (closedBall_mem_nhds p hs)
  have hsq : ∀ᶠ x in 𝓝 p, ∀ V ∈ J x, ∀ y,
      V (y - x) = -f x → dist y p ≤ M * K * dist x p ^ 2 := by
    filter_upwards [hmem, hrem] with x hx h
    intro V hV y hstep
    obtain ⟨hinv, hb⟩ := (hreg x hx).2 V hV
    refine (semismoothNewton_step_bound hp hinv hb hstep).trans ?_
    rw [mul_assoc, dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (h V hV) hM.le
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ x in 𝓝 p, ∀ V ∈ J x, ∀ y,
      V (y - x) = -f x → dist y p ≤ ε * dist x p := by
    have hcont : ContinuousAt (fun x => M * K * dist x p) p := by fun_prop
    filter_upwards [hsq, hcont.eventually_lt continuousAt_const
      (show M * K * dist p p < ε by simpa using hε)] with x hx h
    intro V hV y hstep
    refine (hx V hV y hstep).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.le dist_nonneg
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp
    (hmem.and (hsq.and (hsmall (1 / 2) (by norm_num))))
  exact ⟨r, M * K, ⟨hr, hp, fun x hx => (hreg x (h hx).1).1,
    fun x hx V hV => ((hreg x (h hx).1).2 V hV).1,
    fun _ hx V hV => (h hx).2.2 V hV, hsmall⟩, mul_pos hM hK,
    fun _ hx V hV => (h hx).2.1 V hV⟩

end Local

namespace SemismoothNewtonBall

variable (h : SemismoothNewtonBall f J p r)
include h

/-- The chosen model, not the family itself, determines a unique next point. -/
theorem existsUnique_step (hx : x ∈ closedBall p r) (hV : V ∈ J x) :
    ∃! y, V (y - x) = -f x := by
  have hi := h.isInvertible hx hV
  have he : V (x - V.inverse (f x) - x) = -f x := by
    rw [sub_sub_cancel_left, map_neg, hi.self_apply_inverse]
  exact ⟨_, he, fun _ hy => sub_left_inj.mp (hi.injective (hy.trans he.symm))⟩

/-- The ball is invariant under every allowed Newton step. -/
theorem step_mem (hx : x ∈ closedBall p r) (hV : V ∈ J x) (hstep : V (y - x) = -f x) :
    y ∈ closedBall p r :=
  mem_closedBall.mpr ((h.dist_le_half hx hV hstep).trans
    ((mul_le_of_le_one_left dist_nonneg (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans
      (mem_closedBall.mp hx)))

/-- Any prescribed selection, depending on the index and current point, gives
an orbit from every point of the ball. The selection outside the ball is irrelevant. -/
theorem exists_orbit_of_selection (hx : x ∈ closedBall p r) (A : ℕ → E → E →L[ℝ] F)
    (hA : ∀ k, ∀ z ∈ closedBall p r, A k z ∈ J z) :
    ∃ u : ℕ → E, u 0 = x ∧ IsSemismoothNewtonOrbit f J u (fun k => A k (u k)) := by
  let u : ℕ → E := Nat.rec x fun k z => z - (A k z).inverse (f z)
  have step (k : ℕ) (hk : u k ∈ closedBall p r) :
      A k (u k) (u (k + 1) - u k) = -f (u k) := by
    change A k (u k) (u k - (A k (u k)).inverse (f (u k)) - u k) = _
    rw [sub_sub_cancel_left, map_neg, (h.isInvertible hk (hA k _ hk)).self_apply_inverse]
  have mem (k : ℕ) : u k ∈ closedBall p r := by
    induction k with
    | zero => exact hx
    | succ k ih => exact h.step_mem ih (hA k _ ih) (step k ih)
  exact ⟨u, rfl, fun k => hA k _ (mem k), fun k => step k (mem k)⟩

/-- Local existence does not require that a selection be supplied. -/
theorem exists_orbit (hx : x ∈ closedBall p r) :
    ∃ (u : ℕ → E) (A : ℕ → E →L[ℝ] F), u 0 = x ∧ IsSemismoothNewtonOrbit f J u A := by
  choose! V hV using fun z (hz : z ∈ closedBall p r) => h.nonempty hz
  obtain ⟨u, hu, hstep⟩ := h.exists_orbit_of_selection hx (fun _ => V) (fun _ => hV)
  exact ⟨u, _, hu, hstep⟩

variable {u : ℕ → E} {A : ℕ → E →L[ℝ] F} (hu : IsSemismoothNewtonOrbit f J u A)
  (h₀ : u 0 ∈ closedBall p r)
include hu h₀

/-- Every orbit starting in the ball stays there. -/
theorem mem (k : ℕ) : u k ∈ closedBall p r := by
  induction k with
  | zero => exact h₀
  | succ k ih => exact h.step_mem ih (hu.mem k) (hu.step k)

/-- The geometric comparison gives convergence without requiring a fixed selection. -/
theorem tendsto : Tendsto u atTop (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_zero_of_le_geometric (q := 1 / 2) (C := dist (u 0) p) (by norm_num)
    (by norm_num) (fun _ => dist_nonneg) fun k => ?_
  exact le_geom (u := fun i => dist (u i) p) (by norm_num) k fun i _ =>
    h.dist_le_half (h.mem hu h₀ i) (hu.mem i) (hu.step i)

/-- The superlinear estimate also applies after a zero error. -/
theorem superlinear (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, dist (u (k + 1)) p ≤ ε * dist (u k) p := by
  filter_upwards [(h.tendsto hu h₀).eventually (h.smallStep ε hε)] with k hk
  exact hk _ (hu.mem k) _ (hu.step k)

/-- After reaching the root the orbit stays there, regardless of later choices. -/
theorem stays_at_root {n : ℕ} (hn : u n = p) (k : ℕ) (hk : n ≤ k) : u k = p := by
  induction k, hk using Nat.le_induction with
  | base => exact hn
  | succ k _ ih =>
    apply dist_le_zero.mp
    simpa [ih] using h.dist_le_half (h.mem hu h₀ k) (hu.mem k) (hu.step k)

end SemismoothNewtonBall

/-- The same quadratic bound holds at every index of every allowed orbit. -/
theorem SemismoothNewtonQuadraticBall.dist_succ_le_sq (h : SemismoothNewtonQuadraticBall f J p r C)
    {u : ℕ → E} {A : ℕ → E →L[ℝ] F} (hu : IsSemismoothNewtonOrbit f J u A)
    (h₀ : u 0 ∈ closedBall p r) (k : ℕ) :
    dist (u (k + 1)) p ≤ C * dist (u k) p ^ 2 :=
  h.dist_le_sq (h.mem hu h₀ k) (hu.mem k) (hu.step k)

end Optimlib
