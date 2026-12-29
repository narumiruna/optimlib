module

public import Optimlib.Algorithm.AcceleratedGradient
public import Optimlib.Algorithm.ProximalBacktracking

@[expose] public section

set_option autoImplicit false

open scoped NNReal

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {x : ℕ → H} {p : H} {M : ℕ → ℝ}

private theorem extrapolate_norm_sq (x y p : H) (s : ℝ) :
    ‖x - p + s • (y - x)‖ ^ 2 =
      s * (‖y - p‖ ^ 2 + (s - 1) * ‖y - x‖ ^ 2) - (s - 1) * ‖x - p‖ ^ 2 := by
  rw [show y - p = x - p + (y - x) by abel, norm_add_sq_real, norm_add_sq_real,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
  ring

private theorem potential_le_of_comparison {F : H → ℝ} {D : Set H}
    (hp : p ∈ minimizers F D) (hx : ∀ i, x (i + 1) ∈ D)
    (hm : ∀ i, 0 < M i) (hmono : Monotone M)
    (hstep : ∀ u ∈ D, ∀ k, F (x (k + 1)) - F u ≤
      M (k + 1) * (‖acceleratedExtrapolate x k - u‖ ^ 2 - ‖x (k + 1) - u‖ ^ 2) / 2)
    (k : ℕ) :
    acceleratedPotential F (1 / M (k + 1)) x p (k + 1) ≤
      acceleratedPotential F (1 / M k) x p k := by
  have hcomp (u : H) (hu : u ∈ D) :
      2 * (1 / M (k + 1)) * (F (x (k + 1)) - F u) ≤
        ‖acceleratedExtrapolate x k - u‖ ^ 2 - ‖x (k + 1) - u‖ ^ 2 := by
    have h := hm (k + 1)
    field_simp
    linarith only [hstep u hu k]
  have h₁ := hcomp p hp.1
  cases k with
  | zero =>
    rw [acceleratedExtrapolate_zero] at h₁
    simpa [acceleratedPotential] using le_sub_iff_add_le.mp h₁
  | succ i =>
    let s := (((i + 1 : ℕ) : ℝ) + 2) / 2
    have hs : 0 < s := by unfold s; positivity
    have hs' : 0 ≤ s - 1 := by
      unfold s
      linarith [Nat.cast_nonneg (α := ℝ) (i + 1)]
    have h₂ := hcomp _ (hx i)
    have h := mul_le_mul_of_nonneg_left
      (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hs')) hs.le
    have hy : s • (acceleratedExtrapolate x (i + 1) - x (i + 1)) =
        ((i : ℝ) / 2) • (x (i + 1) - x i) := by
      rw [acceleratedExtrapolate, add_sub_cancel_left, smul_smul, Nat.add_sub_cancel]
      congr 1
      unfold s
      field_simp
      push_cast
      ring
    have hgap := sub_nonneg.mpr (isMinOn_iff.mp hp.2 _ (hx i))
    calc
      _ ≤ acceleratedPotential F (1 / M (i + 1 + 1)) x p (i + 1) := by
        rw [acceleratedPotential, acceleratedPotential, ← hy, extrapolate_norm_sq,
          show ((↑(i + 1 : ℕ) : ℝ) / 2) = s - 1 by unfold s; ring]
        have hz := extrapolate_norm_sq (x (i + 1)) (x (i + 1 + 1)) p s
        rw [show x (i + 1) - p + s • (x (i + 1 + 1) - x (i + 1)) =
            x (i + 1 + 1) - p + (s - 1) • (x (i + 1 + 1) - x (i + 1)) by
          rw [sub_smul, one_smul]; abel] at hz
        rw [hz]
        simp only [s, Nat.cast_add, Nat.cast_one] at h ⊢
        linarith only [h, mul_nonneg (one_div_pos.mpr (hm (i + 1 + 1))).le hgap]
      _ ≤ _ := by
        rw [acceleratedPotential, acceleratedPotential]
        have ht := one_div_le_one_div_of_le (hm (i + 1)) (hmono (Nat.le_succ (i + 1)))
        apply add_le_add_left
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht zero_le_two) (sq_nonneg _)) hgap

variable [FiniteDimensional ℝ H] {f : H → ℝ} {g : H → EReal}
  {L : ℝ≥0} {β m : ℝ} {j : ℕ → ℕ}

theorem exists_backtrackingFISTA (hd : Differentiable ℝ f)
    (hlip : LipschitzWith L (gradient f)) (hβ : 1 < β) (hm : 0 < m) (x₀ : H) :
    ∃ (M : ℕ → ℝ) (x : ℕ → H) (j : ℕ → ℕ), M 0 = m ∧ x 0 = x₀ ∧
      ProximalBacktracking f g β M (acceleratedExtrapolate x) x j := by
  choose r a z hs using fun (b : {b : ℝ // 0 < b}) (y : H) =>
    exists_proximalBacktrackingStep (g := g) hd hlip hβ b.property y
  let S := {b : ℝ // 0 < b} × H × H × ℕ
  let base (k : ℕ) (s : S) := s.2.1 + (((k : ℝ) - 1) / (k + 2)) • (s.2.1 - s.2.2.1)
  let state : ℕ → S := Nat.rec (⟨m, hm⟩, x₀, x₀, 0) fun k s =>
    let y := base k s
    (⟨a s.1 y, (hs s.1 y).pos hβ s.1.property⟩, z s.1 y, s.2.1, r s.1 y)
  let x (k : ℕ) := (state k).2.1
  refine ⟨fun k => (state k).1.val, x, fun k => (state (k + 1)).2.2.2, rfl, rfl,
    hβ, hm, fun k => ?_⟩
  have hprev : x (k - 1) = (state k).2.2.1 := by cases k <;> rfl
  rw [acceleratedExtrapolate, hprev]
  exact hs (state k).1 (base k (state k))

namespace ProximalBacktracking

variable (h : ProximalBacktracking f g β M (acceleratedExtrapolate x) x j)
  (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
  (hlip : LipschitzWith L (gradient f)) (hg : IsProperFunction g)
  (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
  (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g)) {k : ℕ}

include h hd

include hlip in
theorem fista_eq_acceleratedProximalGradient (hL : (L : ℝ) ≤ M 0) :
    x = acceleratedProximalGradient f g (1 / M 0) (x 0) := by
  apply (existsUnique_acceleratedProximalGradient f g (1 / M 0) (x 0)).unique
  · refine ⟨rfl, fun i => ?_⟩
    simpa only [h.fixed hd hlip hL (i + 1), proximalGradientStep] using (h.step i).update
  · exact ⟨rfl, acceleratedProximalGradient_succ _ _ _ _⟩

include hc hg hgc hgl hp

theorem fista_potential_le (k : ℕ) :
    acceleratedPotential (compositeValue f g) (1 / M (k + 1)) x p (k + 1) ≤
      acceleratedPotential (compositeValue f g) (1 / M k) x p k :=
  potential_le_of_comparison hp (fun i => h.mem hg hgc hgl (Nat.succ_pos i))
    h.pos h.mono (fun _ hu => h.step_le hc hd hg hgc hgl hu) k

theorem fista_gap_le (hk : 0 < k) :
    compositeValue f g (x k) - compositeValue f g p ≤
      2 * M k * ‖x 0 - p‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  have hanti : Antitone fun i => acceleratedPotential (compositeValue f g) (1 / M i) x p i :=
    antitone_nat_of_succ_le (h.fista_potential_le hc hd hg hgc hgl hp)
  have hm := h.pos k
  have h := hanti (Nat.zero_le k)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  dsimp only [acceleratedPotential] at h
  have h' := (le_add_of_nonneg_right (sq_nonneg _)).trans h
  field_simp at h'
  rw [le_div_iff₀ (by positivity), Nat.cast_succ]
  linarith only [h']

include hlip

theorem fista_gap_le_uniform (hk : 0 < k) :
    compositeValue f g (x k) - compositeValue f g p ≤
      2 * max (M 0) (β * L) * ‖x 0 - p‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  refine (h.fista_gap_le hc hd hg hgc hgl hp hk).trans ?_
  gcongr
  exact h.upper hd hlip k

theorem fista_gap_le_epsilon (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    (hcount : √(2 * max (M 0) (β * L) * ‖x 0 - p‖ ^ 2 / ε) ≤ (k : ℝ) + 1) :
    compositeValue f g (x k) - compositeValue f g p ≤ ε := by
  refine (h.fista_gap_le_uniform hc hd hlip hg hgc hgl hp hk).trans ?_
  rw [div_le_iff₀ (by positivity)]
  exact (div_le_iff₀' hε).mp (Real.sqrt_le_iff.mp hcount).2

end ProximalBacktracking

end Optimlib
