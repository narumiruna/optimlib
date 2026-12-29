module

public import Optimlib.Algorithm.GradientMapping

@[expose] public section

set_option autoImplicit false

open scoped NNReal RealInnerProductSpace
open Finset

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

def ProximalModelAccepts (f : H → ℝ) (g : H → EReal) (y : H) (m : ℝ) : Prop :=
  let z := proximalGradientStep f g (1 / m) y
  f z ≤ f y + ⟪gradient f y, z - y⟫ + m * ‖z - y‖ ^ 2 / 2

structure ProximalBacktrackingStep (f : H → ℝ) (g : H → EReal) (β m : ℝ) (y : H)
    (j : ℕ) (m' : ℝ) (z : H) : Prop where
  least : IsLeast {i : ℕ | ProximalModelAccepts f g y (m * β ^ i)} j
  curvature : m' = m * β ^ j
  update : z = proximalGradientStep f g (1 / m') y

structure ProximalBacktracking (f : H → ℝ) (g : H → EReal) (β : ℝ) (M : ℕ → ℝ)
    (y x : ℕ → H) (j : ℕ → ℕ) : Prop where
  one_lt : 1 < β
  initial_pos : 0 < M 0
  step : ∀ k, ProximalBacktrackingStep f g β (M k) (y k) (j k) (M (k + 1)) (x (k + 1))

noncomputable def proximalRejectionLimit (β m : ℝ) (L : ℝ≥0) : ℕ :=
  sInf {i : ℕ | (L : ℝ) ≤ m * β ^ i}

variable {f : H → ℝ} {g : H → EReal} {β m m' : ℝ} {L : ℝ≥0} {u y z : H}

theorem proximalRejectionLimit_spec (hβ : 1 < β) (hm : 0 < m) (L : ℝ≥0) :
    IsLeast {i : ℕ | (L : ℝ) ≤ m * β ^ i} (proximalRejectionLimit β m L) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((L : ℝ) / m) hβ
  exact ⟨Nat.sInf_mem ⟨n, ((div_lt_iff₀' hm).mp hn).le⟩, fun _ hi => Nat.sInf_le hi⟩

theorem proximalModelAccepts_of_le (hd : Differentiable ℝ f)
    (hlip : LipschitzWith L (gradient f)) (hL : (L : ℝ) ≤ m) :
    ProximalModelAccepts f g y m := by
  let z := proximalGradientStep f g (1 / m) y
  have h := descent_lemma (x := y) (y := z) (fun a _ => hd a) hlip.lipschitzOnWith
  unfold ProximalModelAccepts
  linarith only [h, mul_le_mul_of_nonneg_right hL (sq_nonneg ‖z - y‖)]

theorem existsUnique_proximalBacktrackingIndex (hd : Differentiable ℝ f)
    (hlip : LipschitzWith L (gradient f)) (hβ : 1 < β) (hm : 0 < m) (y : H) :
    ∃! j, IsLeast {i : ℕ | ProximalModelAccepts f g y (m * β ^ i)} j := by
  have h : {i : ℕ | ProximalModelAccepts f g y (m * β ^ i)}.Nonempty :=
    ⟨_, proximalModelAccepts_of_le hd hlip (proximalRejectionLimit_spec hβ hm L).1⟩
  have hs : IsLeast _ _ := ⟨Nat.sInf_mem h, fun _ hi => Nat.sInf_le hi⟩
  exact ⟨_, hs, fun _ hj => hj.unique hs⟩

theorem exists_proximalBacktrackingStep (hd : Differentiable ℝ f)
    (hlip : LipschitzWith L (gradient f)) (hβ : 1 < β) (hm : 0 < m) (y : H) :
    ∃ j m' z, ProximalBacktrackingStep f g β m y j m' z := by
  obtain ⟨j, hj, _⟩ := existsUnique_proximalBacktrackingIndex (g := g) hd hlip hβ hm y
  exact ⟨j, _, _, hj, rfl, rfl⟩

theorem ProximalBacktrackingStep.unique {i j : ℕ} {m'' : ℝ} {w : H}
    (h : ProximalBacktrackingStep f g β m y i m' z)
    (h' : ProximalBacktrackingStep f g β m y j m'' w) : i = j ∧ m' = m'' ∧ z = w := by
  have hij := h.least.unique h'.least
  have he : m' = m'' := by rw [h.curvature, h'.curvature, hij]
  exact ⟨hij, he, by rw [h.update, h'.update, he]⟩

theorem ProximalBacktrackingStep.pos {i : ℕ} (h : ProximalBacktrackingStep f g β m y i m' z)
    (hβ : 1 < β) (hm : 0 < m) : 0 < m' := by
  rw [h.curvature]
  exact mul_pos hm (pow_pos (zero_lt_one.trans hβ) _)

theorem ProximalModelAccepts.step_le (h : ProximalModelAccepts f g y m)
    (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f) (hg : IsProperFunction g)
    (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g) (hm : 0 < m)
    (hu : u ∈ effectiveDomain g) :
    let z := proximalGradientStep f g (1 / m) y
    compositeValue f g z - compositeValue f g u ≤ m * (‖y - u‖ ^ 2 - ‖z - u‖ ^ 2) / 2 := by
  let z := proximalGradientStep f g (1 / m) y
  have hs := gradientMapping_sub_gradient_mem_convexSubdiff (f := f) hg hgc hgl
    (one_div_pos.mpr hm) y
  have hsub := hs.2.2 u
  rw [← hg.coe_toReal hs.1, ← hg.coe_toReal hu, ← EReal.coe_add, EReal.coe_le_coe_iff,
    inner_sub_left, gradientMapping, inv_div, div_one, real_inner_smul_left,
    ← neg_sub _ y, inner_neg_left] at hsub
  have hl := add_inner_gradient_le_of_convexOn hc (Set.mem_univ y) (Set.mem_univ u) (hd y)
  unfold ProximalModelAccepts at h
  dsimp only [compositeValue] at h ⊢
  rw [norm_sub_rev y u, norm_sub_rev z u, ← sub_add_sub_cancel u z y, add_comm (u - z),
    norm_add_sq_real]
  simp only [inner_sub_right] at hsub hl h ⊢
  linarith only [hsub, hl, h]

namespace ProximalBacktracking

variable {M : ℕ → ℝ} {y x : ℕ → H} {j : ℕ → ℕ} (h : ProximalBacktracking f g β M y x j)
include h

theorem pos (k : ℕ) : 0 < M k := by
  induction k with
  | zero => exact h.initial_pos
  | succ k ih => exact (h.step k).pos h.one_lt ih

theorem mono : Monotone M := by
  apply monotone_nat_of_le_succ
  intro k
  rw [(h.step k).curvature]
  exact le_mul_of_one_le_right (h.pos k).le (one_le_pow₀ h.one_lt.le)

theorem mem (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g))
    (hgl : LowerSemicontinuous g) {k : ℕ} (hk : 0 < k) : x k ∈ effectiveDomain g := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [(h.step i).update]
  exact proximalGradientStep_mem hg hgc hgl (one_div_pos.mpr (h.pos _)) _

theorem step_le (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g))
    (hgl : LowerSemicontinuous g) (hu : u ∈ effectiveDomain g) (k : ℕ) :
    compositeValue f g (x (k + 1)) - compositeValue f g u ≤
      M (k + 1) * (‖y k - u‖ ^ 2 - ‖x (k + 1) - u‖ ^ 2) / 2 := by
  have ha : ProximalModelAccepts f g (y k) (M (k + 1)) := by
    rw [(h.step k).curvature]
    exact (h.step k).least.1
  rw [(h.step k).update]
  exact ha.step_le hc hd hg hgc hgl (h.pos _) hu

theorem curvature_eq (N : ℕ) : M N = M 0 * β ^ (∑ k ∈ range N, j k) := by
  induction N with
  | zero => simp
  | succ N ih => rw [(h.step N).curvature, ih, sum_range_succ, pow_add, mul_assoc]

variable (hd : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f))
include hd hlip

theorem rejected_le (N : ℕ) : ∑ k ∈ range N, j k ≤ proximalRejectionLimit β (M 0) L := by
  let J := proximalRejectionLimit β (M 0) L
  induction N with
  | zero => simp
  | succ N ih =>
    let a := ∑ k ∈ range N, j k
    have hL : (L : ℝ) ≤ M N * β ^ (J - a) := by
      rw [h.curvature_eq N, mul_assoc, ← pow_add, Nat.add_sub_of_le ih]
      exact (proximalRejectionLimit_spec h.one_lt h.initial_pos L).1
    have hj : j N ≤ J - a := (h.step N).least.2 (proximalModelAccepts_of_le hd hlip hL)
    rw [sum_range_succ]
    exact (Nat.add_le_add_left hj a).trans_eq (Nat.add_sub_of_le ih)

theorem trials_le (N : ℕ) : ∑ k ∈ range N, (j k + 1) ≤ N + proximalRejectionLimit β (M 0) L := by
  simpa [sum_add_distrib, add_comm] using Nat.add_le_add_right (h.rejected_le hd hlip N) N

theorem fixed (hL : (L : ℝ) ≤ M 0) (k : ℕ) : M k = M 0 := by
  have hJ : proximalRejectionLimit β (M 0) L ≤ 0 :=
    (proximalRejectionLimit_spec h.one_lt h.initial_pos L).2 (by simpa using hL)
  rw [h.curvature_eq, Nat.eq_zero_of_le_zero ((h.rejected_le hd hlip k).trans hJ),
    pow_zero, mul_one]

theorem upper (k : ℕ) : M k ≤ max (M 0) (β * L) := by
  have hs := proximalRejectionLimit_spec h.one_lt h.initial_pos L
  rw [h.curvature_eq k]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one_lt.le (h.rejected_le hd hlip k))
    h.initial_pos.le).trans ?_
  generalize proximalRejectionLimit β (M 0) L = n at hs ⊢
  cases n with
  | zero => simp
  | succ n =>
    have hn : M 0 * β ^ n < L := lt_of_not_ge fun hL => (Nat.not_succ_le_self n) (hs.2 hL)
    rw [pow_succ, ← mul_assoc, mul_comm _ β]
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left hn.le (zero_le_one.trans h.one_lt.le))

end ProximalBacktracking

end Optimlib
