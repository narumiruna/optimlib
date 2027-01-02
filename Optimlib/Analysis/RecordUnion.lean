module

public import Optimlib.Analysis.RecordKeys
public import Optimlib.Analysis.RecordLoss
public import Optimlib.Analysis.RecordSum
import Optimlib.Analysis.FiniteCover

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RecordPrecision

open Finset Real ProfileRecord
open scoped BigOperators Classical

variable {Ω ι κ ρ : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [Fintype ρ]

local notation "X" => EuclideanSpace ℝ ι
local notation "Y" => EuclideanSpace ℝ κ

def AtKey (m : ℕ) (W R B ξ : ℝ) (x : X) (y : Y) (v : EuclideanSpace ℝ ρ)
    (i : ℕ × ℕ × ℕ) : Prop :=
  let T := horizon m B ξ
  let F := jointF W R x y
  F T < ξ * m ∧ ∃ E, key i.1 E = i ∧ Scheduled W R B (log (log m)) (log m) (exponent m)
    (ξ * m) T i.1 F (jointG W R x y) v E

structure Estimates (n m : ℕ) (W R B C ξ a : ℝ) (pair : Ω → X → Y → Prop) : Prop where
  first : ∀ i ∈ keys m (horizon m B ξ) W (ξ * m),
    (𝔼 u, if ∃ x y, pair u x y ∧ AtKey m W R B ξ x y x i then (1 : ℝ) else 0) ≤
      term n m i.2.1 0 W a ξ B C
  second : ∀ i ∈ keys m (horizon m B ξ) W (ξ * m),
    (𝔼 u, if ∃ x y, pair u x y ∧ AtKey m W R B ξ x y y i then (1 : ℝ) else 0) ≤
      ∑ J ∈ range (n ^ 2 + 1), term n m i.2.1 J W a ξ B C

variable {n m : ℕ} {W R B C ξ a : ℝ} {pair : Ω → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → Prop}

private theorem expect_union_le (event left right : Ω → Prop) [DecidablePred event] [DecidablePred left]
    [DecidablePred right] (hl hr : ℝ)
    (h : ∀ u, event u → left u ∨ right u)
    (h₁ : (𝔼 u, if left u then (1 : ℝ) else 0) ≤ hl)
    (h₂ : (𝔼 u, if right u then (1 : ℝ) else 0) ≤ hr) :
    (𝔼 u, if event u then (1 : ℝ) else 0) ≤ hl + hr := by
  have hs := add_le_add h₁ h₂
  rw [← expect_add_distrib] at hs
  refine (expect_le_expect fun u _ => ?_).trans hs
  by_cases he : event u
  · rcases h u he with hu | hu <;> simp [he, hu] <;> split <;> simp
  · simp only [ite_eq_right he]; split <;> split <;> norm_num

theorem Estimates.expect_le (h : Estimates n m W R B C ξ a pair) (hp : Parameters m B C ξ)
    (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2) (hw : (n : ℝ) ^ 100000 ≤ W) (hB : B ≤ m)
    (hK : 4 ≤ ξ * m) (ha : 0 ≤ a) (hwa : (n : ℝ) ^ (1000 * (a + 3)) ≤ W)
    (hx : (a + 3) * ξ ≤ 0.004) (hb : (a + 3) / (C * B) ≤ 0.004)
    (high : (𝔼 u, if ∃ x y, pair u x y ∧ HighCost W R (ξ * m) (horizon m B ξ) x ∧
      HighCost W R (ξ * m) (horizon m B ξ) y then (1 : ℝ) else 0) ≤ W ^ (-(ξ * m) / 2))
    (event : Ω → Prop) [DecidablePred event]
    (hpair : ∀ u, event u → ∃ x y, pair u x y ∧ Alternatives W R B (log (log m)) (log m)
      (exponent m) (ξ * m) (horizon m B ξ) x y) :
    (𝔼 u, if event u then (1 : ℝ) else 0) ≤ W ^ (-(ξ / 4) * m) := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hW : 1 < W := lt_of_lt_of_le one_lt_two
    (hn'.trans ((le_self_pow₀ (one_le_two.trans hn') (by decide)).trans hw))
  have hW₀ := zero_lt_one.trans hW
  have hB₀ : 0 ≤ B := by linarith only [hp.budget]
  have hC₀ := zero_le_one.trans hp.base
  have hξ : 0 ≤ ξ := (pos_of_mul_pos_left (by linarith only [hK] : 0 < ξ * m)
    (Nat.cast_nonneg m)).le
  have hm : 1 ≤ (m : ℝ) := by
    linarith only [hK, mul_le_mul_of_nonneg_right hp.small (Nat.cast_nonneg m)]
  let I := keys m (horizon m B ξ) W (ξ * m)
  let left (i : I) (u : Ω) := ∃ x y, pair u x y ∧ AtKey m W R B ξ x y x i
  let right (i : I) (u : Ω) := ∃ x y, pair u x y ∧ AtKey m W R B ξ x y y i
  let both (i : I) (u : Ω) := left i u ∨ right i u
  have hside (i : I) : (𝔼 u, if both i u then (1 : ℝ) else 0) ≤ 2 * W ^ (-(0.01 * (m : ℝ))) := by
    have he : 1 ≤ (i.val.2.1 : ℝ) := by
      exact_mod_cast (mem_Ico.mp (mem_product.mp (mem_product.mp i.property).2).1).1
    have hs := sum_term_le hn hm he hW.le ha hwa hξ hB₀ hC₀ hx hb
    rw [two_mul]
    refine expect_union_le (both i) (left i) (right i) _ _ (fun _ => id) ?_ ((h.second _ i.property).trans hs)
    refine (h.first _ i.property).trans ?_
    simpa only [Nat.cast_zero] using (single_le_sum (f := fun J : ℕ =>
      term n m i.val.2.1 J W a ξ B C) (fun _ _ => by unfold term; positivity)
        (mem_range.mpr (Nat.succ_pos (n ^ 2)))).trans hs
  have hk := mul_le_mul_of_nonneg_right hp.small (Nat.cast_nonneg m)
  refine le_trans ?_ (sum_le hp hn hd hw hB hK)
  refine expect_union_le event _ (fun u => ∃ i, both i u) _ _ ?_ high ?_
  · intro u hu
    obtain ⟨x, y, hxy, hcases⟩ := hpair u hu
    rcases hcases with hhigh | ⟨hf, A, (⟨E, hs⟩ | ⟨E, hs⟩)⟩
    · exact .inl ⟨x, y, hxy, hhigh⟩
    · exact .inr ⟨⟨_, hs.key_mem hW hk⟩, .inl ⟨x, y, hxy, hf, E, rfl, hs⟩⟩
    · exact .inr ⟨⟨_, hs.key_mem hW hk⟩, .inr ⟨x, y, hxy, hf, E, rfl, hs⟩⟩
  · refine (expect_le_of_finite_cover (fun u => ∃ i, both i u) both (fun _ => id) hside).trans ?_
    rw [Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right (keys_card _ _ _ _ hW₀.le) (by positivity)

end Optimlib.RecordPrecision
