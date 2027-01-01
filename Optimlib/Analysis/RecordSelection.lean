module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

set_option autoImplicit false

noncomputable section

open Finset Real

namespace Optimlib.RecordSelection

def runningMax (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => max (runningMax f t) (f (t + 1))

def clip (B r : ℝ) : ℝ := min (2 * B) (max B r)

def charge (f : ℕ → ℝ) (B : ℝ) (t : ℕ) : ℝ :=
  clip B (runningMax f t) - clip B (runningMax f (t - 1))

def chargedTimes (f : ℕ → ℝ) (B : ℝ) (T : ℕ) : Finset ℕ :=
  (Ioc 0 T).filter fun t => 0 < charge f B t

def group (S : Finset ℕ) (rank : ℕ → ℕ) (side : ℕ → Bool) (key : ℕ × Bool) : Finset ℕ :=
  S.filter fun t => (rank t, side t) = key

def score (G : ℕ → ℝ) (p : ℝ) (t : ℕ) : ℝ := t / (G t) ^ p

variable {f : ℕ → ℝ} {B H z : ℝ} {s t T : ℕ}

theorem runningMax_mono (f : ℕ → ℝ) : Monotone (runningMax f) :=
  monotone_nat_of_le_succ fun t => by rw [runningMax]; exact le_max_left _ _

theorem le_runningMax (f : ℕ → ℝ) (ht : 0 < t) : f t ≤ runningMax f t := by
  cases t with
  | zero => exact (lt_irrefl _ ht).elim
  | succ t => rw [runningMax]; exact le_max_right _ _

theorem charge_nonneg (f : ℕ → ℝ) (B : ℝ) (t : ℕ) : 0 ≤ charge f B t := by
  exact sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl
    (runningMax_mono f (Nat.sub_le t 1))))

theorem sum_charge (f : ℕ → ℝ) (B : ℝ) (hst : s ≤ t) :
    ∑ i ∈ Ioc s t, charge f B i = clip B (runningMax f t) - clip B (runningMax f s) := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    rw [sum_Ioc_succ_top hst, ih, charge, Nat.add_sub_cancel]
    ring

theorem sum_chargedTimes (hB : 0 < B) (hT : 2 * B ≤ runningMax f T) :
    ∑ i ∈ chargedTimes f B T, charge f B i = B := by
  calc
    _ = ∑ i ∈ Ioc 0 T, charge f B i := by
      refine sum_subset (filter_subset _ _) fun i hi h => ?_
      exact le_antisymm (not_lt.mp fun hpos => h (mem_filter.mpr ⟨hi, hpos⟩))
        (charge_nonneg f B i)
    _ = B := by
      rw [sum_charge f B (Nat.zero_le T), runningMax, clip, clip,
        min_eq_left (hT.trans (le_max_right _ _)), max_eq_left hB.le, min_eq_right (by linarith)]
      ring

theorem sum_charge_le_sub (hst : s ≤ t) {S : Finset ℕ} (hS : S ⊆ Ioc s t) :
    ∑ i ∈ S, charge f B i ≤ runningMax f t - runningMax f s := by
  refine (sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => charge_nonneg f B i)).trans ?_
  rw [sum_charge f B hst, clip, clip]
  have h := runningMax_mono f hst
  rcases le_total (max B (runningMax f s)) (2 * B) with hs | hs
  · rw [min_eq_right hs]
    have hu := min_le_right (2 * B) (max B (runningMax f t))
    rcases le_total B (runningMax f t) with ht | ht
    · rw [max_eq_right ht] at hu ⊢
      exact sub_le_sub hu (le_max_right _ _)
    · rw [max_eq_left ht] at hu ⊢
      linarith [le_max_left B (runningMax f s)]
  · rw [min_eq_left hs, min_eq_left (hs.trans (max_le_max le_rfl h)), sub_self]
    exact sub_nonneg.mpr h

theorem strict_record (hB : 0 < B) (ht : t ∈ chargedTimes f B T)
    (hstep : f t ≤ runningMax f (t - 1) + B) :
    runningMax f (t - 1) < runningMax f t ∧ runningMax f t = f t ∧
      B ≤ runningMax f t ∧ runningMax f t ≤ 3 * B := by
  obtain ⟨hit, hc⟩ := mem_filter.mp ht
  have hclip := sub_pos.mp hc
  unfold clip at hclip
  have hlt : runningMax f (t - 1) < runningMax f t := by
    exact lt_of_not_ge fun h => hclip.not_ge (min_le_min le_rfl (max_le_max le_rfl h))
  have hprev : runningMax f (t - 1) < 2 * B := by
    by_contra! h
    rw [min_eq_left (h.trans (le_max_right _ _))] at hclip
    exact hclip.not_ge (min_le_left _ _)
  have hrec : runningMax f t = f t := by
    have hpos := (mem_Ioc.mp hit).1
    cases t with
    | zero => exact (lt_irrefl _ hpos).elim
    | succ t =>
      rw [Nat.add_sub_cancel, runningMax] at hlt
      rw [runningMax, max_eq_right ((lt_max_iff.mp hlt).resolve_left (lt_irrefl _)).le]
  refine ⟨hlt, hrec, ?_, by linarith⟩
  by_contra! h
  rw [max_eq_left h.le] at hclip
  exact hclip.not_ge ((min_le_right _ _).trans (le_min (by linarith) (le_max_left _ _)))

private theorem harmonic_bound (n : ℕ) :
    ∑ i ∈ Icc 1 n, 1 / (i : ℝ) ≤ 1 + log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos n), Nat.cast_succ]
    by_cases hn : n = 0
    · simp [hn]
    have hp : 0 < (n : ℝ) := by positivity
    have h := log_le_sub_one_of_pos (show 0 < (n : ℝ) / (n + 1) by positivity)
    rw [log_div (by positivity) (by positivity)] at h
    have he : (n : ℝ) / (n + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by field_simp; ring
    rw [he] at h
    linarith

theorem exists_heavy_group {S : Finset ℕ} {rank : ℕ → ℕ} (side : ℕ → Bool)
    {w : ℕ → ℝ} (hB : 0 < B) (hH : 2 ≤ H) (hz : 0 < z) (hlog : log z ≤ H)
    (hsum : B ≤ ∑ i ∈ S, w i) (hrank : ∀ i ∈ S, 0 < rank i ∧ (rank i : ℝ) < z / H) :
    ∃ key : ℕ × Bool, 0 < key.1 ∧ B / (10 * (key.1 : ℝ) * H) ≤
      ∑ i ∈ group S rank side key, w i := by
  have hH' : 0 < H := by linarith
  let n := ⌊z⌋₊
  have hn : log n ≤ H := by
    by_cases h : n = 0
    · simp only [h, Nat.cast_zero, log_zero]; linarith
    exact (log_le_log (by positivity) (Nat.floor_le hz.le)).trans hlog
  have hmap : ∀ i ∈ S, (rank i, side i) ∈ Icc 1 n ×ˢ (univ : Finset Bool) := by
    intro i hi
    obtain ⟨hpos, hsmall⟩ := hrank i hi
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hpos, Nat.le_floor
      (hsmall.le.trans (div_le_self hz.le (by linarith)))⟩, mem_univ _⟩
  by_contra! hc
  have h1 : B ≤ ∑ e ∈ Icc 1 n, 2 * B / (10 * H) * (1 / (e : ℝ)) := by
    refine hsum.trans ?_
    rw [← sum_fiberwise_of_maps_to hmap w, sum_product]
    refine sum_le_sum fun e he => ?_
    rw [Fintype.sum_bool]
    have hpos : 0 < e := (mem_Icc.mp he).1
    have heq : 2 * B / (10 * H) * (1 / (e : ℝ)) = 2 * (B / (10 * (e : ℝ) * H)) := by
      field_simp
    rw [heq, two_mul]
    exact add_le_add (hc (e, true) hpos).le (hc (e, false) hpos).le
  rw [← mul_sum] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (harmonic_bound n) (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h2
  nlinarith [mul_le_mul_of_nonneg_left hn hB.le]

variable {rank : ℕ → ℕ} {side : ℕ → Bool} {G F β : ℕ → ℝ} {p K ν : ℝ}

theorem exists_last_charged (side : ℕ → Bool) (hB : 0 < B) (hH : 2 ≤ H)
    (hz : 0 < z) (hlog : log z ≤ H) (hT : 2 * B ≤ runningMax f T)
    (hrank : ∀ i ∈ chargedTimes f B T, 0 < rank i) :
    ∃ A ∈ chargedTimes f B T,
      (∀ i ∈ group (chargedTimes f B T) rank side (rank A, side A), i ≤ A) ∧
      ((rank A : ℝ) < z / H → B / (10 * (rank A : ℝ) * H) ≤
        ∑ i ∈ group (chargedTimes f B T) rank side (rank A, side A), charge f B i) := by
  let S := chargedTimes f B T
  have hkey : ∃ k : ℕ × Bool, (group S rank side k).Nonempty ∧
      ((k.1 : ℝ) < z / H → B / (10 * (k.1 : ℝ) * H) ≤
        ∑ i ∈ group S rank side k, charge f B i) := by
    by_cases h : ∃ i ∈ S, z / H ≤ (rank i : ℝ)
    · obtain ⟨i, hi, hlarge⟩ := h
      exact ⟨(rank i, side i), ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩, fun hs => (hlarge.not_gt hs).elim⟩
    push Not at h
    obtain ⟨k, hk, hsum⟩ := exists_heavy_group side hB hH hz hlog
      (sum_chargedTimes hB hT).ge (fun i hi => ⟨hrank i hi, h i hi⟩)
    refine ⟨k, ?_, fun _ => hsum⟩
    have hH' : 0 < H := by linarith
    exact nonempty_of_sum_ne_zero (lt_of_lt_of_le (by positivity) hsum).ne'
  obtain ⟨k, hk, hsum⟩ := hkey
  let A := (group S rank side k).max' hk
  obtain ⟨hA, heq⟩ := mem_filter.mp (max'_mem (group S rank side k) hk)
  refine ⟨A, hA, ?_⟩
  change (rank A, side A) = k at heq
  rw [show rank A = k.1 from congrArg Prod.fst heq, show side A = k.2 from congrArg Prod.snd heq]
  exact ⟨fun i hi => le_max' _ i hi, hsum⟩

theorem score_step (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hmono : MonotoneOn G (Set.Ioc 0 T)) (hG : ∀ i ∈ Ioc 0 T, 0.03 ≤ G i)
    (ht : t ∈ Ioc 0 T) :
    score G p t ≤ runningMax (score G p) (t - 1) + 1 / (0.03 : ℝ) ^ 2 := by
  have hp₀ : 0 < p := by linarith
  have htG := hG t ht
  have htG' : 0 < G t := by linarith
  have hpow : (0.03 : ℝ) ^ 2 ≤ G t ^ p := by
    rw [← Real.rpow_two]
    exact (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp').trans
      (rpow_le_rpow (by norm_num) htG hp₀.le)
  have hprev : ((t - 1 : ℕ) : ℝ) / G t ^ p ≤ runningMax (score G p) (t - 1) := by
    by_cases h : t - 1 = 0
    · simp [h, runningMax]
    have hmem := mem_Ioc.mp ht
    have hmem' : t - 1 ∈ Ioc 0 T := mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h, by omega⟩
    have hprevG : 0 < G (t - 1) := lt_of_lt_of_le (by norm_num) (hG _ hmem')
    refine le_trans ?_ (le_runningMax (score G p) (Nat.pos_of_ne_zero h))
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (rpow_le_rpow hprevG.le (hmono (mem_Ioc.mp hmem') hmem (Nat.sub_le t 1)) hp₀.le)
  have htpos : 1 ≤ t := (mem_Ioc.mp ht).1
  rw [Nat.cast_sub htpos, Nat.cast_one, sub_div] at hprev
  unfold score at *
  linarith only [hprev, div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow]

private theorem power_profile {a g b x : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hg : 0 < g)
    (hb : 0 < b) (hp : 0 < p) (h : x / g ^ p ≤ a / b ^ p) :
    b * (x / a) ^ p⁻¹ ≤ g := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  rw [← rpow_le_rpow_iff (by positivity) hg.le hp, mul_rpow hb.le (by positivity),
    rpow_inv_rpow (by positivity) hp.ne', ← mul_div_assoc, div_le_iff₀ ha]
  linarith

private theorem clipped_profile {x a g u b δ : ℝ} (hx : 0 ≤ x) (ha : 0 < a)
    (hg : 0 < g) (hb : 0 < b) (hp : 1 ≤ p) (hd : δ < 1)
    (hfg : g ≤ u + ν) (h : g < b → x / g ^ p ≤ (1 - δ) * a / b ^ p) :
    b * min 1 (x / ((1 - δ) * a)) - ν ≤ u := by
  have hpos := mul_pos (sub_pos.mpr hd) ha
  have hp' : 0 < p := by linarith
  by_cases hgb : g < b
  · have hr := power_profile hx hpos hg hb hp' (h hgb)
    have hu : min 1 (x / ((1 - δ) * a)) ≤ (x / ((1 - δ) * a)) ^ p⁻¹ := by
      rcases le_total (x / ((1 - δ) * a)) 1 with h1 | h1
      · exact le_trans (min_le_right _ _) (self_le_rpow_of_le_one
          (div_nonneg hx hpos.le) h1 (inv_le_one_of_one_le₀ hp))
      · exact le_trans (min_le_left _ _) (one_le_rpow h1 (by positivity))
    linarith [mul_le_mul_of_nonneg_left hu hb.le]
  · linarith [mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (x / ((1 - δ) * a))) hb.le]

theorem group_deficit {A : ℕ} (hmono : MonotoneOn G (Set.Ioc 0 T))
    (hβ : ∀ i ∈ chargedTimes f B T, β i ≤ G i)
    (hsame : ∀ i ∈ chargedTimes f B T, ∀ j ∈ chargedTimes f B T,
      rank i = rank j → side i = side j → β i = β j)
    (hA : A ∈ chargedTimes f B T)
    (hlast : ∀ i ∈ group (chargedTimes f B T) rank side (rank A, side A), i ≤ A)
    (hsum : B / (10 * (rank A : ℝ) * H) ≤
      ∑ i ∈ group (chargedTimes f B T) rank side (rank A, side A), charge f B i)
    (hs : s ∈ Ioc 0 A) (hsmall : G s < β A) :
    runningMax f s ≤ runningMax f A - B / (10 * (rank A : ℝ) * H) := by
  have hsA := mem_Ioc.mp hs
  have hAT := mem_Ioc.mp (mem_filter.mp hA).1
  rw [le_sub_comm]
  refine hsum.trans (sum_charge_le_sub hsA.2 ?_)
  intro i hi
  obtain ⟨hit, heq⟩ := mem_filter.mp hi
  have hiT := mem_Ioc.mp (mem_filter.mp hit).1
  have heqβ := hsame i hit A hA (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  refine mem_Ioc.mpr ⟨lt_of_not_ge fun his => ?_, hlast i hi⟩
  exact hsmall.not_ge (heqβ ▸ (hβ i hit).trans (hmono hiT ⟨hsA.1, hsA.2.trans hAT.2⟩ his))

private theorem record_gap {M e : ℝ} (he : 0 < e) (hH : 0 < H) (hm : M ≤ 3 * B) :
    M - B / (10 * e * H) ≤ (1 - 1 / (30 * e * H)) * M := by
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
  refine sub_le_sub_left ?_ _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ 10 * e * H by positivity)]

structure IsSelected (T : ℕ) (B H z p K ν : ℝ) (G F β : ℕ → ℝ)
    (rank : ℕ → ℕ) (side : ℕ → Bool) (A : ℕ) : Prop where
  mem : A ∈ Ioc 0 T
  charged : A ∈ chargedTimes (score G p) B T
  strict : runningMax (score G p) (A - 1) < runningMax (score G p) A
  record : runningMax (score G p) A = A / (G A) ^ p
  lower : B ≤ runningMax (score G p) A
  upper : runningMax (score G p) A ≤ 3 * B
  rank_pos : 0 < rank A
  cost_lower : 0.03 * (rank A : ℝ) ≤ β A
  cost_upper : β A ≤ 2 * K
  time_lower : B * (β A) ^ p ≤ A
  profile : ∀ s ∈ Ioc 0 A, β A * ((s : ℝ) / A) ^ p⁻¹ - ν ≤ F s
  last : ∀ i ∈ group (chargedTimes (score G p) B T) rank side (rank A, side A), i ≤ A
  heavy : (rank A : ℝ) < z / H → B / (10 * (rank A : ℝ) * H) ≤
    ∑ i ∈ group (chargedTimes (score G p) B T) rank side (rank A, side A), charge (score G p) B i
  deficit : (rank A : ℝ) < z / H → ∀ s ∈ Ioc 0 A, G s < β A →
    (s : ℝ) / (G s) ^ p ≤ runningMax (score G p) s ∧
    runningMax (score G p) s ≤ runningMax (score G p) A - B / (10 * (rank A : ℝ) * H) ∧
    runningMax (score G p) A - B / (10 * (rank A : ℝ) * H) ≤
      (1 - 1 / (30 * (rank A : ℝ) * H)) * runningMax (score G p) A
  clipped : (rank A : ℝ) < z / H → ∀ s ∈ Ioc 0 A,
    β A * min 1 ((s : ℝ) / ((1 - 1 / (30 * (rank A : ℝ) * H)) * A)) - ν ≤ F s

theorem exists_selected (hB : 1 / (0.03 : ℝ) ^ 2 ≤ B) (hH : 2 ≤ H)
    (hz : 0 < z) (hlog : log z ≤ H) (hp : 1 ≤ p) (hp' : p ≤ 2) (hK : 0 < K)
    (hT : 2 * B * (2 * K) ^ p ≤ (T : ℝ)) (hmono : MonotoneOn G (Set.Ioc 0 T))
    (hG : ∀ i ∈ Ioc 0 T, 0.03 ≤ G i ∧ G i ≤ 2 * K ∧ G i ≤ F i + ν)
    (hβ : ∀ i ∈ chargedTimes (score G p) B T,
      0 < rank i ∧ 0.03 * (rank i : ℝ) ≤ β i ∧ β i ≤ G i)
    (hsame : ∀ i ∈ chargedTimes (score G p) B T, ∀ j ∈ chargedTimes (score G p) B T,
      rank i = rank j → side i = side j → β i = β j) :
    ∃ A, IsSelected T B H z p K ν G F β rank side A := by
  have hB' : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hH' : 0 < H := by linarith
  have hp₀ : 0 < p := by linarith
  have hTpos : 0 < T := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hT)
  have hGpos (i) (hi : i ∈ Ioc 0 T) : 0 < G i := lt_of_lt_of_le (by norm_num) (hG i hi).1
  have hmax : 2 * B ≤ runningMax (score G p) T := by
    have hmem : T ∈ Ioc 0 T := mem_Ioc.mpr ⟨hTpos, le_rfl⟩
    have htG := hGpos T hmem
    refine le_trans ?_ (le_runningMax (score G p) hTpos)
    exact (le_div_iff₀ (by positivity : 0 < G T ^ p)).mpr
      ((mul_le_mul_of_nonneg_left (rpow_le_rpow htG.le (hG T hmem).2.1 hp₀.le)
        (by positivity : 0 ≤ 2 * B)).trans hT)
  obtain ⟨A, hA, hlast, hsum⟩ := exists_last_charged side hB' hH hz hlog hmax
    (fun i hi => (hβ i hi).1)
  have hmem := (mem_filter.mp hA).1
  have hAT := mem_Ioc.mp hmem
  have hApos : 0 < (A : ℝ) := Nat.cast_pos.mpr hAT.1
  have hsub : Ioc 0 A ⊆ Ioc 0 T := Ioc_subset_Ioc_right hAT.2
  obtain ⟨he, hlow, hcost⟩ := hβ A hA
  have he' : 0 < (rank A : ℝ) := Nat.cast_pos.mpr he
  have hb : 0 < β A := lt_of_lt_of_le (by positivity) hlow
  have hstep := score_step hp hp' hmono (fun i hi => (hG i hi).1) hmem
  obtain ⟨hstrict, hrec, hmin, hmaxA⟩ := strict_record hB' hA
    (hstep.trans (add_le_add_right hB _))
  have hratio : runningMax (score G p) A ≤ (A : ℝ) / (β A) ^ p := by
    rw [hrec, score]
    exact div_le_div_of_nonneg_left hApos.le (by positivity) (rpow_le_rpow hb.le hcost hp₀.le)
  have hdef (hsmall : (rank A : ℝ) < z / H) (s) (hs : s ∈ Ioc 0 A) (hgs : G s < β A) :=
    group_deficit hmono (fun i hi => (hβ i hi).2.2) hsame hA hlast (hsum hsmall) hs hgs
  have hgap := record_gap he' hH' hmaxA
  refine ⟨A, hmem, hA, hstrict, hrec, hmin, hmaxA, he, hlow, hcost.trans (hG A hmem).2.1,
    (le_div_iff₀ (by positivity)).mp (hmin.trans hratio), ?_, hlast, hsum, ?_, ?_⟩
  · intro s hs
    have hle := (le_runningMax (score G p) (mem_Ioc.mp hs).1).trans
      ((runningMax_mono _ (mem_Ioc.mp hs).2).trans hratio)
    exact sub_le_iff_le_add.mpr ((power_profile (Nat.cast_nonneg s) hApos (hGpos s (hsub hs))
      hb hp₀ hle).trans (hG s (hsub hs)).2.2)
  · intro hsmall s hs hgs
    exact ⟨le_runningMax (score G p) (mem_Ioc.mp hs).1, hdef hsmall s hs hgs, hgap⟩
  · intro hsmall s hs
    have hd : 1 / (30 * (rank A : ℝ) * H) < 1 := by
      have he₁ : 1 ≤ (rank A : ℝ) := by exact_mod_cast (show 1 ≤ rank A from he)
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hH he'.le]
    refine clipped_profile (Nat.cast_nonneg s) hApos (hGpos s (hsub hs)) hb hp hd
      (hG s (hsub hs)).2.2 fun hgs => ?_
    rw [mul_div_assoc]
    exact (le_runningMax (score G p) (mem_Ioc.mp hs).1).trans
      ((hdef hsmall s hs hgs).trans (hgap.trans
        (mul_le_mul_of_nonneg_left hratio (sub_nonneg.mpr hd.le))))

end Optimlib.RecordSelection
