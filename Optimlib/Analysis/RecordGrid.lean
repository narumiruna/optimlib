module

public import Optimlib.Analysis.RecordSelection

@[expose] public section

set_option autoImplicit false

noncomputable section

open Finset Real

namespace Optimlib.RecordGrid

def width (e : ℕ) (H b : ℝ) : ℝ := 1 / (30 * (e : ℝ) * H) + 0.0001 / b

def stages (δ : ℝ) : ℕ := ⌈4 / δ⌉₊

def step (A : ℕ) (δ : ℝ) : ℕ := ⌊δ * A / 1000⌋₊

def precision (A : ℕ) (δ : ℝ) : ℕ := ⌊((A : ℝ) - 1) / step A δ⌋₊

def scale (A : ℕ) (δ : ℝ) (i : ℕ) : ℕ :=
  ⌊((1 - δ) * A * ((i : ℝ) / stages δ) + δ * A / 4) / step A δ⌋₊

def forwardIndex (A : ℕ) (δ : ℝ) (i : ℕ) : ℕ := step A δ * (scale A δ i - 42)

def reverseIndex (A : ℕ) (δ : ℝ) (i : ℕ) : ℕ :=
  step A δ * (precision A δ - scale A δ i - 42)

structure StageBounds (A : ℕ) (δ b : ℝ) (F : ℕ → ℝ) (i : ℕ) : Prop where
  forward_mem : forwardIndex A δ i ∈ Ioc 0 A
  reverse_mem : reverseIndex A δ i ∈ Ioc 0 A
  forward : (1 - δ) * A * ((i : ℝ) / stages δ) ≤ (forwardIndex A δ i : ℝ)
  reverse : (1 - δ) * A * (1 - ((i : ℝ) - 1) / stages δ) ≤ (reverseIndex A δ i : ℝ)
  forward_cost : b * ((i : ℝ) / stages δ) - 0.001 < F (forwardIndex A δ i)
  reverse_cost : b * (1 - ((i : ℝ) - 1) / stages δ) - 0.001 < F (reverseIndex A δ i)

structure Bounds (A e : ℕ) (B H b δ : ℝ) (F : ℕ → ℝ) : Prop where
  width_pos : 0 < δ
  width_lt : δ < 1 / 10
  width_mul : 0.000003 * B ≤ δ * A
  stages_pos : 0 < stages δ
  stages_lower : 4 / δ ≤ (stages δ : ℝ)
  stages_upper : (stages δ : ℝ) ≤ 5 / δ
  stages_rank : (stages δ : ℝ) ≤ 150 * e * H
  step_pos : 0 < step A δ
  step_lower : δ * A / 2000 ≤ (step A δ : ℝ)
  step_upper : (step A δ : ℝ) ≤ δ * A / 1000
  step_cost : b / step A δ ≤ 2000000 * e * H / B
  precision_le : step A δ * precision A δ ≤ A - 1
  strictMono : StrictMono (scale A δ)
  first : 249 ≤ scale A δ 1
  last : scale A δ (stages δ) + 748 ≤ precision A δ
  clipped : ∀ s ∈ Ioc 0 A, b * min 1 ((s : ℝ) / ((1 - δ) * A)) - 0.001 < F s
  stage : ∀ i ∈ Ioc 0 (stages δ), StageBounds A δ b F i
  last_cost : b - 0.001 < F (forwardIndex A δ (stages δ))

variable {A e i : ℕ} {B H b δ p ν : ℝ} {F : ℕ → ℝ}

private theorem time_lower (hb : 0.03 ≤ b) (hB : 0 < B) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hA : B * b ^ p ≤ A) : 0.03 * B * b ≤ A := by
  have hb₀ : 0 < b := by linarith
  have h : 0.03 ≤ b ^ (p - 1) :=
    (self_le_rpow_of_le_one (by norm_num) (by norm_num) (by linarith : p - 1 ≤ 1)).trans
      (rpow_le_rpow (by norm_num) hb (by linarith))
  rw [rpow_sub_one hb₀.ne', le_div_iff₀ hb₀] at h
  linarith only [mul_le_mul_of_nonneg_left h hB.le, hA]

private theorem clipped_loss {x a u d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : d < 1 / 2)
    (hδ : b * (δ - d) = 0.0001) (hu : u ≤ 1) (hx : (1 - δ) * a * u ≤ x) :
    b * u - 0.0002 < b * min 1 (x / ((1 - d) * a)) := by
  rw [mul_min_of_nonneg _ _ hb.le, lt_min_iff, ← mul_div_assoc,
    lt_div_iff₀ (mul_pos (by linarith) ha)]
  refine ⟨by linarith only [mul_le_mul_of_nonneg_left hu hb.le], ?_⟩
  have hl : b * (δ - d) * a * u ≤ 0.0001 * a := by
    rw [hδ]
    exact mul_le_of_le_one_right (by positivity) hu
  linarith only [hl, mul_lt_mul_of_pos_right hd ha, mul_le_mul_of_nonneg_left hx hb.le]

private theorem shifted_profile (hA : 0 < A) (hb : 0 < b) (hd : δ < 1 / 10)
    (hδ : δ = width e H b) (hν : ν ≤ 0.00001)
    (hF : ∀ s ∈ Ioc 0 A, b * min 1 ((s : ℝ) / ((1 - 1 / (30 * (e : ℝ) * H)) * A)) - ν ≤ F s) :
    ∀ s ∈ Ioc 0 A, b * min 1 ((s : ℝ) / ((1 - δ) * A)) - 0.001 < F s := by
  have ha : 0 < (A : ℝ) := Nat.cast_pos.mpr hA
  have hd₀ : 1 / (30 * (e : ℝ) * H) < 1 / 2 := by
    rw [hδ, width] at hd
    linarith [show 0 < 0.0001 / b by positivity]
  have heq : b * (δ - 1 / (30 * (e : ℝ) * H)) = 0.0001 := by
    rw [hδ, width, add_sub_cancel_left, mul_div_cancel₀ _ hb.ne']
  intro s hs
  have h := clipped_loss (x := s) ha hb hd₀ heq
    (min_le_left 1 ((s : ℝ) / ((1 - δ) * A)))
    ((le_div_iff₀' (mul_pos (by linarith) ha)).mp (min_le_right _ _))
  linarith only [h, hF s hs, hν]

private theorem floor_bounds {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    t * (⌊x / t⌋₊ : ℝ) ≤ x ∧ x - t < t * (⌊x / t⌋₊ : ℝ) := by
  refine ⟨(le_div_iff₀' ht).mp (Nat.floor_le (by positivity)), ?_⟩
  linarith only [(div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (x / t))]

private theorem scale_bounds (hd : 0 < δ) (hd' : δ < 1 / 10) (ht : 0 < (step A δ : ℝ)) (i : ℕ) :
    (step A δ : ℝ) * scale A δ i ≤ (1 - δ) * A * ((i : ℝ) / stages δ) + δ * A / 4 ∧
    (1 - δ) * A * ((i : ℝ) / stages δ) + δ * A / 4 - step A δ <
      (step A δ : ℝ) * scale A δ i := by
  have h : 0 < 1 - δ := by linarith
  exact floor_bounds (by positivity) ht

private theorem scale_strictMono (hd : 0 < δ) (hd' : δ < 1 / 10)
    (hL : 0 < (stages δ : ℝ)) (hL' : (stages δ : ℝ) ≤ 5 / δ)
    (ht : 0 < (step A δ : ℝ)) (ht' : (step A δ : ℝ) ≤ δ * A / 1000) :
    StrictMono (scale A δ) := by
  have hr : δ / 5 ≤ 1 / (stages δ : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hL]
    linarith only [(le_div_iff₀ hd).mp hL']
  have hgap : (step A δ : ℝ) ≤ (1 - δ) * A * (1 / (stages δ : ℝ)) := by
    refine ht'.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hr
      (mul_nonneg (by linarith) (Nat.cast_nonneg A))))
    have h : 0 ≤ δ * A := by positivity
    linarith only [h, mul_le_mul_of_nonneg_right hd'.le h]
  refine strictMono_nat_of_lt_succ fun i => (Nat.cast_lt (α := ℝ)).mp ?_
  have h := (scale_bounds hd hd' ht (i + 1)).2
  rw [Nat.cast_add, Nat.cast_one, add_div] at h
  apply (mul_lt_mul_iff_right₀ ht).mp
  linarith only [hgap, (scale_bounds hd hd' ht i).1, h]

private theorem stage_bounds (hd : 0 < δ) (hd' : δ < 1 / 10) (hw : 2000 ≤ δ * A)
    (hb : 0 < b) (hL : 0 < (stages δ : ℝ)) (hL' : 4 / δ ≤ (stages δ : ℝ))
    (ht : 0 < (step A δ : ℝ)) (ht' : (step A δ : ℝ) ≤ δ * A / 1000)
    (hP : step A δ * precision A δ ≤ A - 1)
    (hP' : (A : ℝ) - 1 - step A δ < (step A δ : ℝ) * precision A δ)
    (hfirst : 249 ≤ scale A δ i) (hlast : scale A δ i + 748 ≤ precision A δ)
    (hF : ∀ s ∈ Ioc 0 A, b * min 1 ((s : ℝ) / ((1 - δ) * A)) - 0.001 < F s)
    (hi : i ∈ Ioc 0 (stages δ)) : StageBounds A δ b F i := by
  have hA : 0 < (A : ℝ) := pos_of_mul_pos_right (by linarith : 0 < δ * A) hd.le
  have hspan := mul_pos (by linarith : 0 < 1 - δ) hA
  have hmem (j : ℕ) (hj : 0 < j) (hle : j ≤ precision A δ) : step A δ * j ∈ Ioc 0 A :=
    mem_Ioc.mpr ⟨Nat.mul_pos (Nat.cast_pos.mp ht) hj,
      (Nat.mul_le_mul_left _ hle).trans (hP.trans (Nat.sub_le _ _))⟩
  have hf : forwardIndex A δ i ∈ Ioc 0 A := hmem _ (by omega) (by omega)
  have hr : reverseIndex A δ i ∈ Ioc 0 A := hmem _ (by omega) (by omega)
  have hfwd : (1 - δ) * A * ((i : ℝ) / stages δ) ≤ (forwardIndex A δ i : ℝ) := by
    rw [forwardIndex, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_ofNat]
    calc
      _ ≤ (1 - δ) * A * ((i : ℝ) / stages δ) + δ * A / 4 - 43 * step A δ := by
        linarith only [hw, ht']
      _ ≤ _ := by linarith only [(scale_bounds hd hd' ht i).2]
  have hrev : (1 - δ) * A * (1 - ((i : ℝ) - 1) / stages δ) ≤ (reverseIndex A δ i : ℝ) := by
    have hfrac : 1 / (stages δ : ℝ) ≤ δ / 4 := by
      rw [div_le_div_iff₀ hL (by norm_num)]
      linarith only [(div_le_iff₀ hd).mp hL']
    have hgap : (1 - δ) * A * (1 / (stages δ : ℝ)) ≤ δ * A / 4 := by
      refine (mul_le_mul_of_nonneg_left hfrac hspan.le).trans ?_
      linarith only [show 0 ≤ δ * (δ * A) by positivity]
    rw [reverseIndex, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_ofNat,
      Nat.cast_sub (by omega)]
    calc
      _ ≤ (1 - δ) * A * (1 - (i : ℝ) / stages δ) + 3 * δ * A / 4 - 43 * step A δ - 1 := by
        rw [sub_div]
        linarith only [hw, ht', hgap]
      _ ≤ _ := by linarith only [hP', (scale_bounds hd hd' ht i).1]
  have hcost (s : ℕ) (hs : s ∈ Ioc 0 A) (u : ℝ) (hu : u ≤ 1) (h : (1 - δ) * A * u ≤ s) :
      b * u - 0.001 < F s :=
    lt_of_le_of_lt (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (le_min hu ((le_div_iff₀' hspan).mpr h)) hb.le) _) (hF s hs)
  obtain ⟨hi₀, hiL⟩ := mem_Ioc.mp hi
  refine ⟨hf, hr, hfwd, hrev, hcost _ hf _ ?_ hfwd, hcost _ hr _ ?_ hrev⟩
  · exact (div_le_one hL).mpr (Nat.cast_le.mpr hiL)
  · have hi₁ : 1 ≤ (i : ℝ) := by exact_mod_cast (show 1 ≤ i from hi₀)
    exact sub_le_self _ (div_nonneg (sub_nonneg.mpr hi₁) hL.le)

theorem of_selected {T : ℕ} {z K : ℝ} {G β : ℕ → ℝ} {rank : ℕ → ℕ} {side : ℕ → Bool}
    (hsel : RecordSelection.IsSelected T B H z p K ν G F β rank side A)
    (hsmall : (rank A : ℝ) < z / H) (hH : 2 ≤ H) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hν : ν ≤ 0.00001) (hB : 1000000000 ≤ B) :
    Bounds A (rank A) B H (β A) (width (rank A) H (β A)) F := by
  let e := rank A
  let b := β A
  let δ := width e H b
  have hA : 1 ≤ A := (mem_Ioc.mp hsel.mem).1
  have he : 1 ≤ (e : ℝ) := by exact_mod_cast (show 1 ≤ e from hsel.rank_pos)
  have hb : 0.03 ≤ b := by linarith only [he, hsel.cost_lower]
  have hb₀ : 0 < b := by linarith
  have hB₀ : 0 < B := by linarith
  have hden : 60 ≤ 30 * (e : ℝ) * H := by
    linarith only [hH, mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ H)]
  have hden₀ : 0 < 30 * (e : ℝ) * H := by linarith
  have hd : 0 < δ := by unfold δ width; positivity
  have hd' : δ < 1 / 10 := by
    unfold δ width
    linarith only [one_div_le_one_div_of_le (by norm_num) hden,
      div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 0.0001) (by norm_num) hb]
  have hde : 1 ≤ δ * (30 * (e : ℝ) * H) :=
    (div_le_iff₀ hden₀).mp (le_add_of_nonneg_right (by positivity))
  have hdb : 0.0001 ≤ δ * b :=
    (div_le_iff₀ hb₀).mp (le_add_of_nonneg_left (by positivity))
  have htime := time_lower hb hB₀ hp hp' hsel.time_lower
  have hwidth : 0.000003 * B ≤ δ * A := by
    linarith only [mul_le_mul_of_nonneg_left htime hd.le, mul_le_mul_of_nonneg_left hdb hB₀.le]
  have hw : 2000 ≤ δ * A := by linarith only [hB, hwidth]
  have hL₁ : 4 / δ ≤ (stages δ : ℝ) := Nat.le_ceil _
  have hL : 0 < (stages δ : ℝ) := lt_of_lt_of_le (by positivity) hL₁
  have hL₂ : (stages δ : ℝ) ≤ 5 / δ := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 / δ)).le.trans ?_
    rw [le_div_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith only [hd']
  have hLrank : (stages δ : ℝ) ≤ 150 * e * H := by
    refine hL₂.trans ((div_le_iff₀ hd).mpr ?_)
    linarith only [hde]
  have ht₁ : δ * A / 2000 ≤ (step A δ : ℝ) := by
    unfold step
    linarith only [hw, Nat.lt_floor_add_one (δ * A / 1000)]
  have ht : 0 < (step A δ : ℝ) := by linarith only [hw, ht₁]
  have ht₂ : (step A δ : ℝ) ≤ δ * A / 1000 := Nat.floor_le (by positivity)
  have htCost : b / step A δ ≤ 2000000 * e * H / B := by
    rw [div_le_div_iff₀ ht hB₀]
    linarith only [htime, mul_le_mul_of_nonneg_left hde (Nat.cast_nonneg A),
      mul_le_mul_of_nonneg_right ht₁ hden₀.le]
  have hA₁ : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  obtain ⟨hP, hP'⟩ := floor_bounds (sub_nonneg.mpr hA₁) ht
  have hprec : step A δ * precision A δ ≤ A - 1 := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_sub hA, Nat.cast_one]
    exact hP
  have hmono := scale_strictMono hd hd' hL hL₂ ht ht₂
  have hfirst : 249 ≤ scale A δ 1 := by
    refine le_trans ?_ (hmono.monotone (Nat.zero_le 1))
    apply Nat.le_floor
    rw [Nat.cast_zero, zero_div, mul_zero, zero_add, Nat.cast_ofNat, le_div_iff₀ ht]
    linarith only [hw, ht₂]
  have hlast : scale A δ (stages δ) + 748 ≤ precision A δ := by
    have hs := (scale_bounds hd hd' ht (stages δ)).1
    rw [div_self hL.ne', mul_one] at hs
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_ofNat, ← mul_le_mul_iff_right₀ ht]
    unfold precision
    linarith only [hw, ht₂, hs, hP']
  have hF := shifted_profile hA hb₀ hd' rfl hν (hsel.clipped hsmall)
  have hstage (i : ℕ) (hi : i ∈ Ioc 0 (stages δ)) : StageBounds A δ b F i := by
    obtain ⟨hi₀, hiL⟩ := mem_Ioc.mp hi
    exact stage_bounds hd hd' hw hb₀ hL hL₁ ht ht₂ hprec hP'
      (hfirst.trans (hmono.monotone hi₀))
      ((Nat.add_le_add_right (hmono.monotone hiL) _).trans hlast) hF hi
  have hL₀ := Nat.cast_pos.mp hL
  refine ⟨hd, hd', hwidth, hL₀, hL₁, hL₂, hLrank, Nat.cast_pos.mp ht, ht₁, ht₂, htCost,
    hprec, hmono, hfirst, hlast, hF, hstage, ?_⟩
  simpa only [div_self hL.ne', mul_one] using
    (hstage (stages δ) (mem_Ioc.mpr ⟨hL₀, le_rfl⟩)).forward_cost

theorem Bounds.error_le (h : Bounds A e B H b δ F) {R : ℝ} (hR : 1 ≤ R) :
    (R ^ (A - 1))⁻¹ ≤ ((R ^ step A δ) ^ precision A δ)⁻¹ := by
  rw [← pow_mul]
  exact inv_anti₀ (pow_pos (zero_lt_one.trans_le hR) _) (pow_le_pow_right₀ hR h.precision_le)

end Optimlib.RecordGrid
