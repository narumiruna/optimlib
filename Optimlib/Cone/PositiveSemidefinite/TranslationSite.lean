module

public import Optimlib.Analysis.TranslationCube
public import Optimlib.Cone.PositiveSemidefinite.TranslationStability
import Optimlib.Analysis.TranslationApproximation
import Optimlib.Analysis.TranslationFine

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.TranslationCount

open PenalizedMinimizer RationalSubspace
open scoped RealInnerProductSpace Classical

variable {ι : Type*} [Fintype ι]

local notation "X" => EuclideanSpace ℝ ι

def snap (E : Submodule ℝ (ι → ℝ)) (H : ℝ) (q : ℕ) (x : X) : X :=
  if h : Close H E x q then
    (q : ℝ)⁻¹ • residual E (WithLp.toLp 2 (integerPoint h.choose))
  else 0

def radius (H N q : ℝ) (fine : Bool) : ℝ :=
  if fine then (H ^ 25)⁻¹ / q else 2 * N * ((H ^ 14)⁻¹ / q)

def site (E : Submodule ℝ (ι → ℝ)) (W r : ℝ) (q : ℕ) (b : Bool) (x : X) : X :=
  if b then snap E (W ^ (1 / 100 : ℝ)) q x else cube E r (cellWidth W q) x

def Inside (E : Submodule ℝ (ι → ℝ)) (W r : ℝ) (q : ℕ) (b : Bool) (x : X) : Prop :=
  if b then Close (W ^ (1 / 100 : ℝ)) E x q
  else ∀ i, Interior r (cellWidth W q) (W ^ (1 / 100 : ℝ)) (x i)

def Same (E : Submodule ℝ (ι → ℝ)) (W r : ℝ) (q : ℕ) (b : Bool) (x y : X) : Prop :=
  if b then snap E (W ^ (1 / 100 : ℝ)) q x = snap E (W ^ (1 / 100 : ℝ)) q y
  else ∀ i, center r (cellWidth W q) (x i) = center r (cellWidth W q) (y i)

variable {W N r : ℝ} {q : ℕ} {E : Submodule ℝ (ι → ℝ)} {x y : EuclideanSpace ℝ ι} {b : Bool}

local notation "H₀" => W ^ (1 / 100 : ℝ)
local notation "k" => cellWidth W q

theorem Same.site_eq (h : Same E W r q b x y) : site E W r q b x = site E W r q b y := by
  cases b
  · exact congrArg (fun z => residual E (WithLp.toLp 2 z)) (funext h)
  · exact h

theorem site_fixed (E : Submodule ℝ (ι → ℝ)) (W r : ℝ) (q : ℕ) (b : Bool) (x : X) :
    residual E (site E W r q b x) = site E W r q b x := by
  apply Submodule.starProjection_eq_self_iff.mpr
  unfold site snap
  split
  · split
    · exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
    · exact Submodule.zero_mem _
  · exact Submodule.starProjection_apply_mem _ _

private theorem snap_spec (hq : 1 ≤ q) (h : Close H₀ E x q) :
    (∃ z : ι → ℤ, (q : ℝ) • snap E H₀ q x = residual E (WithLp.toLp 2 (integerPoint z))) ∧
    ‖x - snap E H₀ q x‖ ≤ ((H₀) ^ 25)⁻¹ / q := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [snap, dite_eq_left h]
  refine ⟨⟨h.choose, smul_inv_smul₀ hq'.ne' _⟩, ?_⟩
  rw [le_div_iff₀' hq', ← norm_smul_of_nonneg hq'.le, smul_sub, smul_inv_smul₀ hq'.ne']
  exact h.choose_spec

theorem Scale.cell_bounds (hw : Scale W N) (hq : 1 ≤ q) :
    0 < k ∧ ((H₀) ^ 25)⁻¹ / q ≤ k ∧ 2 * N * k ≤ 1 := by
  have hH : 1 ≤ H₀ := by linarith only [hw.eight]
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  unfold cellWidth
  refine ⟨by positivity, div_le_div_of_nonneg_right
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ hH (by decide))) (by positivity), ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_inv_le_iff₀ (by positivity)]
  exact (show 2 * N ≤ H₀ by linarith only [hw.poly, hw.room]).trans
    ((le_self_pow₀ hH (by decide : (14 : ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le le_rfl hq')))

theorem site_bounds (hw : Scale W N) (hd : (Fintype.card ι : ℝ) ≤ N) (hq : 1 ≤ q)
    (hx : residual E x = x) (hi : Inside E W r q b x) :
    ‖x - site E W r q b x‖ ≤ N * k := by
  obtain ⟨hk, hr, -⟩ := hw.cell_bounds hq
  cases b
  · exact (cube_dist hx hk r).trans (mul_le_mul_of_nonneg_right hd hk.le)
  · exact (snap_spec (W := W) hq hi).2.trans
      (hr.trans (le_mul_of_one_le_left hk.le (by linarith only [hw.poly])))

theorem Same.dist_le (h : Same E W r q b x y) (hw : Scale W N)
    (hd : (Fintype.card ι : ℝ) ≤ N) (hq : 1 ≤ q)
    (hx : residual E x = x) (hy : residual E y = y)
    (hi : Inside E W r q b x) (hj : Inside E W r q b y) :
    ‖x - y‖ ≤ 2 * N * k := by
  have hz := site_bounds hw hd hq hy hj
  rw [← h.site_eq] at hz
  rw [mul_assoc, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub x (site E W r q b x) y).trans
    (add_le_add (site_bounds hw hd hq hx hi) ((norm_sub_rev ..).le.trans hz))

/-- Tang and Lim, arXiv:2612.27844, (30)–(31). -/
theorem extend_site {S : Set X} (hw : Scale W N) (hd : (Fintype.card ι : ℝ) ≤ N)
    (hq : 1 ≤ q) (hE : IsRational E) (hx : residual E x = x) (hn : ‖x‖ ≤ 1)
    (hi : ∀ y ∈ S, Inside E W r q b y ∧ Same E W r q b y x) (hxS : x ∈ S) :
    ∃ F : Submodule ℝ (ι → ℝ), E ≤ F ∧ IsRational F ∧ cost W F ≤ cost W E + weight W q ∧
      ∀ y ∈ S, distance y F ≤ radius H₀ N q b := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hH : 1 ≤ H₀ := by linarith only [hw.eight]
  obtain ⟨hk, -, hle⟩ := hw.cell_bounds hq
  cases b
  · obtain ⟨z, hz, he⟩ := approximate_center (H := H₀) (by linarith only [hw.room, hw.poly, hd])
      hq hx hn
    obtain ⟨hf, hc, ha⟩ := extend_projected hw.width hE hq z hz
    refine ⟨_, le_sup_left, hf, hc, fun y hy => (ha y ((q : ℝ) * (H₀) ^ 14)⁻¹).trans ?_⟩
    refine (norm_sub_le_norm_sub_add_norm_sub y x _).trans ?_
    have h₁ := cube_close (x := y) (y := x) (r := r) hk (hi y hy).2
    have h₂ := mul_le_mul_of_nonneg_right hd hk.le
    change _ ≤ 2 * N * k
    rw [mul_assoc, two_mul]
    exact add_le_add (h₁.trans h₂) (he.trans h₂)
  · obtain ⟨⟨z, hz⟩, he⟩ := snap_spec (W := W) hq (hi x hxS).1
    have hnorm : ‖snap E H₀ q x‖ ≤ 2 := by
      have hs : ‖x - snap E H₀ q x‖ ≤ N * k := he.trans
        ((hw.cell_bounds hq).2.1.trans (le_mul_of_one_le_left hk.le (by linarith only [hw.poly])))
      apply (norm_le_norm_add_norm_sub x _).trans
      linarith only [hs, hn, hle]
    have hb : ‖residual E (WithLp.toLp 2 (integerPoint z))‖ ≤ q * (H₀) ^ 15 := by
      rw [← hz, norm_smul_of_nonneg hq'.le]
      exact mul_le_mul_of_nonneg_left (hnorm.trans
        ((show 2 ≤ H₀ by linarith only [hw.eight]).trans (le_self_pow₀ hH (by decide)))) hq'.le
    obtain ⟨hf, hc, ha⟩ := extend_projected hw.width hE hq z hb
    refine ⟨_, le_sup_left, hf, hc, fun y hy => (ha y (q : ℝ)⁻¹).trans ?_⟩
    have ht : snap E H₀ q y = snap E H₀ q x := (hi y hy).2
    rw [← hz, inv_smul_smul₀ hq'.ne', ← ht]
    exact (snap_spec (W := W) hq (hi y hy).1).2

def drift (H N q δ : ℝ) (fine : Bool) : ℝ :=
  if fine then 2 * ((H ^ 25)⁻¹ / q) + 2 * (H ^ 3 * q) * δ
  else N * ((H ^ 14)⁻¹ / q) + 2 * δ / ((H ^ 14)⁻¹ / q)

theorem drift_mono {H N q t t' : ℝ} (hH : 0 < H) (hq : 0 < q) (b : Bool) (ht : t ≤ t') :
    drift H N q t b ≤ drift H N q t' b := by
  unfold drift
  split <;> gcongr

/-- Tang and Lim, arXiv:2612.27844, Appendix C.3, (110). -/
theorem site_gap (hs : Stable W E) (hE : IsRational E) (hw : Scale W N)
    (hd : (Fintype.card ι : ℝ) ≤ N) (hq : 1 ≤ q)
    (hx : residual E x = x) (hy : residual E y = y)
    (hi : Inside E W r q b x) (hj : Inside E W r q b y) :
    let t := ⟪x - y, site E W r q b x - site E W r q b y⟫
    0 ≤ t ∧ (¬ Same E W r q b x y → ((H₀) ^ 29)⁻¹ / (q : ℝ) ^ 2 ≤ t) ∧
      ‖x - y‖ ≤ drift H₀ N q t b := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hH : 0 < H₀ := by linarith only [hw.eight]
  cases b
  · have hk := (hw.cell_bounds hq).1
    obtain ⟨h₁, h₂, h₃⟩ := cube_gap (r := r) hx hy hk hH hi hj
    refine ⟨h₁, fun hn => ?_, h₃.trans (add_le_add
      (mul_le_mul_of_nonneg_right hd hk.le) le_rfl)⟩
    refine le_trans (le_of_eq ?_) (h₂ (not_forall.mp hn))
    unfold cellWidth
    field_simp
  · obtain ⟨⟨z, hz⟩, h₁⟩ := snap_spec (W := W) hq hi
    obtain ⟨⟨z', hz'⟩, h₂⟩ := snap_spec (W := W) hq hj
    exact fine_gap hw.eight hq' h₁ h₂ (hs.center_separation hw.width hE hq' hz hz')

end Optimlib.TranslationCount
