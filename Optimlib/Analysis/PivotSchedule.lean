module

public import Optimlib.Analysis.RecordSchedule
public import Optimlib.Analysis.PivotPositions

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PairedPivot

structure Schedule (L P : ℕ) (s g : ℕ → ℝ) : Prop where
  lower : ∀ i ∈ Set.Icc 1 L, 1 ≤ s i
  upper : ∀ i ∈ Set.Icc 1 L, s i + 100 ≤ P
  nonneg : ∀ i ∈ Set.Icc 1 L, 0 ≤ g i
  last : g L = 0
  mono : MonotoneOn s (Set.Icc 1 L)
  padded : MonotoneOn (fun i => s i + g i) (Set.Icc 1 L)

variable {A L e P : ℕ} {p β B H δ : ℝ} {s g u F : ℕ → ℝ}

open PowerGrid in
theorem power_schedule (h : PowerGrid.Bounds A L p β u F) (hp : 1 < p) :
    Schedule L (A - 1) (scale A L u) (padding A p u) := by
  have hL : 1 ≤ L := le_trans (by decide) h.grid.length
  have hlast : scale A L u L = (A : ℝ) - 1 - 100 := by simp [scale]
  have hs := h.forward_mono.monotoneOn
  have ht := hs ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩ hL
  rw [hlast] at ht
  have hA : 1 ≤ (A : ℝ) := by linarith only [ht, h.first]
  refine ⟨?_, ?_, ?_, ?_, hs, h.padded_mono.monotoneOn⟩
  · intro i hi
    exact le_trans (by linarith only [h.first] : 1 ≤ scale A L u 1) (hs ⟨le_rfl, hL⟩ hi hi.1)
  · intro i hi
    have he := hs hi ⟨hL, le_rfl⟩ hi.2
    rw [Nat.cast_sub (by exact_mod_cast hA : 1 ≤ A), Nat.cast_one]
    linarith only [he, hlast]
  · intro i hi
    exact mul_nonneg (mul_nonneg (div_nonneg (reserve_pos hp).le zero_le_two)
      (sub_nonneg.mpr hA)) (le_min (h.grid.nonneg hi.2) (sub_nonneg.mpr (h.grid.le_one hi.2)))
  · simp [padding, h.grid.last]

open RecordGrid in
theorem small_schedule (h : RecordGrid.Bounds A e B H β δ F) :
    Schedule (stages δ) (precision A δ) (fun i => (scale A δ i : ℝ)) (fun _ => 0) := by
  have hs : MonotoneOn (fun i => (scale A δ i : ℝ)) (Set.Icc 1 (stages δ)) :=
    fun _ _ _ _ hi => Nat.cast_le.mpr (h.strictMono.monotone hi)
  refine ⟨?_, ?_, fun _ _ => le_rfl, rfl, hs, by simpa using hs⟩
  · intro i hi
    exact_mod_cast (le_trans (by decide : 1 ≤ 249) (h.first.trans (h.strictMono.monotone hi.1)))
  · intro i hi
    have hh := h.strictMono.monotone hi.2
    exact_mod_cast (show scale A δ i + 100 ≤ precision A δ by have := h.last; omega)

theorem Schedule.positions_monoOn (h : Schedule L P s g) {n : ℕ} (a : Fin n → ℝ)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) {R : ℝ} (hR : 1 ≤ R) :
    MonotoneOn (fun i => positions a d R (R ^ g i) (R ^ s i)⁻¹) (Set.Icc 1 L) := by
  have hR₀ := zero_lt_one.trans_le hR
  intro i hi j hj hij
  apply positions_mono a hd (by positivity)
  · exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (Real.rpow_le_rpow_of_exponent_le hR (h.mono hi hj hij))
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
    ← Real.rpow_add hR₀, ← Real.rpow_add hR₀, add_comm (g i), add_comm (g j)]
  exact Real.rpow_le_rpow_of_exponent_le hR (h.padded hi hj hij)

end Optimlib.PairedPivot
