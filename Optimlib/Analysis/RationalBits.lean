module

public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

set_option autoImplicit false

namespace Optimlib

def natCode : ℕ → List Bool :=
  Nat.binaryRec [false] fun b _ tail => true :: b :: tail

theorem natCode_zero : natCode 0 = [false] := rfl

theorem natCode_bit {b : Bool} {n : ℕ} (h : n = 0 → b = true) :
    natCode (Nat.bit b n) = true :: b :: natCode n :=
  Nat.binaryRec_eq b n (.inr h)

theorem natCode_length (n : ℕ) : (natCode n).length = 2 * n.size + 1 := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [natCode_bit h, List.length_cons, List.length_cons, ih,
      Nat.size_bit (Nat.bit_ne_zero_iff.mpr h)]
    omega

theorem natCode_prefix {x y : ℕ} {a b : List Bool} (h : natCode x ++ a = natCode y ++ b) :
    x = y ∧ a = b := by
  induction x using Nat.binaryRec' generalizing y with
  | zero =>
    induction y using Nat.binaryRec' with
    | zero => exact ⟨rfl, (List.cons.inj h).2⟩
    | bit c y hy _ => simp [natCode_zero, natCode_bit hy] at h
  | bit c x hx ih =>
    rw [natCode_bit hx] at h
    induction y using Nat.binaryRec' with
    | zero => simp [natCode_zero] at h
    | bit d y hy _ =>
      rw [natCode_bit hy] at h
      obtain ⟨rfl, htail⟩ := List.cons.inj (List.cons.inj h).2
      obtain ⟨rfl, hab⟩ := ih htail
      exact ⟨rfl, hab⟩

def rationalCode (q : ℚ) : List Bool :=
  decide (q.num < 0) :: (natCode q.num.natAbs ++ natCode q.den)

def rationalBits (q : ℚ) : ℕ := 3 + 2 * q.num.natAbs.size + 2 * q.den.size

theorem rationalBits_pos (q : ℚ) : 0 < rationalBits q := by
  unfold rationalBits
  omega

theorem rationalCode_length (q : ℚ) : (rationalCode q).length = rationalBits q := by
  rw [rationalCode, List.length_cons, List.length_append, natCode_length, natCode_length,
    rationalBits]
  omega

theorem rationalCode_prefix {x y : ℚ} {a b : List Bool}
    (h : rationalCode x ++ a = rationalCode y ++ b) : x = y ∧ a = b := by
  simp only [rationalCode, List.cons_append, List.cons.injEq, decide_eq_decide,
    List.append_assoc] at h
  obtain ⟨hsign, h⟩ := h
  obtain ⟨hnum, h⟩ := natCode_prefix h
  obtain ⟨hden, hab⟩ := natCode_prefix h
  exact ⟨Rat.ext (by omega) hden, hab⟩

theorem rationalBits_add_nat_le (q : ℚ) {ℓ j : ℕ} (hj : j < 2 ^ ℓ) :
    rationalBits (q + j) ≤ 3 * rationalBits q + 2 * ℓ := by
  have hnum : (q + j).num = q.num + (j : ℤ) * q.den := by
    apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr q.den_nz)
    simpa only [Rat.den_natCast, Rat.num_natCast, Rat.add_natCast_den, Int.natCast_one, mul_one]
      using Rat.add_num_den' q j
  let k := q.num.natAbs.size + (ℓ + q.den.size)
  have ha : q.num.natAbs < 2 ^ k :=
    Nat.size_le.mp (Nat.le_add_right _ _)
  have hb : j * q.den < 2 ^ k := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_add_left (ℓ + q.den.size) q.num.natAbs.size))
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hj (Nat.lt_size_self _)
  have hs : (q + j).num.natAbs.size ≤ k + 1 := by
    rw [Nat.size_le, hnum, Nat.pow_succ, Nat.mul_two]
    apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact Nat.add_lt_add ha hb
  rw [rationalBits, rationalBits, Rat.add_natCast_den]
  omega

end Optimlib
