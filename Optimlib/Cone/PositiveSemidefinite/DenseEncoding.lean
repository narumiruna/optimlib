module

public import Optimlib.Cone.PositiveSemidefinite.DenseInput

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace Optimlib.DenseSDP

variable {n m ℓ : ℕ}

def matrixCode (X : Matrix (Fin n) (Fin n) ℚ) : List Bool :=
  (List.ofFn fun i => X i).flatMap fun row => (List.ofFn row).flatMap rationalCode

def encode (P : DenseSDP n m) : List Bool :=
  natCode n ++ natCode m ++ matrixCode P.A₀ ++ (List.ofFn P.b).flatMap rationalCode ++
    (List.ofFn P.A).flatMap matrixCode

theorem matrixCode_length (X : Matrix (Fin n) (Fin n) ℚ) :
    (matrixCode X).length = matrixBits X := by
  simp only [matrixCode, matrixBits, List.length_flatMap, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, rationalCode_length]

theorem encode_length (P : DenseSDP n m) : P.encode.length = P.denseBits := by
  simp only [encode, denseBits, List.length_append, natCode_length, List.length_flatMap,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply, rationalCode_length, matrixCode_length]

private theorem ofFn_prefix {α : Type} {code : α → List Bool}
    (hc : ∀ {x y : α} {a b : List Bool}, code x ++ a = code y ++ b → x = y ∧ a = b)
    {x y : Fin n → α} {a b : List Bool}
    (h : (List.ofFn x).flatMap code ++ a = (List.ofFn y).flatMap code ++ b) :
    x = y ∧ a = b := by
  induction n with
  | zero => exact ⟨Subsingleton.elim _ _, by simpa using h⟩
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatMap_cons, List.append_assoc] at h
    obtain ⟨h₀, h⟩ := hc h
    obtain ⟨hs, hab⟩ := ih h
    exact ⟨funext (Fin.cases h₀ (fun i => congrFun hs i)), hab⟩

theorem matrixCode_prefix {X Y : Matrix (Fin n) (Fin n) ℚ} {a b : List Bool}
    (h : matrixCode X ++ a = matrixCode Y ++ b) : X = Y ∧ a = b :=
  ofFn_prefix (ofFn_prefix rationalCode_prefix) h

theorem encode_prefix_heq {n' m' : ℕ} {P : DenseSDP n m} {Q : DenseSDP n' m'}
    {a b : List Bool} (h : P.encode ++ a = Q.encode ++ b) :
    n = n' ∧ m = m' ∧ HEq P Q ∧ a = b := by
  simp only [encode, List.append_assoc] at h
  obtain ⟨rfl, h⟩ := natCode_prefix h
  obtain ⟨rfl, h⟩ := natCode_prefix h
  obtain ⟨h₀, h⟩ := matrixCode_prefix h
  obtain ⟨hb, h⟩ := ofFn_prefix rationalCode_prefix h
  obtain ⟨hA, hab⟩ := ofFn_prefix matrixCode_prefix h
  refine ⟨rfl, rfl, heq_of_eq ?_, hab⟩
  cases P
  cases Q
  exact (DenseSDP.mk.injEq ..).mpr ⟨h₀, hb, hA⟩

theorem encode_prefix {P Q : DenseSDP n m} {a b : List Bool}
    (h : P.encode ++ a = Q.encode ++ b) : P = Q ∧ a = b := by
  obtain ⟨_, _, hPQ, hab⟩ := encode_prefix_heq h
  exact ⟨eq_of_heq hPQ, hab⟩

variable (P : DenseSDP n m)

private theorem realized_denseBits_le (g : GridNoise) (u : Draw g n m ℓ)
    (d : Fin n → Fin n → ℕ)
    (hd : ∀ i j k, rationalBits ((P.realized g u).A i j k) ≤
      3 * rationalBits (P.A i j k) + d j k) :
    (P.realized g u).denseBits ≤ 3 * P.denseBits + m * ∑ j, ∑ k, d j k := by
  have hA : ∑ i, matrixBits ((P.realized g u).A i) ≤
      3 * (∑ i, matrixBits (P.A i)) + m * ∑ j, ∑ k, d j k := by
    calc
      _ ≤ ∑ i, ∑ j, ∑ k, (3 * rationalBits (P.A i j k) + d j k) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => hd i j k
      _ = _ := by simp [matrixBits, sum_add_distrib, ← mul_sum]
  simp only [denseBits, realized] at hA ⊢
  omega

theorem realized_denseBits_full_le (u : Draw .full n m ℓ) :
    (P.realized .full u).denseBits ≤ 4 * P.inputBits .full ℓ := by
  have hn : n * n ≤ 2 * (n * (n + 1) / 2) := by
    rw [Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one n)]
    exact Nat.mul_le_mul_left n (Nat.le_succ n)
  calc
    _ ≤ 3 * P.denseBits + m * (n * (n * (2 * ℓ))) := by
      simpa using P.realized_denseBits_le .full u (fun _ _ => 2 * ℓ) fun i j k =>
        rationalBits_add_nat_le (P.A i j k) (increment .full u i j k).isLt
    _ = 3 * P.denseBits + 2 * m * (n * n) * ℓ := by ring
    _ ≤ 4 * P.denseBits + 2 * m * (2 * (n * (n + 1) / 2)) * ℓ := by gcongr; decide
    _ = _ := by rw [inputBits_full]; ring

theorem realized_denseBits_identity_le (u : Draw .identity n m ℓ) :
    (P.realized .identity u).denseBits ≤ 3 * P.denseBits + 2 * m * n * ℓ := by
  have h := P.realized_denseBits_le .identity u (fun j k => if j = k then 2 * ℓ else 0)
  simp only [sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  rw [show 2 * m * n * ℓ = m * (n * (2 * ℓ)) by ring]
  apply h
  intro i j k
  split
  · exact rationalBits_add_nat_le (P.A i j k) (increment .identity u i j k).isLt
  · rename_i hne
    simp [realized, increment, hne]
    omega

theorem realized_denseBits_le_sq (g : GridNoise) (u : Draw g n m ℓ) :
    (P.realized g u).denseBits ≤ 5 * (P.inputBits g ℓ) ^ 2 := by
  have hs := Nat.le_self_pow (by decide : 2 ≠ 0) (P.inputBits g ℓ)
  cases g with
  | full =>
    have h := P.realized_denseBits_full_le u
    omega
  | identity =>
    have hd := P.denseBits_le .identity ℓ
    have hn := (Nat.le_mul_self n).trans (P.dimensions_le.1.trans hd)
    have hm : m * ℓ ≤ P.inputBits .identity ℓ := by rw [inputBits_identity]; omega
    have hmn := Nat.mul_le_mul hn hm
    rw [← pow_two] at hmn
    have h := P.realized_denseBits_identity_le u
    rw [show 2 * m * n * ℓ = 2 * (n * (m * ℓ)) by ring] at h
    omega

end Optimlib.DenseSDP
