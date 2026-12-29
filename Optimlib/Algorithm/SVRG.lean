module

public import Optimlib.Algorithm.GradientDescent
public import Optimlib.Analysis.FiniteSumVariance

@[expose] public section

set_option autoImplicit false

open Finset

namespace Optimlib

section

variable {α σ : Type*} {N : ℕ} (step : α → σ → σ) (init : σ)

def svrgFold (ω : Fin N → α) : ℕ → σ :=
  Nat.rec init fun k z => if h : k < N then step (ω ⟨k, h⟩) z else z

private theorem svrgFold_succ (ω : Fin N → α) (i : Fin N) :
    svrgFold step init ω (i.val + 1) = step (ω i) (svrgFold step init ω i.val) := by
  simp [svrgFold, i.isLt]

private theorem svrgFold_adapted {k : ℕ} (hk : k ≤ N) :
    PrefixAdapted k (fun ω : Fin N → α => svrgFold step init ω k) := by
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    simp only [svrgFold_succ step init _ (⟨k, hk⟩ : Fin N)]
    exact PrefixAdapted.sample (i := ⟨k, hk⟩) (ih (Nat.le_of_succ_le hk)) step

end

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {m K : ℕ} (f : ι → H → ℝ) (η : ℝ) (s : H)

noncomputable def svrgStep (x : H) (i : ι) : H :=
  x - η • controlVariate f x (componentGradients f s) i

theorem svrgStep_self (i : ι) :
    svrgStep f η s s i = s - η • uniformMean (fun a => gradient (f a) s) := by
  simp [svrgStep, controlVariate, componentGradients]
  rfl

theorem svrgStep_singleton (hn : Fintype.card ι = 1) (x : H) (i : ι) :
    svrgStep f η s x i = gradientDescent (f i) η x 1 := by
  have := Fintype.card_le_one_iff_subsingleton.mp hn.le
  rw [gradientDescent_succ, gradientDescent_zero]
  simp [svrgStep, controlVariate, uniformMean, hn, Fintype.sum_subsingleton _ i]

noncomputable def svrgInner (ω : Fin m → ι) : ℕ → H :=
  svrgFold (fun i x => svrgStep f η s x i) s ω

@[simp] theorem svrgInner_zero (ω : Fin m → ι) : svrgInner f η s ω 0 = s := rfl

theorem svrgInner_succ (ω : Fin m → ι) (j : Fin m) :
    svrgInner f η s ω (j.val + 1) = svrgStep f η s (svrgInner f η s ω j.val) (ω j) :=
  svrgFold_succ (fun i x => svrgStep f η s x i) s ω j

theorem svrgInner_adapted {j : ℕ} (hj : j ≤ m) :
    PrefixAdapted j (fun ω : Fin m → ι => svrgInner f η s ω j) :=
  svrgFold_adapted _ _ hj

noncomputable def svrgSnapshot (ω : Fin m → ι) : H :=
  uniformMean fun j : Fin m => svrgInner f η s ω j.val

theorem svrgSnapshot_eq (ω : Fin m → ι) :
    svrgSnapshot f η s ω = (m : ℝ)⁻¹ • ∑ j ∈ range m, svrgInner f η s ω j := by
  rw [svrgSnapshot, uniformMean, Fintype.card_fin, Fin.sum_univ_eq_sum_range]

@[simp] theorem svrgSnapshot_one (ω : Fin 1 → ι) : svrgSnapshot f η s ω = s := by
  simp [svrgSnapshot_eq]

noncomputable def svrgOrbit (ω : Fin K → Fin m → ι) : ℕ → H :=
  svrgFold (fun ξ x => svrgSnapshot f η x ξ) s ω

@[simp] theorem svrgOrbit_zero (ω : Fin K → Fin m → ι) : svrgOrbit f η s ω 0 = s := rfl

theorem svrgOrbit_succ (ω : Fin K → Fin m → ι) (k : Fin K) :
    svrgOrbit f η s ω (k.val + 1) = svrgSnapshot f η (svrgOrbit f η s ω k.val) (ω k) :=
  svrgFold_succ (fun ξ x => svrgSnapshot f η x ξ) s ω k

theorem svrgOrbit_adapted {k : ℕ} (hk : k ≤ K) :
    PrefixAdapted k (fun ω : Fin K → Fin m → ι => svrgOrbit f η s ω k) :=
  svrgFold_adapted _ _ hk

theorem svrgOrbit_one (ω : Fin K → Fin 1 → ι) {k : ℕ} (hk : k ≤ K) :
    svrgOrbit f η s ω k = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [svrgOrbit_succ _ _ _ _ ⟨k, hk⟩, svrgSnapshot_one, ih (Nat.le_of_succ_le hk)]

noncomputable def svrgQuery (i : ι) (x : H) : H × ℕ := (gradient (f i) x, 1)

noncomputable def svrgCountedInner (ω : Fin m → ι) : ℕ → H × H × ℕ :=
  let pass := fun i => svrgQuery f i s
  let avg := uniformMean fun i => (pass i).1
  svrgFold (fun i z =>
    let a := svrgQuery f i z.1
    let b := svrgQuery f i s
    (z.1 - η • (a.1 - b.1 + avg), z.2.1 + z.1, z.2.2 + a.2 + b.2))
    (s, 0, ∑ i, (pass i).2) ω

theorem svrgCountedInner_eq (ω : Fin m → ι) {j : ℕ} (hj : j ≤ m) :
    svrgCountedInner f η s ω j =
      (svrgInner f η s ω j, ∑ r ∈ range j, svrgInner f η s ω r, Fintype.card ι + 2 * j) := by
  induction j with
  | zero => simp [svrgCountedInner, svrgFold, svrgQuery]
  | succ j ih =>
    have he := ih (Nat.le_of_succ_le hj)
    unfold svrgCountedInner at he ⊢
    rw [svrgFold_succ _ _ _ ⟨j, hj⟩, he, sum_range_succ, svrgInner_succ _ _ _ _ ⟨j, hj⟩]
    simp only [svrgQuery, Nat.mul_succ, ← Nat.add_assoc]
    rfl

noncomputable def svrgCountedRun (ω : Fin K → Fin m → ι) : ℕ → H × ℕ :=
  svrgFold (fun ξ z =>
    let out := svrgCountedInner f η z.1 ξ m
    ((m : ℝ)⁻¹ • out.2.1, z.2 + out.2.2)) (s, 0) ω

theorem svrgCountedRun_eq (ω : Fin K → Fin m → ι) {k : ℕ} (hk : k ≤ K) :
    svrgCountedRun f η s ω k = (svrgOrbit f η s ω k, k * (Fintype.card ι + 2 * m)) := by
  induction k with
  | zero => simp [svrgCountedRun, svrgFold]
  | succ k ih =>
    have he := ih (Nat.le_of_succ_le hk)
    unfold svrgCountedRun at he ⊢
    rw [svrgFold_succ _ _ _ ⟨k, hk⟩, he, svrgCountedInner_eq _ _ _ _ le_rfl,
      svrgOrbit_succ _ _ _ _ ⟨k, hk⟩, svrgSnapshot_eq, Nat.succ_mul k]

noncomputable def svrgRate (L μ η : ℝ) (m : ℕ) : ℝ :=
  (1 / (μ * η * m) + 2 * L * η) / (1 - 2 * L * η)

variable {η} {L μ : ℝ}

theorem svrgRate_pos (hL : 0 < L) (hμ : 0 < μ) (hη : 0 < η) (hstep : 2 * L * η < 1)
    (hm : 0 < m) : 0 < svrgRate L μ η m := by
  unfold svrgRate
  exact div_pos (by positivity) (sub_pos.mpr hstep)

theorem svrgRate_le_two_thirds (hL : 0 < L) (hμ : 0 < μ) (hm : 32 * L / μ ≤ m) :
    svrgRate L μ (1 / (8 * L)) m ≤ 2 / 3 := by
  have h : 4 ≤ μ * (1 / (8 * L)) * m := by
    field_simp
    linarith only [(div_le_iff₀ hμ).mp hm]
  rw [svrgRate, show 2 * L * (1 / (8 * L)) = 1 / 4 by field_simp; norm_num]
  rw [div_le_iff₀ (by norm_num)]
  linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) h]

end Optimlib
