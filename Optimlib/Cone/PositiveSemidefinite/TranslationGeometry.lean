module

public import Optimlib.Analysis.TranslationDenominator
public import Optimlib.Cone.PositiveSemidefinite.TranslationRecovery
import Optimlib.Analysis.TranslationScale

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.TranslationCount

open PenalizedMinimizer Real
open scoped RealInnerProductSpace Classical

variable {ι : Type*} [Fintype ι] (n m W : ℕ)

local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "Y" => EuclideanSpace ℝ (Sym2 (Fin n))
local notation "Grid" => SymmetricGrid n m W
local notation "P" => gridSystem n m W
local notation "H" => (W : ℝ) ^ (1 / 100 : ℝ)
local notation "d" => n * (n + 1) / 2
local notation "Tag" => Fin (2 * m) × Fin (2 * (d)) × Bool

/-- Tang and Lim, arXiv:2612.27844, (23). -/
def Direction (E : Submodule ℝ (ι → ℝ)) (b : ℝ) (e : EuclideanSpace ℝ ι) : Prop :=
  (∀ i, ∃ k : ℤ, e i = (k : ℝ)) ∧ ‖e‖ ≤ b ∧ ∀ z : EuclideanSpace ℝ ι, z.ofLp ∈ E → ⟪e, z⟫ = 0

def Normalized (E : Submodule ℝ (ι → ℝ)) (e x : EuclideanSpace ℝ ι) : Prop :=
  residual E x = x ∧ ⟪e, x⟫ = 1 ∧ ‖x‖ ≤ 1

theorem Direction.normalized {E : Submodule ℝ (ι → ℝ)} {b : ℝ} {e x : EuclideanSpace ℝ ι}
    (h : Direction E b e) (hp : 0 < distance x E) (he : distance x E ≤ ⟪e, x⟫) :
    Normalized E e (normal E e x) := by
  refine ⟨?_, normal_bounds hp he h.2.2⟩
  rw [residual, Submodule.starProjection_eq_self_iff]
  exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)

/-- Tang and Lim, arXiv:2612.27844, Appendix C.1–C.3. -/
structure Geometry : Prop where
  directions : ∀ a s, (gridSystem n m W).valid a s → s < 0.001 * m →
    Stable W a.1 → Stable W a.2 →
    ∃ (e : Fin (2 * m) → X) (f : Fin (2 * (d)) → Y),
      (∀ i, Direction a.1 ((n : ℝ) ^ 10 * (H) ^ 3) (e i)) ∧
      (∀ i, Direction a.2 ((n : ℝ) ^ 10 * (H) ^ 3) (f i)) ∧
      (∀ x : X, ∃ i, distance x a.1 ≤ ⟪e i, x⟫) ∧ ∀ y : Y, ∃ i, distance y a.2 ≤ ⟪f i, y⟫
  rounding : ∀ a s, (gridSystem n m W).valid a s → s < 0.001 * m →
    Stable W a.1 → Stable W a.2 →
    ∀ (T : Finset Grid), T.Nonempty → ∀ (x : Grid → X) (y : Grid → Y)
      (e : Fin (2 * m) → X) (f : Fin (2 * (d)) → Y) (q : Grid → ℕ) (tag : Grid → Tag),
      (∀ u ∈ T, Direction a.1 ((n : ℝ) ^ 10 * (H) ^ 3) (e (tag u).1) ∧
        Direction a.2 ((n : ℝ) ^ 10 * (H) ^ 3) (f (tag u).2.1) ∧
        Normalized a.1 (e (tag u).1) (x u) ∧ Normalized a.2 (f (tag u).2.1) (y u) ∧
        1 ≤ q u ∧ (q u : ℝ) ≤ (H) ^ (26 * m) ∧
        (if (tag u).2.2 then Close H a.1 (x u) (q u) else Close H a.2 (y u) (q u)) ∧
        ∀ t : ℕ, 1 ≤ t → t < q u → ¬ Close H a.1 (x u) t ∧ ¬ Close H a.2 (y u) t) →
      ∃ (near : Grid → X × Y) (coords : Grid → Fin (d) → ℝ),
        ∀ g : Groups W T q tag near coords, Nonempty (Arrangement a s (q g.seed) g.group x y)

/-- Tang and Lim, arXiv:2612.27844, (37), with the normalized error scaled by q². -/
def Precision (W m : ℕ) (τ ε : ℝ) : Prop :=
  ∀ a b q : ℝ, τ < a → τ < b → q ^ 2 ≤ (W : ℝ) ^ m → ε / (a * b) * q ^ 2 ≤ 1 / 4

variable {n m W} {a : Spaces n m} {s τ ε : ℝ} {T : Finset (SymmetricGrid n m W)}
  {x : SymmetricGrid n m W → EuclideanSpace ℝ (Fin m)}
  {y : SymmetricGrid n m W → EuclideanSpace ℝ (Sym2 (Fin n))}

/-- Tang and Lim, arXiv:2612.27844, §§4.1–4.2. -/
theorem Geometry.step (h : Geometry n m W) (hn : 2 ≤ n) (hd : m < d)
    (hw : (n : ℝ) ^ 100000 ≤ W) (hne : T.Nonempty) (hv : (P).valid a s) (hs : s < 0.001 * m)
    (hE : Stable W a.1) (hF : Stable W a.2) (ht : 0 ≤ τ) (hp : Precision W m τ ε)
    (hc : Cross T x y ε) (hr : ∀ u ∈ T, τ < distance (x u) a.1 ∧ τ < distance (y u) a.2) :
    Nonempty (Step (P) T a W s) := by
  obtain ⟨hw', htag, hd', hm, hH⟩ := group_scale hn hd.le
    (show d ≤ n ^ 2 from Nat.div_le_of_le_mul (by nlinarith only [hn])) hw
  obtain ⟨e, f, he, hf, he', hf'⟩ := h.directions a s hv hs hE hF
  choose i hi using fun u => he' (x u)
  choose j hj using fun u => hf' (y u)
  let A (u : Grid) := normal a.1 (e (i u)) (x u)
  let B (u : Grid) := normal a.2 (f (j u)) (y u)
  choose q hq hq' hclose hmin using fun u =>
    exists_denominator hm a.1 a.2 (e (i u)) (x u) (f (j u)) (y u)
  let tag (u : Grid) : Tag := (i u, j u, decide (Close H a.1 (A u) (q u)))
  obtain ⟨near, coords, hround⟩ := h.rounding a s hv hs hE hF T hne A B e f q tag (by
    intro u hu
    refine ⟨he _, hf _, (he _).normalized (ht.trans_lt (hr u hu).1) (hi u),
      (hf _).normalized (ht.trans_lt (hr u hu).2) (hj u), hq u, hq' u, ?_, hmin u⟩
    simp only [tag, decide_eq_true_eq]
    split
    · assumption
    · exact (hclose u).resolve_left (by assumption))
  have htag' : 16 * (Fintype.card (Tag) : ℝ) ≤ (W : ℝ) ^ (0.09 : ℝ) := by
    refine le_trans (le_of_eq ?_) htag
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    ring
  obtain ⟨b⟩ := exists_groups hw' htag' ((Nat.zero_le m).trans_lt hd)
    (Fintype.card_fin _).le hd' hne (fun u _ => hq u) tag near coords
  obtain ⟨r⟩ := hround b
  have hpos : 0 < (q b.seed : ℝ) := Nat.cast_pos.mpr b.pos
  have hqW := TranslationError.sq_le hw' rfl hpos (hq' b.seed) (le_refl _)
  have hc' (u v : Grid) (hu : u ∈ T) (hv : v ∈ T) (z z' : Shift n m)
      (hz : z ∈ (P).shifts a) (hz' : z' ∈ (P).shifts a) (hzv : gridPoint u + z = gridPoint v + z') :
      ⟪A u, shiftMap (z - z') (B v)⟫ ≤ 1 / 4 / (q b.seed : ℝ) ^ 2 := by
    have h₁ := (hr u hu).1.trans_le (hi u)
    have h₂ := (hr v hv).2.trans_le (hj v)
    exact (hc.normalized hu hv hz hz' hzv _ _ (ht.trans_lt h₁) (ht.trans_lt h₂)).trans
      ((le_div_iff₀ (by positivity)).mpr (hp _ _ _ h₁ h₂ hqW))
  refine ⟨b.step hw' r.next r.D r.valid (fun j => shifts_anti (r.extends_le j))
    r.allowed r.short ?_⟩
  intro k l k' l' u hu v hv z hz z' hz' hb hb' hcol
  change gridPoint u + _ + _ = gridPoint v + _ + _ at hcol
  rw [add_assoc, add_assoc] at hcol
  have h₁ := ((P).shifts a).add_mem (r.allowed k l) (shifts_anti (r.extends_le k) hz)
  have h₂ := ((P).shifts a).add_mem (r.allowed k' l') (shifts_anti (r.extends_le k') hz')
  have hpow : (H) ^ 98 = (W : ℝ) ^ (0.98 : ℝ) := by
    rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  exact r.recover hH hpos l l' hu hv hz hz' (hb.trans_eq hpow.symm) (hb'.trans_eq hpow.symm)
    (hc' u v (b.subset _ hu) (b.subset _ hv) _ _ h₁ h₂ hcol)
    (hc' v u (b.subset _ hv) (b.subset _ hu) _ _ h₂ h₁ hcol.symm)

end Optimlib.TranslationCount
