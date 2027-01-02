module

public import Optimlib.Cone.PositiveSemidefinite.TranslationSite
public import Optimlib.Cone.PositiveSemidefinite.TranslationSpanning
public import Optimlib.Cone.PositiveSemidefinite.TranslationRounding
import Optimlib.Cone.PositiveSemidefinite.TranslationTarget
import Optimlib.Analysis.TranslationCrossError
import Optimlib.Analysis.TranslationScale

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.TranslationCount

open RationalSubspace PenalizedMinimizer TranslationError
open scoped RealInnerProductSpace

variable {Ω ι : Type*} [Fintype ι] {W N r : ℝ} {q : ℕ} {b : Bool}

local notation "H" => W ^ (1 / 100 : ℝ)
local notation "V" => EuclideanSpace ℝ ι

structure Patch (E : Submodule ℝ (ι → ℝ)) (W N r : ℝ) (q : ℕ) (b : Bool)
    (e : V) (x : Ω → V) (g : Finset Ω) where
  next : Submodule ℝ (ι → ℝ)
  c : V
  rational : IsRational next
  cost_le : cost W next ≤ cost W E + weight W q
  le : E ≤ next
  dist : ∀ u ∈ g, distance (x u) next ≤ radius (W ^ (1 / 100 : ℝ)) N q b
  location : ∀ u ∈ g, c = site E W r q b (x u)
  center_fixed : residual E c = c
  center_bound : ‖c‖ ≤ 2
  direction : Direction E (N * (W ^ (1 / 100 : ℝ)) ^ (3 : ℕ)) e
  normal : ∀ u ∈ g, Normalized E e (x u)
  frame : Frame E (x '' (g : Set Ω)) N (W ^ (1 / 100 : ℝ)) q

theorem Stable.patch {E : Submodule ℝ (ι → ℝ)} {e : V} {x : Ω → V} {g : Finset Ω}
    (hs : Stable W E) (hE : IsRational E) (hw : Scale W N) (hq : 1 ≤ q)
    (hd : (Fintype.card ι : ℝ) ≤ N) (hd' : 10 * (Fintype.card ι : ℝ) ^ 2 ≤ N)
    (hg : g.Nonempty) (he : Direction E (N * (H) ^ 3) e)
    (hx : ∀ u ∈ g, Normalized E e (x u))
    (hi : ∀ u ∈ g, Inside E W r q b (x u))
    (hj : ∀ u ∈ g, ∀ v ∈ g, Same E W r q b (x u) (x v))
    (hm : ∀ u ∈ g, ∀ t : ℕ, 1 ≤ t → t < q → ¬ Close H E (x u) t) :
    Nonempty (Patch E W N r q b e x g) := by
  obtain ⟨u, hu⟩ := hg
  obtain ⟨hv, -, hn⟩ := hx u hu
  let S := x '' (g : Set Ω)
  obtain ⟨F, hle, hf, hc, hdist⟩ := extend_site (S := S) (r := r) (b := b)
    hw hd hq hE hv hn (by rintro _ ⟨w, hw, rfl⟩; exact ⟨hi w hw, hj w hw u hu⟩) ⟨_, hu, rfl⟩
  obtain ⟨a⟩ := hs.frame (S := S) hE hw hd' hq he (hx u hu) (hm u hu) (by
    rintro _ ⟨v, hv', rfl⟩
    exact (hj v hv' u hu).dist_le hw hd hq (hx v hv').1 hv (hi v hv') (hi u hu))
  refine ⟨⟨F, site E W r q b (x u), hf, hc, hle, fun v h => hdist _ ⟨_, h, rfl⟩,
    fun v h => (hj u hu v h).site_eq, site_fixed .., ?_, he, hx, a⟩⟩
  apply (norm_le_norm_add_norm_sub (x u) _).trans
  linarith only [hn, site_bounds hw hd hq hv (hi u hu), (hw.cell_bounds hq).2.2]

variable {n m : ℕ} {E : Submodule ℝ (Fin m → ℝ)} {F : Submodule ℝ (Sym2 (Fin n) → ℝ)}
  {e : EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Sym2 (Fin n))}
  {x : Ω → EuclideanSpace ℝ (Fin m)} {y : Ω → EuclideanSpace ℝ (Sym2 (Fin n))} {g : Finset Ω}

local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "Y" => EuclideanSpace ℝ (Sym2 (Fin n))

/-- Tang and Lim, arXiv:2612.27844, Appendix C.2–C.3, (34), (108)–(109). -/
theorem Patch.shift (a : Patch E W N r q b e x g) (d : Patch F W N r q (!b) f y g)
    (hw : Scale W N) (hq : 1 ≤ q)
    (hd : (Fintype.card (Fin m) : ℝ) * Fintype.card (Sym2 (Fin n)) ≤ N)
    (l : Fin (multiplicity W q)) :
    ∃ z : Shift n m, shiftMap z ∈ annihilator E F ∧ ‖shiftMap z‖ ≤ W ^ (0.97 : ℝ) ∧
      (∀ u ∈ g, ∀ v ∈ g, |discrepancy (a.c, d.c) H q l.val z (x u) (y v)| ≤
        H / 2 * ((H) ^ 62 / (q : ℝ) ^ 2)) ∧
      ∀ u ∈ g, ∀ x' : X, ∀ y' : Y, ⟪e,x'⟫ = 1 → ⟪f,y'⟫ = 1 →
      ∀ w : Shift n m, shiftMap w ∈ annihilator a.next d.next → ‖shiftMap w‖ ≤ (H) ^ 98 →
        let R := discrepancy (a.c, d.c) H q l.val (z + w)
        |R x' (y u) - R (x u) y'| ≤
          N ^ 3 * (H) ^ 60 / q * (‖x u - x'‖ + ‖y u - y'‖) +
          (H) ^ 98 * (radius H N q (!b) * ‖x u - x'‖ + radius H N q b * ‖y u - y'‖) := by
  obtain ⟨ht, ht'⟩ := shift_bounds hw.width hq l
  obtain ⟨z, hz, hb, he, hf, hc⟩ := round_target (c := (a.c, d.c)) a.frame d.frame hw
    (Nat.cast_pos.mpr hq) hd a.direction d.direction a.center_fixed d.center_fixed
    a.center_bound d.center_bound ht ht'.le
  refine ⟨z, hz, hb, ?_, ?_⟩
  · intro u hu v hv
    have heq := hc _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [sub_apply, inner_sub_right, inner_target (a.normal u hu).2.1
      (d.normal v hv).2.1] at heq
    exact heq
  · intro u hu x' y' hx hy w ha hnorm
    have hh := cross_error ha hnorm (a.dist u hu) (d.dist u hu)
      (he _ ⟨u, hu, rfl⟩) (hf _ ⟨u, hu, rfl⟩) x' y'
    dsimp only [discrepancy]
    rw [map_add, add_apply, add_apply,
      inner_add_right, inner_add_right, add_sub_right_comm, add_sub_right_comm (⟪x u, shiftMap z y'⟫)]
    rw [add_apply, add_apply, sub_apply,
      sub_apply, inner_add_right, inner_add_right, inner_sub_right,
      inner_sub_right, inner_target hx (d.normal u hu).2.1, inner_target (a.normal u hu).2.1 hy] at hh
    exact hh

end Optimlib.TranslationCount
