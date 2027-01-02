module

public import Optimlib.Cone.PositiveSemidefinite.TranslationPatch
import Optimlib.Cone.PositiveSemidefinite.TranslationDrift

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

variable {n m W J q : ℕ} {s N r : ℝ} {b : Bool}

local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "Y" => EuclideanSpace ℝ (Sym2 (Fin n))
local notation "Grid" => SymmetricGrid n m W
local notation "H" => (W : ℝ) ^ (1 / 100 : ℝ)
local notation "P" => gridSystem n m W

private theorem sub_le {a b c d t : ℝ} (h : |a - c| ≤ t) (h' : |d - b| ≤ t) :
    a - b - (c - d) ≤ 2 * t := by linarith only [(abs_le.mp h).2, (abs_le.mp h').2]

/-- Tang and Lim, arXiv:2612.27844, Appendix C, (30)–(34) and (39). -/
theorem arrangement_of_patches {a : Spaces n m} {e : X} {f : Y} {g : Fin J → Finset Grid}
    {x : Grid → X} {y : Grid → Y} (hw : Scale W N) (hq : 1 ≤ q)
    (hi : (Fintype.card (Fin m) : ℝ) ≤ N)
    (hj : (Fintype.card (Sym2 (Fin n)) : ℝ) ≤ N)
    (hd : (Fintype.card (Fin m) : ℝ) * Fintype.card (Sym2 (Fin n)) ≤ N)
    (hv : (P).valid a s) (hs : Stable W a.1) (ht : Stable W a.2)
    (hx : ∀ j, Patch a.1 W N r q b e x (g j))
    (hy : ∀ j, Patch a.2 W N r q (!b) f y (g j))
    (hin : ∀ i, ∀ u ∈ g i, Inside a.1 W r q b (x u) ∧ Inside a.2 W r q (!b) (y u))
    (hne : ∀ i j, ∀ u ∈ g i, ∀ v ∈ g j, i = j ↔
      Same a.1 W r q b (x u) (x v) ∧ Same a.2 W r q (!b) (y u) (y v)) :
    Nonempty (Arrangement a s q g x y) := by
  choose D hA hD hr herr using fun j => (hx j).shift (hy j) hw hq hd
  let c (j : Fin J) := ((hx j).c, (hy j).c)
  have hcmp (i j : Fin J) (hij : i ≠ j) (u : Grid) (hu : u ∈ g i) (v : Grid) (hv' : v ∈ g j) :
      ((H) ^ 29)⁻¹ / (q : ℝ) ^ 2 ≤ gap (x u) (x v) (y u) (y v) (c i) (c j) ∧
      2 * (N ^ 3 * (H) ^ 60 / q * (‖x u - x v‖ + ‖y u - y v‖) +
        (H) ^ 98 * (radius H N q (!b) * ‖x u - x v‖ + radius H N q b * ‖y u - y v‖)) ≤
        H * ((H) ^ 75 + (H) ^ 88) * gap (x u) (x v) (y u) (y v) (c i) (c j) := by
    dsimp only [gap, c]
    rw [(hx i).location u hu, (hx j).location v hv', (hy i).location u hu, (hy j).location v hv']
    exact site_comparison hw hq hv.1 hv.2.1 hs ht hi hj ((hx i).normal u hu).1
      ((hx j).normal v hv').1 ((hy i).normal u hu).1 ((hy j).normal v hv').1
      (hin i u hu).1 (hin j v hv').1 (hin i u hu).2 (hin j v hv').2
      (mt (hne i j u hu v hv').mpr hij)
  refine ⟨⟨fun j => ((hx j).next, (hy j).next), c, D, ?_, fun j => ⟨(hx j).le, (hy j).le⟩,
    hA, hD, ?_, hr, fun i j h u hu v hv => (hcmp i j h u hu v hv).1, ?_⟩⟩
  · intro j
    exact ⟨(hx j).rational, (hy j).rational, (hx j).cost_le.trans (add_le_add_left hv.2.2.1 _),
      (hy j).cost_le.trans (add_le_add_left hv.2.2.2 _)⟩
  · intro j u hu v hv
    have ha := (hx j).dist u hu
    have hb := (hy j).dist v hv
    exact (mul_le_mul ha hb Metric.infDist_nonneg (Metric.infDist_nonneg.trans ha)).trans
      (radius_product hw hq b)
  · intro i l j l' hij u hu v hv z hz z' hz' hb hb'
    have h₁ := herr i l u hu (x v) (y v) ((hx j).normal v hv).2.1 ((hy j).normal v hv).2.1 z hz hb
    have h₂ := herr j l' v hv (x u) (y u) ((hx i).normal u hu).2.1 ((hy i).normal u hu).2.1 z' hz' hb'
    rw [norm_sub_rev (x v), norm_sub_rev (y v)] at h₂
    exact (sub_le h₁ h₂).trans (hcmp i j hij u hu v hv).2

end Optimlib.TranslationCount
