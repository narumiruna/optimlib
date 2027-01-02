module

public import Optimlib.Analysis.RowDomain
public import Optimlib.Analysis.PolynomialTests
import Optimlib.Analysis.RowCatalogue

@[expose] public section

set_option autoImplicit false

namespace Optimlib.AuxiliaryRows

open Finset PolynomialCount RowTest Real
open scoped Classical BigOperators

variable {σ β Θ Ω : Type} [Fintype σ] [DecidableEq σ] [Fintype β] [Fintype Ω]
  {M L D C J : ℕ} {S : Finset σ} {p ρ : ℕ → ℝ} {η : ℝ} {U : ℕ → Finset σ}
  {F : ℕ → Θ → Fin M → Ω → ℝ}

private theorem on_graph {α δ Z : Type} [Fintype α] [Fintype δ] (x : α → Z) (y : δ → Z)
    (P : (α ⊕ δ) × Z → Prop) :
    (∀ t ∈ graph x y, P t) ↔ (∀ a, P (.inl a, x a)) ∧ ∀ b, P (.inr b, y b) := by
  simp [graph, Sum.forall]

/-- Tang and Lim, arXiv:2612.27844, Appendix D, (115)–(122). -/
theorem covers_of_ratios (c : Chart σ β Θ S D C) (hD : 1 ≤ D)
    (hv : (mesh M L J η ρ F).Valid L p) (hJ : 0 < J) (hη : 0 ≤ η) (hsmall : L * η < 1)
    (hρ : ∀ h ∈ Icc 1 L, 0 < ρ h)
    (hf : ∀ i ∈ Icc 1 L, (U i).card < M → ∀ j x, c.Ratio (U i) (fun θ => F i θ j x)) :
    (mesh M L J η ρ F).Covers M L c.slots p (fun i => (U i).card) := by
  intro i hi hdim α _ h _ hh
  let A := α ⊕ ↥(occurrences M p i)
  let Z := Fin M × Ω × Fin (J + 1)
  let T := A × Z
  let stage : A → ℕ := Sum.elim h (fun b => b.val.1)
  let up : A → Bool := Sum.elim (fun _ => true) (fun _ => false)
  let gap := (↑(L - i : ℕ) : ℝ) * η
  let fit (t : T) (θ : Θ) := F i θ t.2.1 t.2.2.1
  let level (t : T) := (if up t.1 then threshold t.2.2.2 + gap
    else threshold t.2.2.2 - gap) * ρ (stage t.1)
  have hpos (a : A) : 0 < ρ (stage a) := by
    have hl : stage a ∈ Icc 1 i := by
      cases a with
      | inl a => exact hh a
      | inr b => exact (mem_sigma.mp b.property).1
    exact hρ _ (mem_Icc.mpr ⟨(mem_Icc.mp hl).1, (mem_Icc.mp hl).2.trans (mem_Icc.mp hi).2⟩)
  have hg : 0 ≤ gap := by unfold gap; positivity
  have hg' : gap < 1 := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le L i)) hη).trans_lt hsmall
  have hn (t : T) : 0 ≤ level t := by
    refine mul_nonneg ?_ (hpos _).le
    have ht := (threshold_bounds hJ t.2.2.2).1
    split <;> linarith only [hg, hg', ht]
  obtain ⟨f, hc, hlist⟩ := c.compress_ratios hD (fun _ => U i) fit (fun t => up t.1) level hn
    fun t => hf i hi hdim t.2.1 t.2.2.1
  refine cover_of_catalogue hv hi h hh f hc ?_
  rintro x y ⟨θ, hx, hy⟩
  have hpass : ∀ t ∈ graph x y, Chart.Pass (up t.1) (level t) (fit t θ) := by
    exact (on_graph x y _).mpr ⟨fun a => (hx a).resolve_left
      (Nat.ne_of_gt (mem_Icc.mp hi).1), hy⟩
  obtain ⟨s, hs, hsize, θ', ht, hz, he⟩ := hlist (graph x y) ⟨θ, hpass⟩
  obtain ⟨hx', hy'⟩ := (on_graph x y _).mp hz
  refine ⟨s, hs, hsize s (Subset.refl _) _ (fun _ _ => Subset.refl _), θ', ht, fun a => .inr (hx' a), hy', ?_⟩
  intro b hb
  refine Or.inr ((he _ hb).le.trans ?_)
  exact mul_le_mul_of_nonneg_right ((sub_le_self _ hg).trans (le_add_of_nonneg_right hg))
    (hpos (.inr b)).le

variable [NeZero M] [Nonempty Ω] {W : ℝ} {m : ℕ}

/-- Tang and Lim, arXiv:2612.27844, Appendix D, Lemma 14. -/
theorem fit_le_of_ratios (c : Chart σ β Θ S D C) (hD : 1 ≤ D)
    (hW : 2 ≤ W) (hm : 1 ≤ m) (hL : 1 ≤ L) (hL' : (L : ℝ) ≤ W ^ m)
    (hp : Schedule L p) (hmin : (W ^ m)⁻¹ ≤ p L)
    (hρ : ∀ h ∈ Icc 1 L, 0 < ρ h) (hmono : AntitoneOn ρ (Set.Icc 1 L))
    (hF : ∀ i ∈ Icc 2 L, ∀ θ j x, |F i θ j x - F (i - 1) θ j x| ≤ (W ^ (4 * m))⁻¹ * ρ (i - 1))
    (hf : ∀ i ∈ Icc 1 L, (U i).card < M → ∀ j x, c.Ratio (U i) (fun θ => F i θ j x)) :
    (𝔼 x, if Fits p ρ L F x then (1 : ℝ) else 0) ≤
      c.slots ^ L * exp (38 * M * L) * ∏ i ∈ Icc 1 L, (p i / p (i-1)) ^ (M - (U i).card) := by
  obtain ⟨hJ, -, hsep, hs, hprob⟩ := resolution_bounds hW hm hL hL' hp hmin
  have hW' : 0 < W := by linarith only [hW]
  have hv := mesh_valid hJ (by positivity) hsep hprob hρ hmono hF
  exact fit_le_of_cover hW hm hL hL' (c.slots_pos hD) hp hmin hρ hmono hF
    (covers_of_ratios c hD hv hJ (by positivity) hs hρ hf)

open scoped RealInnerProductSpace in
theorem target_le_of_ratios {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : Chart σ β Θ S D C) (hD : 1 ≤ D)
    {R : ℝ} {a : ℕ → Θ → Fin M → E} {z : Fin M → Ω → E}
    (hW : 2 ≤ W) (hm : 1 ≤ m) (hR : W ^ m ≤ R) (hL : 1 ≤ L) (hL' : (L : ℝ) ≤ W ^ m)
    (hp : Schedule L p) (hmin : (W ^ m)⁻¹ ≤ p L)
    (hρ : ∀ h ∈ Icc 1 L, 0 < ρ h) (hmono : AntitoneOn ρ (Set.Icc 1 L))
    (hz : ∀ j x, ‖z j x‖ ≤ R) (ha : ∀ θ, Domain L R ρ a θ)
    (hf : ∀ i ∈ Icc 1 L, (U i).card < M → ∀ j x, c.Ratio (U i) (fun θ => ⟪a i θ j, z j x⟫)) :
    (𝔼 x, if Target L R p ρ a z x then (1 : ℝ) else 0) ≤
      c.slots ^ L * exp (38 * M * L) * ∏ i ∈ Icc 1 L, (p i / p (i-1)) ^ (M - (U i).card) := by
  let G i θ j x := ⟪a i θ j, z j x⟫
  have hG : ∀ i ∈ Icc 2 L, ∀ θ j x, |G i θ j x - G (i-1) θ j x| ≤ (W ^ (4 * m))⁻¹ * ρ (i-1) :=
    fun i hi θ => residual_step hW hm hR hρ hz i hi ⟨θ, ha θ⟩
  refine le_trans (expect_le_expect fun x _ => ?_)
    (fit_le_of_ratios c hD hW hm hL hL' hp hmin hρ hmono hG hf)
  split
  · rename_i ht
    obtain ⟨θ, hf', hθ⟩ := ht.fits (hW.trans ((le_self_pow₀ (one_lt_two.trans_le hW).le
      (Nat.ne_of_gt hm)).trans hR)) hL (hL'.trans hR) hρ hmono hz
    exact (ite_eq_left (show Fits p ρ L G x from ⟨θ.val, hf', hθ⟩)).ge
  · split <;> simp

end Optimlib.AuxiliaryRows
