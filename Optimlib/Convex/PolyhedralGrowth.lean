module

public import Optimlib.Algorithm.ProximalErrorBound
public import Optimlib.Convex.PolyhedralFunction
public import Optimlib.Variational.Hoffman

@[expose] public section

set_option autoImplicit false

open Metric Set
open scoped RealInnerProductSpace

namespace Optimlib

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {g : H → EReal}

theorem IsPolyhedralFunction.convex (hpoly : IsPolyhedralFunction g) :
    Convex ℝ (realEpigraph g) :=
  IsPolyhedralSet.convex hpoly

theorem IsPolyhedralFunction.lowerSemicontinuous (hpoly : IsPolyhedralFunction g) :
    LowerSemicontinuous g :=
  lowerSemicontinuous_iff_isClosed_realEpigraph.mpr (IsPolyhedralSet.isClosed hpoly)

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ Y]
  {ι : Type*} [Fintype ι] {C : Set H}

theorem IsPolyhedralSet.exists_hoffman_rows (hC : IsPolyhedralSet C)
    (a : ι → H →L[ℝ] ℝ) (B : H →L[ℝ] Y) :
    ∃ M : ℝ, 0 < M ∧ ∀ (b : ι → ℝ) (y : Y),
      {z ∈ C | B z = y ∧ ∀ i, a i z ≤ b i}.Nonempty → ∀ x ∈ C,
      infDist x {z ∈ C | B z = y ∧ ∀ i, a i z ≤ b i} ≤
        M * (‖B x - y‖ + Real.sqrt (∑ i, max (a i x - b i) 0 ^ 2)) := by
  obtain ⟨κ, _, l, d, rfl⟩ := hC
  let A := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ⊕ ι => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Sum.elim l a))
  let e := (stdOrthonormalBasis ℝ Y).repr
  let T := e.toLinearIsometry.toContinuousLinearMap.comp B
  obtain ⟨M, hM, h⟩ := Mixed.exists_hoffman_infDist A T
  refine ⟨M, hM, fun b y hne x hx => ?_⟩
  let v := WithLp.toLp 2 (Sum.elim d b)
  have he : {z ∈ {w | ∀ j, l j w ≤ d j} | B z = y ∧ ∀ i, a i z ≤ b i} =
      Mixed.polyhedron A v T (e y) := by
    ext z
    change (∀ j, l j z ≤ d j) ∧ B z = y ∧ (∀ i, a i z ≤ b i) ↔
      (∀ i, Sum.elim l a i z ≤ Sum.elim d b i) ∧ e (B z) = e y
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, e.injective.eq_iff]
    tauto
  rw [he] at hne ⊢
  have hs : ‖(A x - v)⁺‖ ^ 2 = ∑ i, max (a i x - b i) 0 ^ 2 := by
    rw [Mixed.norm_posPart_sq, Fintype.sum_sum_type]
    change (∑ j, max (l j x - d j) 0 ^ 2) + _ = _
    have hz (j : κ) : max (l j x - d j) 0 = 0 := max_eq_right (sub_nonpos.mpr (hx j))
    simp only [hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      zero_add]
    rfl
  rw [← hs, Real.sqrt_sq (norm_nonneg _), add_comm, ← e.norm_map (B x - y), map_sub]
  exact h _ _ hne x

variable {B : H →L[ℝ] Y} {h : Y → ℝ} {μ c : ℝ} {p x : H}

noncomputable def polyhedralResidual (B : H →L[ℝ] Y) (h : Y → ℝ) (g : H → EReal)
    (p x : H) : ℝ :=
  (g x).toReal - (g p).toReal + ⟪gradient h (B p), B (x - p)⟫

section

variable (hpoly : IsPolyhedralFunction g) (hg : IsProperFunction g) (hμ : 0 < μ)
  (hh : StrongConvexOn univ μ h) (hd : Differentiable ℝ h)
  (hp : p ∈ minimizers (compositeValue (h ∘ B) g) (Optimlib.effectiveDomain g))

include hpoly hg hμ hh hd hp

omit [FiniteDimensional ℝ Y] in
theorem IsPolyhedralFunction.optimality_support :
    -gradient (h ∘ B) p ∈ convexSubdiff g p := by
  have hc : ConvexOn ℝ univ (h ∘ B) :=
    (strongConvexOn_zero.mp (hh.mono hμ.le)).comp_linearMap B.toLinearMap
  rw [← zero_sub, ← mem_convexSubdiff_compositeObjective_iff hc
    (hd.comp B.differentiable) hg hpoly.convex,
    zero_mem_convexSubdiff_iff (isProperFunction_compositeObjective hg),
    isMinOn_compositeObjective_iff hg]
  exact hp

theorem IsPolyhedralFunction.polyhedralResidual_nonneg (hx : x ∈ Optimlib.effectiveDomain g) :
    0 ≤ polyhedralResidual B h g p x := by
  have hs := (hpoly.optimality_support hg hμ hh hd hp).2.2 x
  rw [← hg.coe_toReal hp.1, ← hg.coe_toReal hx, ← EReal.coe_add, EReal.coe_le_coe_iff,
    inner_neg_left, inner_gradient_left, fderiv_comp p (hd (B p)) B.differentiableAt,
    B.fderiv, ContinuousLinearMap.comp_apply] at hs
  rw [polyhedralResidual, inner_gradient_left]
  linarith only [hs]

theorem IsPolyhedralFunction.polyhedralResidual_gap_le (hx : x ∈ Optimlib.effectiveDomain g) :
    0 ≤ polyhedralResidual B h g p x ∧
    μ * ‖B (x - p)‖ ^ 2 / 2 + polyhedralResidual B h g p x ≤
      compositeValue (h ∘ B) g x - compositeValue (h ∘ B) g p := by
  refine ⟨hpoly.polyhedralResidual_nonneg hg hμ hh hd hp hx, ?_⟩
  have hs := add_inner_gradient_add_sq_le_of_strongConvexOn hh (mem_univ (B p))
    (mem_univ (B x)) (hd _)
  simp only [polyhedralResidual, compositeValue, Function.comp_apply, map_sub]
  linarith only [hs]

theorem IsPolyhedralFunction.mem_minimizers_iff_residual :
    x ∈ minimizers (compositeValue (h ∘ B) g) (Optimlib.effectiveDomain g) ↔
      x ∈ Optimlib.effectiveDomain g ∧ B x = B p ∧ polyhedralResidual B h g p x = 0 := by
  constructor
  · intro hx
    obtain ⟨hr, hle⟩ := hpoly.polyhedralResidual_gap_le hg hμ hh hd hp hx.1
    have hmin : compositeValue (h ∘ B) g x ≤ compositeValue (h ∘ B) g p := hx.2 hp.1
    have hs : μ * ‖B (x - p)‖ ^ 2 ≤ 0 := by linarith only [hr, hle, hmin]
    have he := nonpos_of_mul_nonpos_right hs hμ
    have hz := (sq_nonneg _).antisymm' he
    rw [sq_eq_zero_iff, norm_eq_zero, map_sub, sub_eq_zero] at hz
    have hn := mul_nonneg hμ.le (sq_nonneg ‖B (x - p)‖)
    exact ⟨hx.1, hz, le_antisymm (by linarith only [hle, hmin, hn]) hr⟩
  · rintro ⟨hx, he, hr⟩
    simp only [polyhedralResidual, map_sub, he, sub_self, inner_zero_right, add_zero,
      sub_eq_zero] at hr
    refine ⟨hx, fun y hy => le_trans ?_ (hp.2 hy)⟩
    simp [compositeValue, he, hr]

section Rows

variable [Nonempty ι] {a : ι → H →L[ℝ] ℝ} {b : ι → ℝ}
  (ha : ∀ z ∈ Optimlib.effectiveDomain g, (g z).toReal = ⨆ i, a i z + b i)

include ha

omit [Nonempty ι] in
theorem IsPolyhedralFunction.residual_row_le (hx : x ∈ Optimlib.effectiveDomain g) (i : ι) :
    max (a i x + b i - (g p).toReal + ⟪gradient h (B p), B (x - p)⟫) 0 ≤
      polyhedralResidual B h g p x := by
  refine max_le ?_ (hpoly.polyhedralResidual_nonneg hg hμ hh hd hp hx)
  rw [polyhedralResidual, ha x hx]
  have hi := le_ciSup (Finite.bddAbove_range fun j => a j x + b j) i
  exact add_le_add_left (sub_le_sub_right hi _) _

theorem IsPolyhedralFunction.minimizers_eq_rows :
    minimizers (compositeValue (h ∘ B) g) (Optimlib.effectiveDomain g) =
      {z ∈ Optimlib.effectiveDomain g | B z = B p ∧ ∀ i,
        a i z + b i - (g p).toReal + ⟪gradient h (B p), B (z - p)⟫ ≤ 0} := by
  ext z
  rw [hpoly.mem_minimizers_iff_residual hg hμ hh hd hp]
  refine and_congr_right fun hz => and_congr_right fun _ => ?_
  have hr := hpoly.polyhedralResidual_nonneg hg hμ hh hd hp hz
  rw [le_antisymm_iff, and_iff_left hr, polyhedralResidual, ha z hz, ← le_sub_iff_add_le,
    sub_le_iff_le_add, ciSup_le_iff (Finite.bddAbove_range _)]
  exact forall_congr' fun i => by constructor <;> intro <;> linarith

theorem IsPolyhedralFunction.exists_hoffman_residual :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Optimlib.effectiveDomain g,
      infDist x (minimizers (compositeValue (h ∘ B) g) (Optimlib.effectiveDomain g)) ≤
        M * (‖B (x - p)‖ + Real.sqrt (Fintype.card ι) * polyhedralResidual B h g p x) ∧
      infDist x (minimizers (compositeValue (h ∘ B) g) (Optimlib.effectiveDomain g)) ≤
        (M * Real.sqrt (Fintype.card ι)) * (‖B (x - p)‖ + polyhedralResidual B h g p x) := by
  let u := gradient h (B p)
  let l (i : ι) := a i + (innerSL ℝ u).comp B
  let d (i : ι) := (g p).toReal + ⟪u, B p⟫ - b i
  have he (x : H) (i : ι) : l i x - d i =
      a i x + b i - (g p).toReal + ⟪gradient h (B p), B (x - p)⟫ := by
    change a i x + ⟪u, B x⟫ - ((g p).toReal + ⟪u, B p⟫ - b i) = _
    rw [map_sub, inner_sub_right]
    unfold u
    ring
  have hs : minimizers (compositeValue (h ∘ B) g) (Optimlib.effectiveDomain g) =
      {z ∈ Optimlib.effectiveDomain g | B z = B p ∧ ∀ i, l i z ≤ d i} := by
    rw [hpoly.minimizers_eq_rows hg hμ hh hd hp ha]
    simp only [← he, sub_nonpos]
  obtain ⟨M, hM, hbound⟩ := hpoly.effectiveDomain.exists_hoffman_rows l B
  have hne : (minimizers (compositeValue (h ∘ B) g) (Optimlib.effectiveDomain g)).Nonempty :=
    ⟨p, hp⟩
  rw [hs] at hne ⊢
  refine ⟨M, hM, fun x hx => ?_⟩
  have hr := hpoly.polyhedralResidual_nonneg hg hμ hh hd hp hx
  have hsum : ∑ i, max (l i x - d i) 0 ^ 2 ≤ ∑ _ : ι, polyhedralResidual B h g p x ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [he]
    exact pow_le_pow_left₀ (le_max_right _ _) (hpoly.residual_row_le hg hμ hh hd hp ha hx i) _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hsq := Real.sqrt_le_sqrt hsum
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr] at hsq
  have hle := (hbound d (B p) hne x hx).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hsq _) hM.le)
  rw [map_sub]
  refine ⟨hle, hle.trans ?_⟩
  have hm : 1 ≤ Real.sqrt (Fintype.card ι) := Real.one_le_sqrt.mpr (by
    exact_mod_cast Fintype.card_pos (α := ι))
  rw [mul_assoc, mul_add (Real.sqrt _)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (le_mul_of_one_le_left (norm_nonneg _) hm) _) hM.le

end Rows

theorem IsPolyhedralFunction.exists_residual_errorBound :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Optimlib.effectiveDomain g,
      infDist x (minimizers (compositeValue (h ∘ B) g) (Optimlib.effectiveDomain g)) ≤
        K * (‖B (x - p)‖ + polyhedralResidual B h g p x) := by
  obtain ⟨C, _, _, ι, _, _, a, b, ha, hout⟩ := (isPolyhedralFunction_iff_affine_max hg).mp hpoly
  have hmax (x : H) (hx : x ∈ Optimlib.effectiveDomain g) : (g x).toReal = ⨆ i, a i x + b i := by
    have hxC : x ∈ C := by_contra fun hn => hx (hout x hn)
    rw [ha x hxC, EReal.toReal_coe]
  obtain ⟨M, hM, hbound⟩ := hpoly.exists_hoffman_residual hg hμ hh hd hp hmax
  exact ⟨M * Real.sqrt (Fintype.card ι), by positivity, fun x hx => (hbound x hx).2⟩

end

private theorem residual_growth_bound {K μ R D s r e : ℝ} (hK : 0 < K) (hμ : 0 < μ)
    (hD : 0 ≤ D) (hr : 0 ≤ r) (he : μ * s ^ 2 / 2 + r ≤ e) (hR0 : 0 ≤ R) (hR : e ≤ R)
    (hd : D ≤ K * (s + r)) :
    2 / (K ^ 2 * (Real.sqrt (2 / μ) + Real.sqrt R) ^ 2) * D ^ 2 / 2 ≤ e := by
  have hre : r ≤ e := by linarith only [he, mul_nonneg hμ.le (sq_nonneg s)]
  have he0 := hr.trans hre
  have hs : s ≤ Real.sqrt (2 / μ) * Real.sqrt e := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith only [he, hr]
  have hr' : r ≤ Real.sqrt R * Real.sqrt e := by
    rw [← Real.sqrt_mul hR0]
    exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul (hre.trans hR) hre hr hR0)
  have hdist := hd.trans (mul_le_mul_of_nonneg_left (add_le_add hs hr') hK.le)
  rw [← add_mul] at hdist
  have hsq := pow_le_pow_left₀ hD hdist 2
  rw [mul_pow, mul_pow, Real.sq_sqrt he0] at hsq
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)]
  linarith only [hsq]

section

variable (hpoly : IsPolyhedralFunction g) (hg : IsProperFunction g) (hμ : 0 < μ)
  (hh : StrongConvexOn univ μ h) (hd : Differentiable ℝ h)
  (hp : p ∈ minimizers (compositeValue (h ∘ B) g) (Optimlib.effectiveDomain g))
  (hc : compositeValue (h ∘ B) g p ≤ c)

include hpoly hg hμ hh hd hp hc

theorem IsPolyhedralFunction.compositeQuadraticGrowth {K : ℝ} (hK : 0 < K)
    (hbound : ∀ x ∈ Optimlib.effectiveDomain g,
      infDist x (minimizers (compositeValue (h ∘ B) g) (Optimlib.effectiveDomain g)) ≤
        K * (‖B (x - p)‖ + polyhedralResidual B h g p x)) :
    HasCompositeQuadraticGrowth (h ∘ B) g p
      (2 / (K ^ 2 * (Real.sqrt (2 / μ) + Real.sqrt (c - compositeValue (h ∘ B) g p)) ^ 2)) c := by
  refine ⟨hp, fun x hx => ?_⟩
  obtain ⟨hr, he⟩ := hpoly.polyhedralResidual_gap_le hg hμ hh hd hp hx.1
  exact residual_growth_bound hK hμ infDist_nonneg hr he (sub_nonneg.mpr hc)
    (sub_le_sub_right hx.2 _) (hbound x hx.1)

theorem IsPolyhedralFunction.exists_compositeQuadraticGrowth :
    ∃ α : ℝ, 0 < α ∧ HasCompositeQuadraticGrowth (h ∘ B) g p α c := by
  obtain ⟨K, hK, hbound⟩ := hpoly.exists_residual_errorBound hg hμ hh hd hp
  exact ⟨_, by positivity, hpoly.compositeQuadraticGrowth hg hμ hh hd hp hc hK hbound⟩

end

end Optimlib
