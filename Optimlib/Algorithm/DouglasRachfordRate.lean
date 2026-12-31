module

public import Optimlib.Algorithm.DouglasRachford
public import Optimlib.Convex.PiecewiseLinearQuadratic
public import Optimlib.Convex.PolyhedralGraphCalculus
public import Optimlib.Variational.PolyhedralErrorBound

@[expose] public section

set_option autoImplicit false

open Filter Metric Topology

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H]

theorem IsFiniteUnionOfPolyhedra.douglasRachford [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {J K : H → H}
    (hJ : IsFiniteUnionOfPolyhedra {p : H × H | J p.1 = p.2})
    (hK : IsFiniteUnionOfPolyhedra {p : H × H | K p.1 = p.2}) :
    IsFiniteUnionOfPolyhedra {p : H × H | douglasRachford J K p.1 = p.2} := by
  let Z := ContinuousLinearMap.fst ℝ H (H × H)
  let P := ContinuousLinearMap.snd ℝ H (H × H)
  let X := (ContinuousLinearMap.fst ℝ H H).comp P
  let Y := (ContinuousLinearMap.snd ℝ H H).comp P
  convert ((hJ.preimage (Z.prod X)).inter (hK.preimage ((X + X - Z).prod Y))).image
    (Z.prod (Z + (Y - X))) using 1
  ext ⟨z, w⟩
  constructor
  · intro hw
    exact ⟨(z, J z, K (reflectedResolvent J z)), ⟨rfl, rfl⟩, Prod.ext rfl hw⟩
  · rintro ⟨⟨a, x, y⟩, ⟨hx, hy⟩, he⟩
    change J a = x at hx
    change K (x + x - a) = y at hy
    change (a, a + (y - x)) = (z, w) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    subst x y
    rfl

variable [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f g : H → EReal} {t : ℝ} {p : H}

theorem IsFiniteUnionOfPolyhedra.prox
    (h : IsFiniteUnionOfPolyhedra (setValuedGraph (convexSubdiff f)))
    (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) :
    IsFiniteUnionOfPolyhedra {p : H × H | prox f t p.1 = p.2} := by
  let X := ContinuousLinearMap.fst ℝ H H
  let P := ContinuousLinearMap.snd ℝ H H
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap
  convert h.preimage (L.comp (P.prod (t⁻¹ • (X - P)))) using 1
  exact Set.ext fun p => prox_eq_iff hf hc hl ht p.1 p.2

theorem infDist_prox_le_infDist_douglasRachford (hf : IsProperFunction f)
    (hg : IsProperFunction g) (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hlf : LowerSemicontinuous f) (hlg : LowerSemicontinuous g) (ht : 0 < t)
    (hp : douglasRachford (prox f t) (prox g t) p = p) (w : H) :
    infDist (prox f t w) {x | IsMinOn (f + g) Set.univ x} ≤
      infDist w {u | douglasRachford (prox f t) (prox g t) u = u} := by
  refine (le_infDist ⟨p, hp⟩).mpr fun u hu => ?_
  have hm := isMinOn_add_of_douglasRachford_fixedPoint hf hg hcf hcg hlf hlg ht hu
  refine (infDist_le_dist_of_mem (y := prox f t u) hm).trans ?_
  simpa only [NNReal.coe_one, one_mul] using
    (isFirmlyNonexpansive_prox hf hcf hlf ht).lipschitz.dist_le_mul w u

namespace IsPiecewiseLinearQuadratic

theorem prox_graph (hf : IsPiecewiseLinearQuadratic f) (ht : 0 < t) :
    IsFiniteUnionOfPolyhedra {p : H × H | prox f t p.1 = p.2} :=
  hf.convexSubdiff_graph.prox hf.proper hf.convex hf.lsc ht

theorem douglasRachford_graph (hf : IsPiecewiseLinearQuadratic f)
    (hg : IsPiecewiseLinearQuadratic g) (ht : 0 < t) :
    IsFiniteUnionOfPolyhedra {p : H × H | douglasRachford (prox f t) (prox g t) p.1 = p.2} :=
  (hf.prox_graph ht).douglasRachford (hg.prox_graph ht)

theorem douglasRachford_linearRate (hf : IsPiecewiseLinearQuadratic f)
    (hg : IsPiecewiseLinearQuadratic g) (ht : 0 < t)
    (hp : douglasRachford (prox f t) (prox g t) p = p) (w : H) :
    let T := douglasRachford (prox f t) (prox g t)
    ∃ z : H, T z = z ∧ IsMinOn (f + g) Set.univ (prox f t z) ∧
      Tendsto (fun k : ℕ => T^[k] w) atTop (𝓝 z) ∧
      Tendsto (fun k : ℕ => prox f t (T^[k] w)) atTop (𝓝 (prox f t z)) ∧
      ∃ M q : ℝ, 0 < M ∧ 0 < q ∧ q < 1 ∧ ∀ k : ℕ,
        infDist (T^[k] w) {u | T u = u} ≤ M * q ^ k ∧
        infDist (prox f t (T^[k] w)) {x | IsMinOn (f + g) Set.univ x} ≤ M * q ^ k ∧
        ‖T^[k] w - z‖ ≤ M * q ^ k ∧ ‖prox f t (T^[k] w) - prox f t z‖ ≤ M * q ^ k := by
  intro T
  have hJ := isFirmlyNonexpansive_prox hf.proper hf.convex hf.lsc ht
  have hK := isFirmlyNonexpansive_prox hg.proper hg.convex hg.lsc ht
  obtain ⟨z, hz, hlim, M, q, hM, hq, hq', hrate⟩ :=
    (isAveraged_douglasRachford hJ hK).exists_linearRate_of_polyhedralGraph hp w
      (hf.douglasRachford_graph hg ht)
  have hm := isMinOn_add_of_douglasRachford_fixedPoint hf.proper hg.proper hf.convex hg.convex
    hf.lsc hg.lsc ht hz
  refine ⟨z, hz, hm, hlim, hJ.lipschitz.continuous.continuousAt.tendsto.comp hlim,
    M, q, hM, hq, hq', fun k => ?_⟩
  have hdist : infDist (T^[k] w) {u | T u = u} ≤ M * q ^ k := by
    refine (infDist_le_dist_of_mem hz).trans ?_
    rw [dist_eq_norm]
    exact hrate k
  refine ⟨hdist, (infDist_prox_le_infDist_douglasRachford hf.proper hg.proper hf.convex hg.convex
    hf.lsc hg.lsc ht hp _).trans hdist, hrate k, le_trans ?_ (hrate k)⟩
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hJ.lipschitz.dist_le_mul (T^[k] w) z

end IsPiecewiseLinearQuadratic

end Optimlib
