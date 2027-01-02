module

public import Optimlib.Analysis.FactorPolynomial
public import Optimlib.Cone.PositiveSemidefinite.StageMatrix

@[expose] public section

set_option autoImplicit false

namespace Optimlib.DenseSDP

open Finset MvPolynomial SymmetricMatrix LeadingFactor

noncomputable section

variable {n m : ℕ} [NeZero n] (P : DenseSDP n m)

local notation "Poly" => MvPolynomial (Option (Fin m)) ℝ
local notation "V" => EuclideanSpace ℝ (Fin m)

def stageVars (r : ℕ) (g : ℝ) : Finset (Option (Fin m)) :=
  insert none ((univ.filter fun i => g < P.matrixWeight r i).image some)

def stagePoint (t : ℝ) (x : V) : Option (Fin m) → ℝ := (Option.elim · t x)

theorem card_stageVars (r : ℕ) (g : ℝ) :
    (P.stageVars r g).card = P.largeMatrixCount r g + 1 := by
  rw [stageVars, card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective _)]
  rfl

theorem stageVars_antitone (r : ℕ) : Antitone (P.stageVars r) := by
  intro g h hgh
  apply insert_subset_insert
  apply image_mono
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, hgh.trans_lt (mem_filter.mp hi).2⟩

theorem stage_polynomials (r : ℕ) (g : ℝ) :
    ∃ A : Matrix (Fin n) (Fin n) Poly, (∀ i j, (A i j).totalDegree ≤ 1) ∧
      (∀ i j, (A i j).vars ⊆ P.stageVars r g) ∧
      ∀ (t : ℝ) (x : V), A.map (eval (stagePoint t x)) = (P.stageMatrix r g t x).toMatrix := by
  let A := Matrix.of fun i j =>
    X none * C (P.cost.toMatrix i j) +
      (∑ k : Fin m with g < P.matrixWeight r k, X (some k) * C ((P.rows k).toMatrix i j)) +
      C (((2 : ℝ) ^ r) ^ (g + 5) * (1 : Matrix (Fin n) (Fin n) ℝ) i j)
  have hd (l : Option (Fin m)) (a : ℝ) : (X l * C a).totalDegree ≤ 1 := by
    refine (totalDegree_mul _ _).trans ?_
    simp
  have hv (l : Option (Fin m)) (a : ℝ) (hl : l ∈ P.stageVars r g) :
      (X l * C a).vars ⊆ P.stageVars r g :=
    (vars_mul _ _).trans (union_subset (by simpa using hl) (by simp))
  refine ⟨A, fun i j => ?_, fun i j => ?_, fun t x => ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; decide))
    exact (totalDegree_add _ _).trans
      (max_le (hd _ _) (totalDegree_finsetSum_le fun _ _ => hd _ _))
  · refine (vars_add_subset _ _).trans (union_subset ?_ (by rw [vars_C]; exact empty_subset _))
    refine (vars_add_subset _ _).trans (union_subset (hv _ _ (by simp [stageVars])) ?_)
    exact (vars_sum_subset _ _).trans (biUnion_subset.mpr fun k hk =>
      hv _ _ (mem_insert_of_mem (mem_image_of_mem some hk)))
  ext i j
  have he : (∑ k, x k • (if g < P.matrixWeight r k then P.rows k else 0)).toMatrix =
      ∑ k, x k • (if g < P.matrixWeight r k then P.rows k else 0).toMatrix :=
    Submodule.coe_sum _ _ _
  simp only [A, Matrix.map_apply, Matrix.of_apply, map_add, map_mul, map_sum, eval_X, eval_C,
    stagePoint, stageMatrix, retained, toMatrix_add, toMatrix_smul, toMatrix_one, he,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, sum_filter]
  simp only [Option.elim_none, add_left_cancel_iff, add_right_cancel_iff]
  refine sum_congr rfl (fun k _ => ?_)
  split <;> simp [stagePoint]

theorem stage_column (r : ℕ) (g : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    ∃ (q : Poly) (p : Fin n → Poly), q.totalDegree ≤ k.val + 1 ∧ q.vars ⊆ P.stageVars r g ∧
      (∀ i, (p i).totalDegree ≤ k.val + 1 ∧ (p i).vars ⊆ P.stageVars r g) ∧
      ∀ (t : ℝ) (x : V), let B := (P.stageMatrix r g t x).toMatrix
        (IsUnit G → B.PosDef → 0 < eval (stagePoint t x) q) ∧
        ∀ i, factor G B i k = eval (stagePoint t x) (p i) / eval (stagePoint t x) q := by
  obtain ⟨A, hd, hu, he⟩ := P.stage_polynomials r g
  obtain ⟨q, p, hq, hv, hp, hf⟩ := column_polynomials G (P.stageVars r g) A hd hu k
  refine ⟨q, p, hq, hv, hp, fun t x => ?_⟩
  simpa only [he] using (hf (stagePoint t x)).2

end

end Optimlib.DenseSDP
