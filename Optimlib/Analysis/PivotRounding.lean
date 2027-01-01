module

public import Optimlib.Analysis.PivotError
public import Optimlib.Analysis.PivotChart
public import Optimlib.Analysis.SchurPolynomial

@[expose] public section

set_option autoImplicit false

open Matrix Finset MvPolynomial Module

noncomputable section

namespace Optimlib.PivotRecords

open SchurPivot

variable {n m s : ℕ} {σ : Type*}

local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "P" => MvPolynomial σ ℝ
local notation "PM" => Matrix (Fin n) (Fin n) P

private def affine (A : Fin m → M) (c : M) (δ : ℝ) (x : Fin m → P) (w : P) : PM :=
  Matrix.of fun i j =>
    w * C (c i j) + ∑ l, x l * C (A l i j) + C (δ * (1 : M) i j)

private theorem affine_degree (A : Fin m → M) (c : M) (δ : ℝ) {x : Fin m → P} {w : P}
    (hx : ∀ l, (x l).totalDegree ≤ 1) (hw : w.totalDegree ≤ 1) (i j : Fin n) :
    (affine A c δ x w i j).totalDegree ≤ 1 := by
  simp only [affine, Matrix.of_apply]
  refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; decide))
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_finsetSum_le ?_))
  · exact (totalDegree_mul _ _).trans (by simpa using hw)
  · exact fun l _ => (totalDegree_mul _ _).trans (by simpa using hx l)

private theorem affine_eval (A : Fin m → M) (c : M) (δ : ℝ) (x : Fin m → P) (w : P)
    (y : σ → ℝ) :
    (affine A c δ x w).map (eval y) = pencil A c δ (fun i => eval y (x i)) (eval y w) := by
  ext i j
  simp [affine, pencil, Matrix.sum_apply]

private theorem degree_mul {L R : PM} {a b : ℕ}
    (hl : ∀ i j, (L i j).totalDegree ≤ a) (hr : ∀ i j, (R i j).totalDegree ≤ b)
    (i j : Fin n) : ((L * R) i j).totalDegree ≤ a + b := by
  rw [Matrix.mul_apply]
  exact totalDegree_finsetSum_le fun k _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hl i k) (hr k j))

private def row (A : M) (b : ℝ) (w d : P) (G D : PM) : P :=
  d ^ 2 * w * C b - (A.map C * (G * D * Gᵀ)).trace

private theorem row_degree (A : M) (b : ℝ) {w d : P} {G D : PM}
    (hw : w.totalDegree ≤ 1) (hd : d.totalDegree ≤ n)
    (hg : ∀ i j, (G i j).totalDegree ≤ n + 1) (hD : ∀ i j, (D i j).totalDegree ≤ 1) :
    (row A b w d G D).totalDegree ≤ 2 * n + 3 := by
  have hg' : ∀ i j, (Gᵀ i j).totalDegree ≤ n + 1 := fun i j => hg j i
  have ha : ∀ i j, ((A.map (C (σ := σ))) i j).totalDegree ≤ 0 := by simp
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C]
    have := totalDegree_mul (d ^ 2) w
    have := totalDegree_pow d 2
    omega
  · refine totalDegree_finsetSum_le fun i _ => ?_
    exact (degree_mul ha (degree_mul (degree_mul hg hD) hg') i i).trans (by omega)

private theorem compress_eq {J : Finset (Fin n)} {K Z : M}
    (hk : IsPartialInverse Z J K) {H H' : M}
    (h : ∀ i ∈ J, ∀ j ∈ J, H' i j = H i j) :
    graph Z K * H' * (graph Z K)ᵀ = graph Z K * H * (graph Z K)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ J
  · refine congrArg (· * graph Z K j a) (sum_congr rfl fun b _ => ?_)
    by_cases hb : b ∈ J
    · rw [h b hb a ha]
    · simp [hk.graph_outside b hb]
  · simp [hk.graph_outside a ha]

private theorem row_eval (A : M) (b : ℝ) (w d : P) (G D : PM) (y : σ → ℝ)
    {J : Finset (Fin n)} {Z K H : M} (hk : IsPartialInverse Z J K)
    (hg : G.map (eval y) = eval y d • graph Z K)
    (hD : ∀ i ∈ J, ∀ j ∈ J, eval y (D i j) = H i j) :
    eval y (row A b w d G D) = eval y d ^ 2 *
      (eval y w * b - (A * (graph Z K * H * (graph Z K)ᵀ)).trace) := by
  have ha : (A.map C).map (eval y) = A := by ext; simp
  have hgt : Gᵀ.map (eval y) = (G.map (eval y))ᵀ := rfl
  have ht (L : PM) : eval y L.trace = (L.map (eval y)).trace := by
    simp [Matrix.trace]
  rw [row, map_sub, map_mul, map_mul, map_pow, eval_C, ht, Matrix.map_mul, ha,
    Matrix.map_mul, Matrix.map_mul, hgt, hg, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, compress_eq hk (H' := D.map (eval y)) hD,
    Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  ring

private def numerator (t : Active n m) (x r : Fin m → P) (d : P) (L : PM)
    (i : Fin m) (j k : Fin n) : P :=
  if i = t.val.1 then
    C (-t.sign) * (d * L j k + ∑ l ∈ univ.erase t.val.1,
      if (l, s(j, k)) ∈ entries t then x l * r l else 0)
  else r i

private theorem numerator_degree (t : Active n m) {x r : Fin m → P} {d : P} {L : PM}
    (hx : ∀ i, (x i).totalDegree ≤ 1) (hr : ∀ i, (r i).totalDegree ≤ 2 * n + 3)
    (hd : d.totalDegree ≤ n) (hl : ∀ i j, (L i j).totalDegree ≤ n + 2)
    (i : Fin m) (j k : Fin n) : (numerator t x r d L i j k).totalDegree ≤ 2 * n + 4 := by
  rw [numerator]
  split
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_finsetSum_le ?_))
    · exact (totalDegree_mul _ _).trans ((Nat.add_le_add hd (hl j k)).trans (by omega))
    · intro l _
      split
      · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hx l) (hr l)).trans (by omega))
      · simp
  · exact (hr i).trans (by omega)

private theorem numerator_eval (t : Active n m) (x r : Fin m → P) (d : P)
    (L : PM) (y : σ → ℝ) (hd : eval y d ≠ 0) {F : M} (hL : L.map (eval y) = eval y d • F)
    (i : Fin m) (j k : Fin n) :
    eval y (numerator t x r d L i j k) / eval y (d ^ 2) =
      prediction t (fun i => eval y (x i)) (fun i => eval y (r i) / eval y d ^ 2) F i j k := by
  have hl : eval y (L j k) = eval y d * F j k := congrArg (fun A => A j k) hL
  rw [numerator, prediction, map_pow]
  split
  · rw [map_mul, eval_C, map_add, map_mul, hl, map_sum, mul_div_assoc, add_div,
      div_eq_mul_inv (∑ _l ∈ _, _), Finset.sum_mul]
    congr 2
    · field_simp
    · exact sum_congr rfl fun l _ => by split <;> simp [div_eq_mul_inv, mul_assoc]
  · rfl

theorem has_predictions {W : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) (t : Active n m)
    (base : Fin m → M) (c : M) (b : Fin m → ℝ) (δ : ℝ)
    (E : Submodule ℝ (Fin m → ℝ)) (he : finrank ℝ E = s) :
    PolynomialCount.HasPredictions (fun u : SymmetricGrid n m W => Function.uncurry u)
      (entries t) (params m s (trailing t).card) (4 * n)
      (fun u => Fits t (draw base u) c b δ E) := by
  intro z
  have hv : t.sign ≠ 0 := by rcases t.sign_cases with h | h <;> simp [h]
  obtain ⟨X, w, D, hX, hw, hD, chart⟩ := exists_chart t E he hs hv
  let A := known t base z
  let L := affine A c δ X w
  have hl := affine_degree A c δ hX hw
  obtain ⟨d, G, hd, hg, hgraph⟩ := exists_graph_polynomial (trailing t) L hl
  rw [Fintype.card_fin] at hd hg
  let r := fun i => row (A i) (b i) w d G D
  have hr (i) := row_degree (A i) (b i) hw hd hg hD
  have hLG (i j) : ((L * G) i j).totalDegree ≤ n + 2 :=
    (degree_mul hl hg i j).trans (by omega)
  have repr (p : entries t) : ∃ j k, p.val.2 = s(j, k) :=
    Sym2.ind (motive := fun a : Sym2 (Fin n) => ∃ j k, a = s(j, k))
      (fun j k => ⟨j, k, rfl⟩) _
  choose j k hjk using repr
  refine ⟨fun p => numerator t X r d (L * G) p.val.1 (j p) (k p), fun _ => d ^ 2,
    fun p => (numerator_degree t hX hr hd hLG _ _ _).trans (by omega),
    fun _ => (totalDegree_pow d 2).trans (by omega), ?_⟩
  intro u hu hfix
  obtain ⟨x, hxE, hstar, hx, v, H, K, hz, hk, hsmall, hH, hrows⟩ := hu
  obtain ⟨y, hy, hv, hDy⟩ := chart x hxE hstar v H hH (fun a ha => (hrows a ha).1)
  have hL : L.map (eval y) = pencil A c δ x v := by
    unfold L
    rw [affine_eval, funext hy, hv]
  obtain ⟨_, hne, hG⟩ := hgraph y _ _ hz hk fun i hi l => by
    change L.map (eval y) i l = _
    rw [hL]
    exact known_pencil_eq hfix c δ x v i hi l
  have hprod : (L * G).map (eval y) =
      eval y d • (pencil A c δ x v * graph (pencil (draw base u) c δ x v) K) := by
    rw [Matrix.map_mul, hL, hG, Matrix.mul_smul]
  refine ⟨y, fun p => ⟨by rw [map_pow]; exact pow_ne_zero _ hne, ?_⟩⟩
  dsimp only [Function.uncurry]
  rw [numerator_eval t X r d _ y hne hprod, funext hy, hjk p]
  refine lt_of_le_of_lt ?_ (predictionBound_lt t p.val.1)
  apply prediction_error (base := base) (H := H) (b := b) hfix hstar hx hk hsmall
  · intro a ha
    refine ⟨(hrows a ha).2.1, (hrows a ha).2.2, fun i => ?_⟩
    unfold r
    rw [row_eval _ _ w d G D y hk hG (hDy a ha), hv,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hne)]
  · rw [← hjk p]
    exact p.property

open scoped BigOperators in
theorem expect_le_of_fits {W : ℕ} [NeZero W] (hn : 2 ≤ n)
    (hs : 1 ≤ s) (hsm : s < m) (hmn : m < size n)
    (base : Fin m → M) (c : M)
    (b : Fin m → ℝ) (δ : ℝ) (E : Submodule ℝ (Fin m → ℝ)) (he : finrank ℝ E = s)
    (bad : SymmetricGrid n m W → Prop) [DecidablePred bad]
    (hcover : ∀ u, bad u → ∃ t, Fits t (draw base u) c b δ E) :
    (𝔼 u, if bad u then (1 : ℝ) else 0) ≤ (n : ℝ) ^ (288 * m) / (W : ℝ) ^ (m - s) := by
  exact expect_le_of_predictions hn hs hsm hmn (by decide : 3 ≤ 4) bad
    (fun t u => Fits t (draw base u) c b δ E) hcover
    (fun t => has_predictions hn hs t base c b δ E he)

end Optimlib.PivotRecords
