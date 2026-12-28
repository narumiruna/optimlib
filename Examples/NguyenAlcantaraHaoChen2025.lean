/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Nguyen, Alcantara, Hao and Chen (2025), §2.1, p. 41, equations (4)–(5)

[Smoothing penalty approach for solving second-order cone complementarity problems](https://math.ntnu.edu.tw/~jschen/Papers/SPPA-SOCCP-JOGO-2025.pdf#page=3).
The paper's single block has total dimension `n + 1` here. The smaller spectral value
comes first, and the negative part is the projection of the negated input.
-/

namespace Optimlib.NguyenAlcantaraHaoChen2025

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => WithLp 2 (ℝ × E)

/-- Equation (4). On the scalar axis any unit vector gives the same sum. -/
theorem spectral_decomposition (x : V) (w : E)
    (hd : x.snd ≠ 0 → w = NormedSpace.normalize x.snd) :
    x = socLambdaMin x • socFrameMin w + socLambdaMax x • socFrameMax w := by
  by_cases hu : x.snd = 0
  · simp only [socLambdaMin, socLambdaMax, hu, norm_zero, sub_zero, add_zero, socFrame_eq_weights]
    exact (socSpectralMap_id x).symm.trans (socSpectralMap_of_snd_eq_zero id x hu)
  · rw [hd hu]
    exact soc_spectral_decomposition x

/-- Both parts of equation (5), expressed in the same frame of `x`. -/
theorem projection_parts (x : V) (w : E) (hw : ‖w‖ = 1)
    (hd : x.snd ≠ 0 → w = NormedSpace.normalize x.snd) :
    coneProjection (secondOrderCone E) x =
        max (socLambdaMin x) 0 • socFrameMin w + max (socLambdaMax x) 0 • socFrameMax w ∧
    coneProjection (secondOrderCone E) (-x) =
        max (-socLambdaMin x) 0 • socFrameMin w + max (-socLambdaMax x) 0 • socFrameMax w := by
  have h (f : ℝ → ℝ) : socSpectralMap f x =
      f (socLambdaMin x) • socFrameMin w + f (socLambdaMax x) • socFrameMax w := by
    exact (congrArg (socSpectralMap f) (spectral_decomposition x w hd)).trans
      (socSpectralMap_frame f hw _ _)
  rw [coneProjection_secondOrderCone_eq_socPosPart, coneProjection_secondOrderCone_neg_eq_socNegPart]
  exact ⟨h (fun a => max a 0), h (fun a => max (-a) 0)⟩

/-- A one-dimensional block has no unit vector in its vector component. -/
theorem ray_projection_parts (x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 0))) :
    let K := secondOrderCone (EuclideanSpace ℝ (Fin 0))
    coneProjection K x = WithLp.toLp 2 (max x.fst 0, 0) ∧
    coneProjection K (-x) = WithLp.toLp 2 (max (-x.fst) 0, 0) := by
  have h : x.snd = 0 := Subsingleton.elim _ _
  dsimp only
  rw [coneProjection_secondOrderCone_neg_eq_socNegPart, coneProjection_secondOrderCone_eq_socPosPart]
  exact ⟨socSpectralMap_of_snd_eq_zero (fun a => max a 0) x h,
    socSpectralMap_of_snd_eq_zero (fun a => max (-a) 0) x h⟩

end Optimlib.NguyenAlcantaraHaoChen2025
