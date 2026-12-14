import FormalConjectures.Wikipedia.SquarePacking

/-!
# Eleven unit squares in a square of side 3.877084

The rational centres and tilt from the merged proof approximate Walter Trump's
eleven-square arrangement. One support bound in a signed direction certifies
each wall. Two opposite support bounds certify separation of a pair.

Lean placement and original certificates from commits a0213181b64d and c22c2bb3b106.

Source for the approximate arrangement:
https://github.com/evand/square-packing/blob/main/site/www/data/p/square-11.json
-/

open EuclideanGeometry SquarePacking

namespace ElevenSquares

structure Pose where
  x : ℚ
  y : ℚ
  c : ℚ
  s : ℚ

/-- An isometry sends the centre of the unit square to (x,y)
and rotates its axes to (c,s) and (-s,c). -/
noncomputable def imageOf (P : Pose) (h : P.c ^ 2 + P.s ^ 2 = 1) : ℝ² ≃ᵢ ℝ² :=
  have h : (P.c : ℝ) ^ 2 + (P.s : ℝ) ^ 2 = 1 := by exact_mod_cast h
  IsometryEquiv.mk'
    (fun p ↦ !₂[P.x + P.c * (p 0 - 1 / 2) - P.s * (p 1 - 1 / 2),
      P.y + P.s * (p 0 - 1 / 2) + P.c * (p 1 - 1 / 2)])
    (fun q ↦ !₂[P.c * (q 0 - P.x) + P.s * (q 1 - P.y) + 1 / 2,
      P.c * (q 1 - P.y) - P.s * (q 0 - P.x) + 1 / 2])
    (fun q ↦ by
      ext i
      fin_cases i <;> simp <;>
        [linear_combination (q 0 - P.x) * h; linear_combination (q 1 - P.y) * h])
    (isometry_iff_dist_eq.2 fun p q ↦ by
      simp [EuclideanSpace.dist_eq, Real.dist_eq]
      congr 1
      linear_combination ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * h)

/-- Upper bound on twice the projection of a placed square in direction v. -/
def support (P : Pose) (v : ℚ × ℚ) : ℚ :=
  2 * (v.1 * P.x + v.2 * P.y) + |v.1 * P.c + v.2 * P.s| + |v.2 * P.c - v.1 * P.s|

lemma projection {P : Pose} {h} {z : ℝ²} (hz : z ∈ imageOf P h '' UnitSquare) (v : ℚ × ℚ) :
    2 * (v.1 * z 0 + v.2 * z 1) ≤ support P v := by
  obtain ⟨p, ⟨hx, hx', hy, hy'⟩, rfl⟩ := hz
  dsimp [imageOf, IsometryEquiv.mk', support]
  push_cast
  let a : ℝ := v.1 * P.c + v.2 * P.s
  let b : ℝ := v.2 * P.c - v.1 * P.s
  nlinarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b]

-- Centres are on the 10⁻⁹ grid. The five turned squares share a rational
-- point of the unit circle, obtained from the tangent half-angle parametrization.
def cosTilt : ℚ := 236816615 / 367034137

def sinTilt : ℚ := 280413888 / 367034137

def upright (x y : ℚ) : Pose := ⟨x, y, 1, 0⟩

def tilted (x y : ℚ) : Pose := ⟨x, y, cosTilt, sinTilt⟩

def poses : Fin 11 → Pose :=
  let near : ℚ := 0.500000053
  let far : ℚ := 3.377083947
  ![upright near near, upright near far, upright far 2.532558582,
    upright 2.377083841 near, upright far near, upright far 1.500000159,
    tilted 1.452558328 1.272254031, tilted 0.704608244 1.936475099,
    tilted 2.188525121 1.959613035, tilted 1.440575038 2.623834103,
    tilted 2.340796657 3.172475756]

def axes : Fin 8 → ℚ × ℚ :=
  ![(1, 0), (-1, 0), (0, 1), (0, -1), (cosTilt, sinTilt), (-cosTilt, -sinTilt),
    (-sinTilt, cosTilt), (sinTilt, -cosTilt)]

lemma unitRotations : ∀ i : Fin 11, (poses i).c ^ 2 + (poses i).s ^ 2 = 1 := by decide +kernel

lemma walls : ∀ i : Fin 11,
    support (poses i) (-1, 0) < 0 ∧ support (poses i) (1, 0) < 7.754168 ∧
    support (poses i) (0, -1) < 0 ∧ support (poses i) (0, 1) < 7.754168 := by decide +kernel

lemma separated : ∀ i j : Fin 11, i ≠ j → ∃ k : Fin 8,
    support (poses i) (axes k) + support (poses j) (-(axes k)) < 0 := by decide +kernel

end ElevenSquares

open ElevenSquares

theorem OMA.solution : type_of% @SquarePacking.eleven_square_packing_in_square_bound := by
  refine ⟨⟨fun i ↦ imageOf _ (unitRotations i), fun i j hij ↦ Set.disjoint_left.2
    fun z hi hj ↦ ?_, fun i z hz ↦ ?_⟩⟩
  · obtain ⟨k, h⟩ := separated i j hij
    have h1 := projection hi (axes k)
    have h2 := projection hj (-(axes k))
    rify at h
    simp at h2
    linarith
  · have h1 := projection hz (-1, 0)
    have h2 := projection hz (1, 0)
    have h3 := projection hz (0, -1)
    have h4 := projection hz (0, 1)
    obtain ⟨h5, h6, h7, h8⟩ := walls i
    rify at h5 h6 h7 h8
    norm_num [Square] at h1 h2 h3 h4 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
