import OMAStatements.S_oeis_a222067

-- Credit: @bobcy2015
-- uses note #1005842

/-!
# Reduction oeis-a222067.R1: the two halves of the six-dimensional packing conjecture

The target `OMA.S_oeis_a222067.main` says that `1 / (8 * √3)` is the *greatest* center
density of a packing of unit balls in Euclidean 6-space (Conway–Sloane `E₆` conjecture,
OEIS A222067). By definition of `IsGreatest` this is the conjunction of two statements
that need completely different arguments:

* `H1` (upper bound, analytic): no packing in dimension 6 has upper density above
  `π³ / (48 * √3)`. This is the open part; the known attacks are Cohn–Elkies linear
  programming bounds, which are still far from the lattice value in dimension 6.
  Equivalently, since the unit ball in dimension 6 has volume `π³ / 6`, no packing has
  center density above `1 / (8 * √3)`.
* `H2` (attainment, constructive): the bound is attained by an explicit packing, the
  `E₆` root lattice scaled so that its minimal vector has length `2`. Scaling `E₆`
  (minimal norm `√2`, covolume `√3`) by `√2` gives minimal distance `2` and covolume
  `8 * √3`, hence `1 / (8 * √3)` centers per unit volume.

## What is proved here

Both hypotheses are used and `main` is fully proved. The only ingredient supplied
locally is the volume of the unit ball in dimension 6 (`vol_ball6`); everything else
is the definitional unfolding of `IsGreatest`, `centerDensity` and the division.

Hypotheses `H1`, `H2` mention neither each other nor the target.
-/

namespace OMA.R_oeis_a222067_R1

open OMA.S_oeis_a222067 MeasureTheory

/-- Volume of the unit ball in dimension 6. -/
lemma vol_ball6 :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 1)).toReal = Real.pi ^ 3 / 6 := by
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 3) (by simp)]
  simp [Nat.factorial]
  positivity

/-- Open upper bound: every packing of unit balls in dimension 6 has upper density at most
`π³ / (48 * √3)`, equivalently center density at most `1 / (8 * √3)`. -/
def H1 : Prop :=
  ∀ C : Set (EuclideanSpace ℝ (Fin 6)), IsSpherePacking C →
    upperDensity C ≤ Real.pi ^ 3 / (48 * Real.sqrt 3)

/-- Attainability from below: a scaled `E₆` lattice gives a packing whose center density is at
least the claimed value. The matching upper bound is supplied by H1. -/
def H2 : Prop :=
  ∃ C : Set (EuclideanSpace ℝ (Fin 6)), IsSpherePacking C ∧
    1 / (8 * Real.sqrt 3) ≤ centerDensity C

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a222067.main := by
  intro h1 h2
  have hub : ∀ C : Set (EuclideanSpace ℝ (Fin 6)), IsSpherePacking C →
      centerDensity C ≤ 1 / (8 * Real.sqrt 3) := by
    intro C hC
    have hV : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 1)).toReal =
        Real.pi ^ 3 / 6 := vol_ball6
    have hspos : 0 < Real.sqrt 3 := by positivity
    unfold centerDensity
    rw [hV, div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right (h1 C hC) (by positivity : (0 : ℝ) ≤ 8 * Real.sqrt 3)
    refine h.trans_eq ?_
    rw [div_mul_eq_mul_div]
    field_simp
    ring
  constructor
  · obtain ⟨C, hC, hlo⟩ := h2
    exact ⟨C, hC, (le_antisymm (hub C hC) hlo).symm⟩
  · rintro δ ⟨C, hC, rfl⟩
    exact hub C hC

end OMA.R_oeis_a222067_R1
