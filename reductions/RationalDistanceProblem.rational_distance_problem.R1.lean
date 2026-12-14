import FormalConjectures.Wikipedia.RationalDistanceProblem

-- Reduction RationalDistanceProblem.rational_distance_problem.R1 of Rational distance problem
-- Credit: @green-notes
-- Reduces the unit-square rational distance problem via the British Flag theorem (H1) and two-triangle Pythagorean altitude gluing in main to a denominator-free integer Diophantine system on paired Pythagorean triples (H2).

namespace OMA.R_RationalDistanceProblem_rational_distance_problem_R1

def H1 : Prop :=
  ∀ x y a b c d : ℚ,
    x ^ 2 + y ^ 2 = a ^ 2 →
    (x - 1) ^ 2 + y ^ 2 = b ^ 2 →
    x ^ 2 + (y - 1) ^ 2 = d ^ 2 →
    a ^ 2 + c ^ 2 = b ^ 2 + d ^ 2 →
    ∃ P : EuclideanSpace ℝ (Fin 2),
      ∀ i, ¬ Irrational (dist P (RationalDistanceProblem.UnitSquareCorners i))

def H2 : Prop :=
  ∃ L₁ B₁ M₁ L₂ B₂ M₂ c d : ℤ,
    L₁ ^ 2 + B₁ ^ 2 = M₁ ^ 2 ∧
    L₂ ^ 2 + B₂ ^ 2 = M₂ ^ 2 ∧
    L₁ * B₂ + L₂ * B₁ ≠ 0 ∧
    (L₁ * B₂) ^ 2 + (B₁ * B₂ - L₁ * B₂ - L₂ * B₁) ^ 2 = d ^ 2 ∧
    (B₂ * M₁) ^ 2 + c ^ 2 = (B₁ * M₂) ^ 2 + d ^ 2

theorem main : H1 → H2 → type_of% @RationalDistanceProblem.rational_distance_problem := by
  rintro h1 ⟨L₁, B₁, M₁, L₂, B₂, M₂, c, d, hT1, hT2, hK, hD3, hBF⟩
  let K : ℚ := (L₁ : ℚ) * B₂ + L₂ * B₁
  have hK0 : (L₁ : ℚ) * B₂ + L₂ * B₁ ≠ 0 := by
    exact_mod_cast hK
  let x : ℚ := (L₁ : ℚ) * B₂ / K
  let y : ℚ := (B₁ : ℚ) * B₂ / K
  let a : ℚ := (B₂ : ℚ) * M₁ / K
  let b : ℚ := (B₁ : ℚ) * M₂ / K
  let c' : ℚ := (c : ℚ) / K
  let d' : ℚ := (d : ℚ) / K
  have hT1q : (L₁ : ℚ) ^ 2 + (B₁ : ℚ) ^ 2 = (M₁ : ℚ) ^ 2 := by exact_mod_cast hT1
  have hT2q : (L₂ : ℚ) ^ 2 + (B₂ : ℚ) ^ 2 = (M₂ : ℚ) ^ 2 := by exact_mod_cast hT2
  have hD3q : ((L₁ : ℚ) * B₂) ^ 2 + ((B₁ : ℚ) * B₂ - L₁ * B₂ - L₂ * B₁) ^ 2 = (d : ℚ) ^ 2 := by
    exact_mod_cast hD3
  have hBFq : ((B₂ : ℚ) * M₁) ^ 2 + (c : ℚ) ^ 2 = ((B₁ : ℚ) * M₂) ^ 2 + (d : ℚ) ^ 2 := by
    exact_mod_cast hBF
  refine h1 x y a b c' d' ?_ ?_ ?_ ?_
  · dsimp only [x, y, a, K]
    field_simp
    linear_combination (B₂ : ℚ) ^ 2 * hT1q
  · dsimp only [x, y, b, K]
    field_simp
    linear_combination (B₁ : ℚ) ^ 2 * hT2q
  · dsimp only [x, y, d', K]
    field_simp
    linear_combination hD3q
  · dsimp only [a, b, c', d']
    rw [div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, hBFq]

end OMA.R_RationalDistanceProblem_rational_distance_problem_R1
