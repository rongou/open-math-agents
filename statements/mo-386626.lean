import Mathlib

/-!
# Probability of quadratic real solutions

Source: https://mathoverflow.net/questions/386626
Credit: @marcusbuffett

Take the twelve coefficients independently and uniformly in the unit
coefficient cube. The probability is expressed exactly using volumes of
finite unions of rational polytopes. The polytopes test rational points
in bounded boxes with a specified error tolerance. Successively increase
the rational search range, decrease the tolerance, and increase the box.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_386626

abbrev Coefficients := Fin 2 → Fin 6 → ℝ

def value (c : Fin 6 → ℝ) (z : ℝ × ℝ) : ℝ :=
  c 0 * z.1 ^ 2 + c 1 * z.1 * z.2 + c 2 * z.2 ^ 2 + c 3 * z.1 + c 4 * z.2 + c 5

def cube : Set Coefficients := Set.Icc (fun _ _ ↦ -1) (fun _ _ ↦ 1)

noncomputable def samples (k : ℕ) : Finset ℚ :=
  (Finset.Icc (-(k : ℤ)) (k : ℤ)).biUnion fun p ↦
    (Finset.Icc 1 k).image fun q : ℕ ↦ (p : ℚ) / (q : ℚ)

noncomputable def tolerance (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

def test (r n k : ℕ) : Set Coefficients :=
  {c | ∃ x ∈ samples k, ∃ y ∈ samples k,
    |(x : ℝ)| < r ∧ |(y : ℝ)| < r ∧ ∀ i, |value (c i) (x, y)| < tolerance n}

theorem main :
    let μ : Measure Coefficients := volume.restrict cube
    μ {c | ∃ z : ℝ × ℝ, ∀ i, value (c i) z = 0} / volume cube =
      (⨆ r : ℕ, ⨅ n : ℕ, ⨆ k : ℕ, μ (test r n k)) / volume cube := by
  sorry

end OMA.S_mo_386626
