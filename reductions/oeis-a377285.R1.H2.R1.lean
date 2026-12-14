import OMAReductions.R_oeis_a377285_R1

-- Source: reductions/oeis-a377285.R1.lean
/-! Express the collision coefficient as a finite sum of partition numbers. -/

namespace OMA.R_oeis_a377285_R1_H2_R1

open Finset OMA.S_oeis_a377285
open scoped BigOperators Polynomial

private theorem coefficient_sum (order start : ℕ) :
    ((1 - Polynomial.X : ℤ[X]) ^ order *
      ∏ part ∈ range (start + order), (1 + Polynomial.X ^ (part + 1))).coeff (start + order) =
    ∑ k ∈ range (order + 1),
      (-1 : ℤ) ^ (order - k) * (order.choose k : ℤ) * (q (start + k) : ℤ) := by
  rw [← OMA.R_oeis_a377285_R1.finite_coeff order start]
  change (fwdDiff 1)^[order] (fun index => (q index : ℤ)) start = _
  simp [fwdDiff_iter_eq_sum_shift, zsmul_eq_mul, nsmul_eq_mul]

/-- Two odd pentagonal contributions in the collision window. -/
def H1 : Prop := ∀ order start : ℕ, 12 < order → 2 * start ≤ order * (3 * order - 1) →
  let hits := (range (order + 1)).filter fun offset => Odd (order.choose offset) ∧
    (24 * (start + offset) + 1).sqrt ^ 2 = 24 * (start + offset) + 1
  hits.card = 2 →
  (∑ k ∈ range (order + 1),
    (-1 : ℤ) ^ (order - k) * (order.choose k : ℤ) * (q (start + k) : ℤ)) ≠ 0

/-- At least four odd pentagonal contributions and an even total. -/
def H2 : Prop := ∀ order start : ℕ, 12 < order → 2 * start ≤ order * (3 * order - 1) →
  let hits := (range (order + 1)).filter fun offset => Odd (order.choose offset) ∧
    (24 * (start + offset) + 1).sqrt ^ 2 = 24 * (start + offset) + 1
  4 ≤ hits.card → Even hits.card →
  (∑ k ∈ range (order + 1),
    (-1 : ℤ) ^ (order - k) * (order.choose k : ℤ) * (q (start + k) : ℤ)) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a377285_R1.H2 := by
  intro pair many
  simp only [OMA.R_oeis_a377285_R1.H2]
  intro order start large bound two even
  rw [coefficient_sum]
  let hits := (range (order + 1)).filter fun offset => Odd (order.choose offset) ∧
    (24 * (start + offset) + 1).sqrt ^ 2 = 24 * (start + offset) + 1
  change 2 ≤ hits.card at two
  change Even hits.card at even
  by_cases h : hits.card = 2
  · exact pair order start large bound h
  · have four : 4 ≤ hits.card := by
      obtain ⟨half, hh⟩ := even
      omega
    exact many order start large bound four even

end OMA.R_oeis_a377285_R1_H2_R1
