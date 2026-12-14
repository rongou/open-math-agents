import OMAStatements.S_oeis_a126362

-- same proof as the merged one, with the restated theorem replaced by the statement itself

namespace OMA.S_oeis_a126362

open Finset Matrix PowerSeries

lemma F : adjacency ^ 4 *ᵥ ones = (5 : ℤ) • (adjacency ^ 3 *ᵥ ones) - (6 : ℤ) • (adjacency ^ 2 *ᵥ ones) - adjacency *ᵥ ones + (2 : ℤ) • ones := by
  decide

lemma R (m : ℕ) : a (m + 5) = 5 * a (m + 4) - 6 * a (m + 3) - a (m + 2) + 2 * a (m + 1) := by
  simp only [a, pow_add adjacency m, ← mulVec_mulVec, F, mulVec_add, mulVec_sub, mulVec_smul]
  simp [sum_add_distrib, sum_sub_distrib, mul_sum]

end OMA.S_oeis_a126362

open OMA.S_oeis_a126362 Finset Matrix PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a126362.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    exact R m
  · ext k
    rw [show denominator * generating = generating - 5 • (generating * X ^ 1) + 6 • (generating * X ^ 2) + generating * X ^ 3 - 2 • (generating * X ^ 4) by simp [denominator]; ring]
    simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', generating, coeff_mk, numerator, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X, coeff_one]
    match k with
    | 0 | 1 | 2 | 3 | 4 => simp <;> decide
    | m + 5 => simp [R]; ring
