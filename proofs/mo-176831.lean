import OMAStatements.S_mo_176831
open Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_176831.main := fun q _ => by
  have : 0 < q ^ 4 := by positivity
  refine ⟨fun ⟨r, _⟩ => by nlinarith [sq_nonneg r], fun h => ?_⟩
  have d (s : ℚ) : (X ^ 2 + C s * X + C (2 * q ^ 2)).natDegree = 2 := by compute_degree!
  rcases h.isUnit_or_isUnit (show _ = (X ^ 2 + C (2 * q) * X + C (2 * q ^ 2)) * (X ^ 2 + C (-(2 * q)) * X + C (2 * q ^ 2)) by simp only [map_mul, map_neg, map_pow, map_ofNat]; ring) with h | h <;> have := natDegree_eq_zero_of_isUnit h <;> rw [d] at this <;> cases this
