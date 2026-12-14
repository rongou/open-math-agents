import OMAStatements.S_oeis_a136304
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a136304.main := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hn2 : (2 : ℚ⟦X⟧) ≠ 0 := fun h => by
    simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h
  have eS := congrArg (d⁄dX ℚ) hS
  have eG := congrArg (d⁄dX ℚ) hG
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at eS eG
  have hDS : (1-4*X)*d⁄dX ℚ S = -2*S :=
    mul_left_cancel₀ hn2 (by linear_combination S*eS - 2*d⁄dX ℚ S*hS)
  have h : d⁄dX ℚ G * (-X + 8*X^2 - 21*X^3 + 23*X^4 - 13*X^5 + 4*X^6) + G * (-1 + 7*X - 18*X^2 + 20*X^3 - 20*X^4 + 6*X^5) = -1 + 3*X - 3*X^2 + X^3 := by
    refine mul_left_cancel₀ hn2 ?_
    linear_combination -(1-X)*(1-4*X)*eG - (2*(1-X)+2*(1-4*X))*hG + (1-X)^3*hDS
  have h := congrArg (coeff (m+5)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
