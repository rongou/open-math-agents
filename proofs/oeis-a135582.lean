import OMAStatements.S_oeis_a135582
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a135582.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hn2 : (2 : ℚ⟦X⟧) ≠ 0 := fun h => by
    simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h
  have hR : G*(1-X-2*X^2)*(2-X+X*S) = 2 := by
    linear_combination 2*h3 + X*G*(1-X-2*X^2)*h2
  have hD : 2*(1-X-2*X^2)*(1-X+X^3)*G = 2-X-X*S :=
    mul_left_cancel₀ hn2
      (by linear_combination (2-X-X*S)*hR + X^2*(1-X-2*X^2)*G*h1)
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have hs : (1-4*X)*d⁄dX ℚ S + 2*S = 0 :=
    mul_left_cancel₀ hn2 (by linear_combination S*e1 - 2*d⁄dX ℚ S*h1)
  have h : d⁄dX ℚ G * (X - 6*X^2 + 7*X^3 + 7*X^4 - 13*X^5 + 2*X^6 + 8*X^7) + G * (-1 + 6*X - 5*X^2 + 8*X^3 - 21*X^4 + 2*X^5 + 28*X^6) = -1 + 6*X - X^2 :=
    mul_left_cancel₀ hn2 (by linear_combination X*(1-4*X)*e2 - (1-6*X)*hD - X^2*hs)
  have h := congrArg (coeff (m+6)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
