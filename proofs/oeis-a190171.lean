import OMAStatements.S_oeis_a190171
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a190171.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (4*X^2 + 4*X^3 - 4*X^4 + 4*X^5 + 4*X^6)*G = 2 - 2*X + 2*X^2 + 4*X^3 - 2*S := by
    linear_combination (1 - X + X^2 + 2*X^3 - S)*h2 + G*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - X^2 - 4*X^3 - X^5 - 4*X^7 - X^8 + X^9) + G * (2 - 10*X^2 + 9*X^3 - 3*X^4 - 9*X^5 - 14*X^6 - 6*X^7 + 4*X^8) = 2 + 3*X - 7*X^2 - 2*X^3 - 3*X^4 + X^5 :=
    mul_left_cancel₀ (show X*(-16) ≠ 0 from mul_ne_zero X_ne_zero (by simp [← map_ofNat (C : ℚ →+* _)])) (by linear_combination (-4 + 8*X + 4*X^2 + 8*X^3 - 4*X^4)*e2 - (4 + 4*X + 12*X^2 - 8*X^3)*hD + 4*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+8)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
