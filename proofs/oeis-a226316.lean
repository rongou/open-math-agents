import OMAStatements.S_oeis_a226316
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a226316.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (32*X - 32*X^2)*G = 4 + 16*X - 16*X^2 - 4*S := by
    linear_combination (2 - 2*S)*h2 + (-2 + 4*G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-X + 9*X^2 - 16*X^3 + 8*X^4) + G * (-1 + 6*X - 12*X^2 + 8*X^3) = -1 + 4*X - 6*X^2 + 4*X^3 :=
    mul_left_cancel₀ (show (256) ≠ 0 from by simp [← map_ofNat (C : ℚ →+* _)]) (by linear_combination (-8 + 64*X - 64*X^2)*e2 - (32 - 64*X)*hD + 16*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+4)) h
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢
  linarith

