import OMAStatements.S_oeis_a172066
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a172066.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  let D : ℚ⟦X⟧ := 1 - 4 * X
  let evenPart := 1 + 36 * D + 126 * D ^ 2 + 84 * D ^ 3 + 9 * D ^ 4
  let oddPart := -(9 + 84 * D + 126 * D ^ 2 + 36 * D ^ 3 + D ^ 4)
  have square : S ^ 2 = D := h1
  -- Group the even and odd powers of S using S² = D.
  have expanded : (1 - S) ^ 9 = evenPart + oddPart * S := by
    calc
      (1 - S) ^ 9 =
          1 + 36 * S ^ 2 + 126 * (S ^ 2) ^ 2 + 84 * (S ^ 2) ^ 3 + 9 * (S ^ 2) ^ 4
          + (-(9 + 84 * S ^ 2 + 126 * (S ^ 2) ^ 2 + 36 * (S ^ 2) ^ 3 + (S ^ 2) ^ 4)) * S := by ring
      _ = _ := by rw [square]
  have numerator : 256 * X ^ 9 * G * (3 * S - D) = evenPart + oddPart * S := by
    have hfactor : G * (3 * S - D) = 2 * c ^ 9 := by
      dsimp [D]
      linear_combination h3
    have hpow : (2 * X * c) ^ 9 = (1 - S) ^ 9 := congrArg (fun f => f ^ 9) h2
    linear_combination (256 * X ^ 9) * hfactor + hpow + expanded
  have hD :
      (-2097152 * X ^ 18 + 7340032 * X ^ 19 + 4194304 * X ^ 20) * G =
        524288 * X ^ 9 - 5242880 * X ^ 10 + 17301504 * X ^ 11 - 18874368 * X ^ 12
          - 1572864 * X ^ 13 + 6291456 * X ^ 14
          + (-524288 * X ^ 9 + 4194304 * X ^ 10 - 9961472 * X ^ 11
            + 5242880 * X ^ 12 + 3670016 * X ^ 13 - 1048576 * X ^ 14) * S := by
    -- Multiply by the conjugate 3*S + D to eliminate the square root on the left.
    dsimp [D, evenPart, oddPart] at numerator square
    linear_combination (-1024 * X ^ 9) *
      ((3 * S + 1 - 4 * X) * numerator
        - (2304 * X ^ 9 * G + 3 * (9 + 84 * (1 - 4 * X)
          + 126 * (1 - 4 * X) ^ 2 + 36 * (1 - 4 * X) ^ 3
          + (1 - 4 * X) ^ 4)) * square)
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (2*X - 23*X^2 + 90*X^3 - 121*X^4 - 20*X^5 + 93*X^6 + 14*X^7 - 8*X^8) + G * (18 - 194*X + 696*X^2 - 804*X^3 - 266*X^4 + 582*X^5 + 120*X^6 - 44*X^7) = 18 + 6*X :=
    mul_left_cancel₀ (show (X^26*(1099511627776 - 4398046511104*X) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-1048576*X^9 + 12582912*X^10 - 53477376*X^11 + 90177536*X^12 - 34603008*X^13 - 31457280*X^14 + 8388608*X^15)*e2 - (-9437184*X^8 + 123731968*X^9 - 571473920*X^10 + 1042284544*X^11 - 428867584*X^12 - 425721856*X^13 + 121634816*X^14)*hD + (274877906944*X^18 - 4398046511104*X^19 + 28037546508288*X^20 - 89060441849856*X^21 + 139363098820608*X^22 - 72567767433216*X^23 - 54425825574912*X^24 + 59373627899904*X^25 + 2473901162496*X^26 - 7696581394432*X^27 + 1099511627776*X^28)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  have d2 := congrArg (d⁄dX ℚ) d1
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1 d2
  have h : (d⁄dX ℚ) ((d⁄dX ℚ) (d⁄dX ℚ G)) * (2*X^3 - 7*X^4 - 4*X^5) + (d⁄dX ℚ) (d⁄dX ℚ G) * (34*X^2 - 136*X^3 - 90*X^4) + d⁄dX ℚ G * (120*X - 758*X^2 - 582*X^3) + G * (-1200*X - 1056*X^2) = 0 :=
    mul_left_cancel₀ (show (1 - 16*X + 102*X^2 - 324*X^3 + 507*X^4 - 264*X^5 - 198*X^6 + 216*X^7 + 9*X^8 - 28*X^9 + 4*X^10 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-2*X + 14*X^2 - 30*X^3 + 20*X^4 - 2*X^5)*h + (6*X - 40*X^2 + 76*X^3 - 30*X^4 - 14*X^5 + 2*X^6)*d1 + (X^2 - 8*X^3 + 19*X^4 - 10*X^5 - 7*X^6 + 2*X^7)*d2)
  have h := congrArg (coeff (m+2)) h
  rcases m with _|_|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
