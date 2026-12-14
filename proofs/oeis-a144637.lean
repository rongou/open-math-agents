import OMAStatements.S_oeis_a144637

-- Problem: A144637: Column 2 of triangle in A144633.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! From B^3 + 3*B^2 + 6*B = 6*X and 2*A = B^2, the series A satisfies Phi(X, A) = 0 with
Phi = 2*y^3 + 3*y^2 + 18*(1+x)*y - 9*x^2 (Bala's algebraic equation). With c(n) = [x^n] A, the claim is
(n-2)! times 5*(6n-13)*n*(n-1)*c(n) + 3*(24n^2-88n+73)*(n-1)*c(n-1) + (3n-7)*(3n-8)*(6n-7)*c(n-2) = 0.
Differentiating Phi(X, A) = 0 three times and eliminating the derivatives using powers of Phi_y / 6
shows that the differential operator read off this
recurrence maps A to -5*x^2; its coefficients beyond x^2 give the recurrence. The lemmas `cnum` and
`dnum` and the coefficient-extraction pattern are taken from the merged proof of A390424 on main. -/

open PowerSeries

namespace A144637Aux

theorem cnum (n : ℕ) [n.AtLeastTwo] :
    constantCoeff (OfNat.ofNat n : ℚ⟦X⟧) = (OfNat.ofNat n : ℚ) := map_ofNat constantCoeff n

theorem dnum (n : ℕ) [n.AtLeastTwo] : derivative ℚ (OfNat.ofNat n : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem key1 (G : ℚ⟦X⟧) (hP : (-9 * X ^ 2 + 18 * G + 18 * X * G + 3 * G ^ 2 + 2 * G ^ 3 : ℚ⟦X⟧) = 0) (h0 : constantCoeff G = (0 : ℚ)) :
    (10 * X ^ 2 * G - 21 * X ^ 2 * (derivative ℚ G) + 12 * X ^ 3 * (derivative ℚ G) - 5 * X ^ 2 * (derivative ℚ (derivative ℚ G)) + 96 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 153 * X ^ 4 * (derivative ℚ (derivative ℚ G)) + 30 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 72 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 54 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = (-5 * X ^ 2 : ℚ⟦X⟧) := by
  let a := derivative ℚ G
  let b := derivative ℚ a
  let c := derivative ℚ b
  let q : ℚ⟦X⟧ := 3 + 3 * X + G + G ^ 2
  let r : ℚ⟦X⟧ := 3 * (X - G)
  let s := 1 + 2 * G
  have h1 : q * a = r := by
    have h := congrArg (derivative ℚ) hP
    simp [Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
      dnum 2, dnum 3, dnum 9, dnum 18] at h
    apply mul_left_cancel₀ (a := (6 : ℚ⟦X⟧))
    · intro hz
      have hz' := congrArg constantCoeff hz
      norm_num [cnum 6] at hz'
    · dsimp [q, a, r]
      linear_combination h
  have h2 : q * b = 3 - 6 * a - s * a ^ 2 := by
    have h := congrArg (derivative ℚ) h1
    dsimp only [q, r] at h
    simp [Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, dnum 3] at h
    dsimp only [q, b, s]
    linear_combination h
  have h3 : q * c = -(9 + 3 * s * a) * b - 2 * a ^ 3 := by
    have h := congrArg (derivative ℚ) h2
    dsimp only [q, s] at h
    simp [Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
      dnum 2, dnum 3, dnum 6] at h
    dsimp only [q, c, b, s]
    linear_combination h
  let u := 3 * q ^ 2 - 6 * r * q - s * r ^ 2
  let v := -(9 * q + 3 * s * r) * u - 2 * r ^ 3 * q
  have hU : q ^ 3 * b = u := calc
    q ^ 3 * b = q ^ 2 * (q * b) := by ring
    _ = 3 * q ^ 2 - 6 * (q * a) * q - s * (q * a) ^ 2 := by rw [h2]; ring
    _ = u := by rw [h1]
  have hV : q ^ 5 * c = v := calc
    q ^ 5 * c = q ^ 4 * (q * c) := by ring
    _ = -(9 * q + 3 * s * (q * a)) * (q ^ 3 * b) - 2 * (q * a) ^ 3 * q := by rw [h3]; ring
    _ = v := by rw [h1, hU]
  let A : ℚ⟦X⟧ := -21 + 12 * X
  let B : ℚ⟦X⟧ := -5 + 96 * X + 153 * X ^ 2
  let C' : ℚ⟦X⟧ := 30 * X + 72 * X ^ 2 + 54 * X ^ 3
  have hElim : q ^ 5 * (5 + 10 * G) + A * q ^ 4 * r + B * q ^ 2 * u + C' * v = 0 := by
    dsimp [q, r, s, u, v, A, B, C']
    linear_combination
      ((306 + 492 * G + 781 * G ^ 2 + 616 * G ^ 3 + 476 * G ^ 4 + 210 * G ^ 5 +
          94 * G ^ 6 + 20 * G ^ 7 + 5 * G ^ 8) +
        X * (1908 + 4398 * G + 5796 * G ^ 2 + 2136 * G ^ 3 + 780 * G ^ 4 +
          180 * G ^ 5 + 12 * G ^ 6) +
        X ^ 2 * (2034 + 5922 * G + 12159 * G ^ 2 + 4428 * G ^ 3 + 801 * G ^ 4 + 270 * G ^ 5) +
        X ^ 3 * (-756 - 3294 * G + 5832 * G ^ 2 + 2700 * G ^ 3) -
        X ^ 4 * (324 + 5670 * G + 1620 * G ^ 2) + 972 * X ^ 5) * hP
  have hFull : q ^ 5 * (5 + 10 * G + A * a + B * b + C' * c) = 0 := calc
    _ = q ^ 5 * (5 + 10 * G) + A * q ^ 4 * (q * a) + B * q ^ 2 * (q ^ 3 * b) +
          C' * (q ^ 5 * c) := by ring
    _ = 0 := by rw [h1, hU, hV, hElim]
  have hq : q ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    norm_num [q, h0, cnum 3] at hc
  have h := (mul_eq_zero.mp hFull).resolve_left (pow_ne_zero 5 hq)
  dsimp only [A, B, C', a, b, c] at h
  linear_combination X ^ 2 * h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem keyC1 (G : ℚ⟦X⟧) (hP : (-9 * X ^ 2 + 18 * G + 18 * X * G + 3 * G ^ 2 + 2 * G ^ 3 : ℚ⟦X⟧) = 0) (h0 : constantCoeff G = (0 : ℚ)) :
    G * X * X * C (10) +
      (derivative ℚ G) * X * X * C (-21) +
      (derivative ℚ G) * X * X * X * C (12) +
      (derivative ℚ (derivative ℚ G)) * X * X * C (-5) +
      (derivative ℚ (derivative ℚ G)) * X * X * X * C (96) +
      (derivative ℚ (derivative ℚ G)) * X * X * X * X * C (153) +
      (derivative ℚ (derivative ℚ (derivative ℚ G))) * X * X * X * C (30) +
      (derivative ℚ (derivative ℚ (derivative ℚ G))) * X * X * X * X * C (72) +
      (derivative ℚ (derivative ℚ (derivative ℚ G))) * X * X * X * X * X * C (54) =
      C (-5) * X * X := by
  have h := key1 G hP h0
  simp only [map_ofNat, map_neg]
  linear_combination h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r1_3 (G : ℚ⟦X⟧) (hP : (-9 * X ^ 2 + 18 * G + 18 * X * G + 3 * G ^ 2 + 2 * G ^ 3 : ℚ⟦X⟧) = 0) (h0 : constantCoeff G = (0 : ℚ)) :
    5 * (6 * ((3 : ℕ) : ℚ) - 13) * (((Nat.factorial (3) : ℕ) : ℚ) * coeff (3) G) =
        -3 * (24 * ((3 : ℕ) : ℚ) ^ 2 - 88 * ((3 : ℕ) : ℚ) + 73) * (((Nat.factorial (3 - 1) : ℕ) : ℚ) * coeff (3 - 1) G) -
        (3 * ((3 : ℕ) : ℚ) - 7) * (3 * ((3 : ℕ) : ℚ) - 8) * (6 * ((3 : ℕ) : ℚ) - 7) * (((Nat.factorial (3 - 2) : ℕ) : ℚ) * coeff (3 - 2) G) := by
  rw [show Nat.factorial 3 = 6 from rfl, show Nat.factorial (3 - 1) = 2 from rfl, show Nat.factorial (3 - 2) = 1 from rfl]
  have h := congrArg (coeff (0 + 1 + 1 + 1)) (keyC1 G hP h0)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  norm_num at h ⊢
  linear_combination (1 : ℚ) * h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r1_4 (G : ℚ⟦X⟧) (hP : (-9 * X ^ 2 + 18 * G + 18 * X * G + 3 * G ^ 2 + 2 * G ^ 3 : ℚ⟦X⟧) = 0) (h0 : constantCoeff G = (0 : ℚ)) :
    5 * (6 * ((4 : ℕ) : ℚ) - 13) * (((Nat.factorial (4) : ℕ) : ℚ) * coeff (4) G) =
        -3 * (24 * ((4 : ℕ) : ℚ) ^ 2 - 88 * ((4 : ℕ) : ℚ) + 73) * (((Nat.factorial (4 - 1) : ℕ) : ℚ) * coeff (4 - 1) G) -
        (3 * ((4 : ℕ) : ℚ) - 7) * (3 * ((4 : ℕ) : ℚ) - 8) * (6 * ((4 : ℕ) : ℚ) - 7) * (((Nat.factorial (4 - 2) : ℕ) : ℚ) * coeff (4 - 2) G) := by
  rw [show Nat.factorial 4 = 24 from rfl, show Nat.factorial (4 - 1) = 6 from rfl, show Nat.factorial (4 - 2) = 2 from rfl]
  have h := congrArg (coeff (0 + 1 + 1 + 1 + 1)) (keyC1 G hP h0)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  norm_num at h ⊢
  linear_combination (2 : ℚ) * h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r1_gen (G : ℚ⟦X⟧) (hP : (-9 * X ^ 2 + 18 * G + 18 * X * G + 3 * G ^ 2 + 2 * G ^ 3 : ℚ⟦X⟧) = 0) (h0 : constantCoeff G = (0 : ℚ)) (m : ℕ) :
    5 * (6 * ((m + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 13) * (((Nat.factorial (m + 1 + 1 + 1 + 1 + 1) : ℕ) : ℚ) * coeff (m + 1 + 1 + 1 + 1 + 1) G) =
        -3 * (24 * ((m + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) ^ 2 - 88 * ((m + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) + 73) * (((Nat.factorial (m + 1 + 1 + 1 + 1 + 1 - 1) : ℕ) : ℚ) * coeff (m + 1 + 1 + 1 + 1 + 1 - 1) G) -
        (3 * ((m + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 7) * (3 * ((m + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 8) * (6 * ((m + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 7) * (((Nat.factorial (m + 1 + 1 + 1 + 1 + 1 - 2) : ℕ) : ℚ) * coeff (m + 1 + 1 + 1 + 1 + 1 - 2) G) := by
  have e1 : m + 1 + 1 + 1 + 1 + 1 - 1 = m + 1 + 1 + 1 + 1 := rfl
  have e2 : m + 1 + 1 + 1 + 1 + 1 - 2 = m + 1 + 1 + 1 := rfl
  rw [e1, e2]
  simp only [Nat.factorial_succ]
  have h := congrArg (coeff (m + 1 + 1 + 1 + 1 + 1)) (keyC1 G hP h0)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte] at h
  push_cast at h ⊢
  ring_nf at h ⊢
  linear_combination (((Nat.factorial m : ℕ) : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) * ((m : ℚ) + 3)) * h

end A144637Aux

open A144637Aux in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a144637.main := by
  intro B A hB0 hB hA n hn
  have h0 : constantCoeff A = (0 : ℚ) := by
    have h := congrArg constantCoeff hA
    rw [map_mul, map_pow, hB0, cnum 2] at h
    linear_combination h / 2
  have hP12 : (12 : ℚ⟦X⟧) * (-9 * X ^ 2 + 18 * A + 18 * X * A + 3 * A ^ 2 + 2 * A ^ 3 : ℚ⟦X⟧) = 0 := by
    linear_combination (108 + 108 * X + 18 * A + 12 * A ^ 2 + 9 * (B) ^ 2 + 6 * A * (B) ^ 2 + 3 * (B) ^ 4 : ℚ⟦X⟧) * hA + (18 * X + 18 * (B) - 9 * (B) ^ 2 + 3 * (B) ^ 3 : ℚ⟦X⟧) * hB
  have h12 : (12 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    rw [cnum 12, map_zero] at h'
    norm_num at h'
  have hP : (-9 * X ^ 2 + 18 * A + 18 * X * A + 3 * A ^ 2 + 2 * A ^ 3 : ℚ⟦X⟧) = 0 := (mul_eq_zero.mp hP12).resolve_left h12
  rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | h5
  · exact r1_3 A hP h0
  · exact r1_4 A hP h0
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 + 1 + 1 := ⟨n - 5, by omega⟩
    exact r1_gen A hP h0 m
