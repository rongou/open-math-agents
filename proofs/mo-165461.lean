import OMAStatements.S_mo_165461

namespace Task

open Polynomial Filter Set

section Helpers

variable {n N T : ℕ}

/-- Twice the binomial coefficient `choose n 2`. -/
lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have he : Even (n * (n - 1)) := by
    cases n with
    | zero => simp
    | succ k => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self k)
  exact Nat.mul_div_cancel' he.two_dvd

/-- The key size inequality coming from `N = choose n 2`. -/
lemma two_mul_le (hN : N = n.choose 2) (hn : 3 ≤ n) : 2 * n ≤ N + 3 := by
  have h2 : 2 * N = n * (n - 1) := by rw [hN]; exact two_mul_choose_two n
  have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
  have h2' : (2 : ℤ) * N = n * (n - 1) := by
    have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    calc
      (2 : ℤ) * N = ((2 * N : ℕ) : ℤ) := by norm_cast
      _ = ((n * (n - 1) : ℕ) : ℤ) := by rw [h2]
      _ = n * (n - 1) := by rw [Nat.cast_mul, h1]
  have hZ : (2 : ℤ) * n ≤ N + 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (show (2:ℤ) ≤ n by linarith))
      (sub_nonneg.mpr (show (3:ℤ) ≤ n by linarith))]
  exact_mod_cast hZ

/-- Ratio identity between descending and ascending factorials. -/
lemma desc_asc_ratio (hTN : T ≤ N) (hT1 : 1 ≤ T) (k : ℕ) :
    (descPochhammer ℝ (T - 1)).eval ((N + k : ℕ) : ℝ) *
        (ascPochhammer ℝ k).eval ((N : ℝ) + 2 - (T : ℝ)) =
      (descPochhammer ℝ (T - 1)).eval (N : ℝ) *
        (ascPochhammer ℝ k).eval ((N : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hsub : N + k + 1 - (T - 1) = N + k + 2 - T := by omega
      have hsuccN : ((N + (k + 1) : ℕ) : ℝ) = ((N + k + 1 : ℕ) : ℝ) := by
        norm_cast
      have hdesc : (((N + k + 2 - T : ℕ) : ℝ)) *
            (descPochhammer ℝ (T - 1)).eval ((N + k + 1 : ℕ) : ℝ) =
          ((N + k + 1 : ℕ) : ℝ) *
            (descPochhammer ℝ (T - 1)).eval ((N + k : ℕ) : ℝ) := by
        have h := Nat.succ_descFactorial (N + k) (T - 1)
        have hcast := congrArg (fun m : ℕ => (m : ℝ)) h
        simp only [Nat.cast_mul] at hcast
        rw [← descPochhammer_eval_eq_descFactorial (R := ℝ) (N + k + 1) (T - 1),
          ← descPochhammer_eval_eq_descFactorial (R := ℝ) (N + k) (T - 1)] at hcast
        rw [hsub] at hcast
        exact hcast
      have hc : ((N + k + 2 - T : ℕ) : ℝ) = (N : ℝ) + 2 - (T : ℝ) + k := by
        have h1 : ((N + k + 2 - T : ℕ) : ℝ) = ((N + k + 2 : ℕ) : ℝ) - (T : ℝ) := by
          apply Nat.cast_sub
          omega
        rw [h1]
        push_cast
        ring
      have hasc : (ascPochhammer ℝ (k + 1)).eval ((N : ℝ) + 2 - (T : ℝ)) =
          (ascPochhammer ℝ k).eval ((N : ℝ) + 2 - (T : ℝ)) *
            ((N : ℝ) + 2 - (T : ℝ) + k) := ascPochhammer_succ_eval k _
      have hasc' : (ascPochhammer ℝ (k + 1)).eval ((N : ℝ) + 1) =
          (ascPochhammer ℝ k).eval ((N : ℝ) + 1) * ((N : ℝ) + 1 + k) :=
        ascPochhammer_succ_eval k _
      rw [hsuccN, hasc, hasc']
      have hNcast : ((N + k + 1 : ℕ) : ℝ) = (N : ℝ) + 1 + k := by push_cast; ring
      calc
        (descPochhammer ℝ (T - 1)).eval ((N + k + 1 : ℕ) : ℝ) *
              ((ascPochhammer ℝ k).eval ((N : ℝ) + 2 - (T : ℝ)) *
                ((N : ℝ) + 2 - (T : ℝ) + k))
            = ((descPochhammer ℝ (T - 1)).eval ((N + k + 1 : ℕ) : ℝ) *
                  ((N : ℝ) + 2 - (T : ℝ) + k)) *
                (ascPochhammer ℝ k).eval ((N : ℝ) + 2 - (T : ℝ)) := by ring
        _ = (((N + k + 1 : ℕ) : ℝ) *
                  (descPochhammer ℝ (T - 1)).eval ((N + k : ℕ) : ℝ)) *
                (ascPochhammer ℝ k).eval ((N : ℝ) + 2 - (T : ℝ)) := by
              have hdesc' : (descPochhammer ℝ (T - 1)).eval ((N + k + 1 : ℕ) : ℝ) *
                    ((N + k + 2 - T : ℕ) : ℝ) =
                  ((N + k + 1 : ℕ) : ℝ) *
                    (descPochhammer ℝ (T - 1)).eval ((N + k : ℕ) : ℝ) := by
                rw [mul_comm]
                exact hdesc
              rw [← hc]
              exact congrArg (fun x => x * (ascPochhammer ℝ k).eval ((N : ℝ) + 2 - (T : ℝ))) hdesc' 
        _ = ((N + k + 1 : ℕ) : ℝ) *
              ((descPochhammer ℝ (T - 1)).eval ((N + k : ℕ) : ℝ) *
                (ascPochhammer ℝ k).eval ((N : ℝ) + 2 - (T : ℝ))) := by ring
        _ = ((N + k + 1 : ℕ) : ℝ) *
              ((descPochhammer ℝ (T - 1)).eval (N : ℝ) *
                (ascPochhammer ℝ k).eval ((N : ℝ) + 1)) := by rw [ih]
        _ = (descPochhammer ℝ (T - 1)).eval (N : ℝ) *
              ((ascPochhammer ℝ k).eval ((N : ℝ) + 1) * ((N : ℝ) + 1 + k)) := by
              rw [hNcast]; ring

/-- A binomial coefficient identity used in the finite difference calculation. -/
lemma choose_bracket (hT1 : 1 ≤ T) (hk : 1 ≤ k) (hkT : k ≤ T) (N : ℕ) :
    ((T - 1).choose k : ℝ) * ((N : ℝ) + 1 + k) +
        ((T - 1).choose (k - 1) : ℝ) * ((N : ℝ) + k - T + 1) =
      (T.choose k : ℝ) * ((N : ℝ) + 1) := by
  have hPascal : (T.choose k : ℝ) =
      ((T - 1).choose (k - 1) : ℝ) + ((T - 1).choose k : ℝ) := by
    exact_mod_cast Nat.choose_eq_choose_pred_add hT1 hk
  have hT' : T - 1 + 1 = T := Nat.sub_add_cancel hT1
  have hMul0 := Nat.choose_mul_succ_eq (T - 1) k
  rw [hT'] at hMul0
  have hMul : ((T - 1).choose k : ℝ) * (T : ℝ) =
      (T.choose k : ℝ) * ((T : ℝ) - k) := by
    have := congrArg (fun m : ℕ => (m : ℝ)) hMul0
    simp only [Nat.cast_mul] at this
    rw [Nat.cast_sub hkT] at this
    exact this
  have hC2 : ((T - 1).choose (k - 1) : ℝ) =
      (T.choose k : ℝ) - ((T - 1).choose k : ℝ) := by linarith
  calc
    ((T - 1).choose k : ℝ) * ((N : ℝ) + 1 + k) +
          ((T - 1).choose (k - 1) : ℝ) * ((N : ℝ) + k - T + 1)
        = ((T - 1).choose k : ℝ) * ((N : ℝ) + 1 + k) +
            ((T.choose k : ℝ) - ((T - 1).choose k : ℝ)) * ((N : ℝ) + k - T + 1) := by
          rw [hC2]
    _ = (T.choose k : ℝ) * ((N : ℝ) + k - T + 1) +
            ((T - 1).choose k : ℝ) * (T : ℝ) := by ring
    _ = (T.choose k : ℝ) * ((N : ℝ) + k - T + 1) +
            (T.choose k : ℝ) * ((T : ℝ) - k) := by rw [hMul]
    _ = (T.choose k : ℝ) * ((N : ℝ) + 1) := by ring

/-- Evaluation of a descending Pochhammer polynomial at `x`, one step on the left. -/
lemma desc_eval_succ_left (m : ℕ) (x : ℝ) :
    (descPochhammer ℝ (m + 1)).eval x = x * (descPochhammer ℝ m).eval (x - 1) := by
  rw [descPochhammer_succ_left]
  simp

/-- Coefficients of the terminating hypergeometric polynomial `F`. -/
noncomputable def fCoef (N T k : ℕ) : ℝ :=
  ordinaryHypergeometricCoefficient (-(T : ℝ)) ((N : ℝ) + 1) ((N : ℝ) + 2 - (T : ℝ)) k

/-- Coefficients of the polynomial coming from the Rodrigues formula. -/
noncomputable def sCoef (N T k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * ((T - 1).choose k : ℝ) *
    (descPochhammer ℝ T).eval ((N + 1 + k : ℕ) : ℝ)

/-- The constant term times the `k`-th hypergeometric coefficient. -/
lemma s0_mul_f (hTN : T ≤ N) (hT1 : 1 ≤ T) (k : ℕ) :
    sCoef N T 0 * fCoef N T k =
      (-1 : ℝ) ^ k * (T.choose k : ℝ) * ((N : ℝ) + 1) *
        (descPochhammer ℝ (T - 1)).eval ((N : ℝ) + k) := by
  have hcpos : (0 : ℝ) < (N : ℝ) + 2 - (T : ℝ) := by
    have : (T : ℝ) ≤ N := by exact_mod_cast hTN
    linarith
  have hC : (ascPochhammer ℝ k).eval ((N : ℝ) + 2 - (T : ℝ)) ≠ 0 :=
    ne_of_gt (ascPochhammer_pos k _ hcpos)
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hA : (ascPochhammer ℝ k).eval (-(T : ℝ)) =
      (-1 : ℝ) ^ k * (descPochhammer ℝ k).eval (T : ℝ) :=
    ascPochhammer_eval_neg_eq_descPochhammer ℝ (T : ℝ) k
  have hD : (descPochhammer ℝ k).eval (T : ℝ) = ((Nat.factorial k * T.choose k : ℕ) : ℝ) := by
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have hcoef : (Nat.factorial k : ℝ)⁻¹ * ((-1 : ℝ) ^ k * ((Nat.factorial k : ℝ) * (T.choose k : ℝ))) =
      (-1 : ℝ) ^ k * (T.choose k : ℝ) := by
    field_simp [hfac]
  have hT' : T - 1 + 1 = T := Nat.sub_add_cancel hT1
  have hsucc : (descPochhammer ℝ T).eval ((N : ℝ) + 1) =
      ((N : ℝ) + 1) * (descPochhammer ℝ (T - 1)).eval ((N : ℝ)) := by
    have h := desc_eval_succ_left (T - 1) ((N : ℝ) + 1)
    rw [hT'] at h
    have hx : ((N : ℝ) + 1) - 1 = (N : ℝ) := by ring
    rw [hx] at h
    exact h
  have hratio := desc_asc_ratio hTN hT1 k
  push_cast at hratio
  have hDTB : (descPochhammer ℝ T).eval ((N : ℝ) + 1) *
        (ascPochhammer ℝ k).eval ((N : ℝ) + 1) =
      ((N : ℝ) + 1) *
        ((descPochhammer ℝ (T - 1)).eval ((N : ℝ) + k) *
          (ascPochhammer ℝ k).eval ((N : ℝ) + 2 - (T : ℝ))) := by
    rw [hsucc]
    calc
      (((N : ℝ) + 1) * (descPochhammer ℝ (T - 1)).eval (N : ℝ)) *
            (ascPochhammer ℝ k).eval ((N : ℝ) + 1)
          = ((N : ℝ) + 1) *
              ((descPochhammer ℝ (T - 1)).eval (N : ℝ) *
                (ascPochhammer ℝ k).eval ((N : ℝ) + 1)) := by ring
      _ = ((N : ℝ) + 1) *
              ((descPochhammer ℝ (T - 1)).eval ((N : ℝ) + k) *
                (ascPochhammer ℝ k).eval ((N : ℝ) + 2 - (T : ℝ))) := by
            rw [hratio]
  have hs0 : sCoef N T 0 = (descPochhammer ℝ T).eval ((N : ℝ) + 1) := by
    simp [sCoef]
  rw [hs0]
  unfold fCoef ordinaryHypergeometricCoefficient
  rw [Nat.cast_mul] at hD
  rw [hA, hD]
  calc
    (descPochhammer ℝ T).eval ((N : ℝ) + 1) *
          ((Nat.factorial k : ℝ)⁻¹ * ((-1 : ℝ) ^ k * ((Nat.factorial k : ℝ) * (T.choose k : ℝ))) *
            (ascPochhammer ℝ k).eval ((N : ℝ) + 1) *
              ((ascPochhammer ℝ k).eval ((N : ℝ) + 2 - (T : ℝ)))⁻¹)
        = (descPochhammer ℝ T).eval ((N : ℝ) + 1) *
            (((-1 : ℝ) ^ k * (T.choose k : ℝ)) *
              (ascPochhammer ℝ k).eval ((N : ℝ) + 1) *
                ((ascPochhammer ℝ k).eval ((N : ℝ) + 2 - (T : ℝ)))⁻¹) := by
          rw [hcoef]
    _ = (-1 : ℝ) ^ k * (T.choose k : ℝ) *
            ((descPochhammer ℝ T).eval ((N : ℝ) + 1) *
              (ascPochhammer ℝ k).eval ((N : ℝ) + 1)) *
              ((ascPochhammer ℝ k).eval ((N : ℝ) + 2 - (T : ℝ)))⁻¹ := by ring
    _ = (-1 : ℝ) ^ k * (T.choose k : ℝ) *
            (((N : ℝ) + 1) *
              ((descPochhammer ℝ (T - 1)).eval ((N : ℝ) + k) *
                (ascPochhammer ℝ k).eval ((N : ℝ) + 2 - (T : ℝ)))) *
              ((ascPochhammer ℝ k).eval ((N : ℝ) + 2 - (T : ℝ)))⁻¹ := by
          rw [hDTB]
    _ = (-1 : ℝ) ^ k * (T.choose k : ℝ) * ((N : ℝ) + 1) *
            (descPochhammer ℝ (T - 1)).eval ((N : ℝ) + k) *
              ((ascPochhammer ℝ k).eval ((N : ℝ) + 2 - (T : ℝ)) *
                ((ascPochhammer ℝ k).eval ((N : ℝ) + 2 - (T : ℝ)))⁻¹) := by ring
    _ = (-1 : ℝ) ^ k * (T.choose k : ℝ) * ((N : ℝ) + 1) *
            (descPochhammer ℝ (T - 1)).eval ((N : ℝ) + k) := by
          rw [mul_inv_cancel₀ hC, mul_one]

/-- The finite difference of the Rodrigues coefficients. -/
lemma s_diff_lhs (hTN : T ≤ N) (hT1 : 1 ≤ T) {k : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) :
    sCoef N T k - sCoef N T (k - 1) =
      (-1 : ℝ) ^ k * (T.choose k : ℝ) * ((N : ℝ) + 1) *
        (descPochhammer ℝ (T - 1)).eval ((N : ℝ) + k) := by
  cases k with
  | zero => omega
  | succ j =>
      have hT' : T - 1 + 1 = T := Nat.sub_add_cancel hT1
      have hleft : (descPochhammer ℝ T).eval ((N : ℝ) + 1 + (j + 1 : ℕ)) =
          ((N : ℝ) + 1 + (j + 1 : ℕ)) *
            (descPochhammer ℝ (T - 1)).eval ((N : ℝ) + (j + 1 : ℕ)) := by
        have h := desc_eval_succ_left (T - 1) ((N : ℝ) + 1 + (j + 1 : ℕ))
        rw [hT'] at h
        have hx : ((N : ℝ) + 1 + (j + 1 : ℕ)) - 1 = (N : ℝ) + (j + 1 : ℕ) := by ring
        rw [hx] at h
        exact h
      have hright : (descPochhammer ℝ T).eval ((N : ℝ) + (j + 1 : ℕ)) =
          (descPochhammer ℝ (T - 1)).eval ((N : ℝ) + (j + 1 : ℕ)) *
            ((N : ℝ) + (j + 1 : ℕ) - ((T : ℝ) - 1)) := by
        have h := descPochhammer_succ_eval (S := ℝ) (T - 1) ((N : ℝ) + (j + 1 : ℕ))
        rw [hT'] at h
        have hc : (((T - 1 : ℕ) : ℝ)) = (T : ℝ) - 1 := by
          rw [Nat.cast_sub hT1, Nat.cast_one]
        rw [hc] at h
        exact h
      have hbracket := choose_bracket hT1 (Nat.le_add_left 1 j) hkT N
      have hs : sCoef N T (j + 1) - sCoef N T (j + 1 - 1) =
          (-1 : ℝ) ^ (j + 1) *
            (((T - 1).choose (j + 1) : ℝ) * (descPochhammer ℝ T).eval ((N : ℝ) + 1 + (j + 1 : ℕ)) +
              ((T - 1).choose j : ℝ) * (descPochhammer ℝ T).eval ((N : ℝ) + (j + 1 : ℕ))) := by
        unfold sCoef
        have h1 : ((N + 1 + (j + 1) : ℕ) : ℝ) = (N : ℝ) + 1 + (j + 1 : ℕ) := by push_cast; ring
        have h2 : ((N + 1 + j : ℕ) : ℝ) = (N : ℝ) + (j + 1 : ℕ) := by push_cast; ring
        simp only [Nat.add_sub_cancel]
        rw [h1, h2, pow_succ]
        ring
      rw [hs]
      have hbracket' :
          ((T - 1).choose (j + 1) : ℝ) * ((N : ℝ) + 1 + (j + 1 : ℕ)) +
              ((T - 1).choose j : ℝ) * ((N : ℝ) + (j + 1 : ℕ) - ((T : ℝ) - 1)) =
            (T.choose (j + 1) : ℝ) * ((N : ℝ) + 1) := by
        have hb := hbracket
        simp only [Nat.add_sub_cancel] at hb
        rw [show (N : ℝ) + (j + 1 : ℕ) - ((T : ℝ) - 1) =
            (N : ℝ) + (j + 1 : ℕ) - T + 1 by ring]
        exact hb
      calc
        (-1 : ℝ) ^ (j + 1) *
              (((T - 1).choose (j + 1) : ℝ) *
                    (descPochhammer ℝ T).eval ((N : ℝ) + 1 + (j + 1 : ℕ)) +
                ((T - 1).choose j : ℝ) *
                    (descPochhammer ℝ T).eval ((N : ℝ) + (j + 1 : ℕ)))
            = (-1 : ℝ) ^ (j + 1) *
                ((descPochhammer ℝ (T - 1)).eval ((N : ℝ) + (j + 1 : ℕ)) *
                  (((T - 1).choose (j + 1) : ℝ) * ((N : ℝ) + 1 + (j + 1 : ℕ)) +
                    ((T - 1).choose j : ℝ) *
                      ((N : ℝ) + (j + 1 : ℕ) - ((T : ℝ) - 1)))) := by
              rw [hleft, hright]
              ring
        _ = (-1 : ℝ) ^ (j + 1) *
                ((descPochhammer ℝ (T - 1)).eval ((N : ℝ) + (j + 1 : ℕ)) *
                  ((T.choose (j + 1) : ℝ) * ((N : ℝ) + 1))) := by
              rw [hbracket']
        _ = (-1 : ℝ) ^ (j + 1) * (T.choose (j + 1) : ℝ) * ((N : ℝ) + 1) *
                (descPochhammer ℝ (T - 1)).eval ((N : ℝ) + (j + 1 : ℕ)) := by ring

/-- The finite difference of the Rodrigues coefficients equals the constant term times
the corresponding hypergeometric coefficient. -/
lemma s_diff (hTN : T ≤ N) (hT1 : 1 ≤ T) {k : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) :
    sCoef N T k - sCoef N T (k - 1) = sCoef N T 0 * fCoef N T k := by
  rw [s_diff_lhs hTN hT1 hk hkT, s0_mul_f hTN hT1 k]

/-- The constant Rodrigues coefficient is nonzero. -/
lemma sCoef_zero_ne_zero (hTN : T ≤ N) : sCoef N T 0 ≠ 0 := by
  have hlt : N + 1 > T := by omega
  have hne : (N + 1).descFactorial T ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have h := descPochhammer_eval_eq_descFactorial (R := ℝ) (N + 1) T
  have hcast : (((N + 1 : ℕ) : ℝ)) = (N : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h
  simp [sCoef, h, hne]

/-- The constant hypergeometric coefficient is one. -/
lemma fCoef_zero : fCoef N T 0 = 1 := by
  simp [fCoef, ordinaryHypergeometricCoefficient]

/-- Hypergeometric coefficients vanish past the degree. -/
lemma fCoef_eq_zero_of_gt {k : ℕ} (h : T < k) : fCoef N T k = 0 := by
  have hA : (ascPochhammer ℝ k).eval (-(T : ℝ)) = 0 :=
    ascPochhammer_eval_neg_coe_nat_of_lt h
  simp [fCoef, ordinaryHypergeometricCoefficient, hA]

/-- Rodrigues coefficients vanish past the degree. -/
lemma sCoef_eq_zero_of_le (hT1 : 1 ≤ T) {k : ℕ} (h : T ≤ k) : sCoef N T k = 0 := by
  have hc : (T - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [sCoef, hc]

/-- The polynomial with the hypergeometric coefficients. -/
noncomputable def Fpoly (N T : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (T + 1), C (fCoef N T k) * X ^ k

/-- The polynomial with the normalized Rodrigues coefficients. -/
noncomputable def Gpoly (N T : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range T, C (sCoef N T k / sCoef N T 0) * X ^ k

lemma coeff_Fpoly (k : ℕ) : (Fpoly N T).coeff k = fCoef N T k := by
  unfold Fpoly
  rw [finsetSum_coeff]
  by_cases hk : k ≤ T
  · simp [hk, coeff_C_mul, coeff_X_pow]
  · have hf := fCoef_eq_zero_of_gt (N := N) (lt_of_not_ge hk)
    simp [hk, hf, coeff_C_mul, coeff_X_pow]

lemma coeff_Gpoly (hT1 : 1 ≤ T) (k : ℕ) :
    (Gpoly N T).coeff k = sCoef N T k / sCoef N T 0 := by
  unfold Gpoly
  rw [finsetSum_coeff]
  by_cases hk : k < T
  · simp [hk, coeff_C_mul, coeff_X_pow]
  · have hs := sCoef_eq_zero_of_le (N := N) hT1 (le_of_not_gt hk)
    simp [hk, hs, coeff_C_mul, coeff_X_pow]

/-- The Rodrigues/Euler polynomial identity: `F = (1 - u) G`. -/
lemma Fpoly_eq (hTN : T ≤ N) (hT1 : 1 ≤ T) :
    Fpoly N T = (1 - X) * Gpoly N T := by
  have hs0 := sCoef_zero_ne_zero hTN
  ext k
  rw [coeff_Fpoly, sub_mul, one_mul, coeff_sub, coeff_Gpoly hT1]
  cases k with
  | zero =>
      simp [fCoef_zero, hs0]
  | succ j =>
      rw [coeff_X_mul, coeff_Gpoly hT1]
      by_cases hk : j + 1 ≤ T
      · have hsd := s_diff hTN hT1 (Nat.le_add_left 1 j) hk
        have hsd' : sCoef N T (j + 1) - sCoef N T (j + 1 - 1) =
            sCoef N T 0 * fCoef N T (j + 1) := hsd
        simp only [Nat.add_sub_cancel] at hsd'
        rw [div_sub_div_same]
        have hdiv : (sCoef N T (j + 1) - sCoef N T j) / sCoef N T 0 =
            fCoef N T (j + 1) := by
          rw [hsd']
          field_simp [hs0]
        exact hdiv.symm
      · have hf := fCoef_eq_zero_of_gt (N := N) (lt_of_not_ge hk)
        have hs1 := sCoef_eq_zero_of_le (N := N) hT1 (le_of_lt (lt_of_not_ge hk))
        have hs2 := sCoef_eq_zero_of_le (N := N) hT1 (by omega : T ≤ j)
        simp [hf, hs1, hs2]

/-- The polynomial with the unnormalized Rodrigues coefficients. -/
noncomputable def Spoly (N T : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range T, C (sCoef N T k) * X ^ k

/-- The hypergeometric function is the evaluation of its coefficient polynomial. -/
lemma F_eq_Fpoly (u : ℝ) : OMA.S_mo_165461.F N T u = (Fpoly N T).eval u := by
  unfold OMA.S_mo_165461.F
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp
  have hsum : (∑' k : ℕ, ordinaryHypergeometricCoefficient (-(T : ℝ)) ((N : ℝ) + 1)
        ((N : ℝ) + 2 - (T : ℝ)) k * u ^ k) =
      ∑ k ∈ Finset.range (T + 1), ordinaryHypergeometricCoefficient (-(T : ℝ)) ((N : ℝ) + 1)
        ((N : ℝ) + 2 - (T : ℝ)) k * u ^ k := by
    apply tsum_eq_sum
    intro k hk
    have hlt : T < k := by
      simp only [Finset.mem_range, not_lt] at hk
      omega
    have hf := fCoef_eq_zero_of_gt (N := N) hlt
    unfold fCoef at hf
    rw [hf, zero_mul]
  rw [hsum]
  simp [Fpoly, eval_finsetSum, eval_mul, eval_C, eval_pow, fCoef]

/-- Euler/Rodrigues factorization of `F`. -/
lemma F_eq (hTN : T ≤ N) (hT1 : 1 ≤ T) (u : ℝ) :
    OMA.S_mo_165461.F N T u = (1 - u) * (Gpoly N T).eval u := by
  rw [F_eq_Fpoly, Fpoly_eq hTN hT1, eval_mul, eval_sub, eval_one, eval_X]

lemma eval_Gpoly (u : ℝ) :
    (Gpoly N T).eval u = (Spoly N T).eval u / sCoef N T 0 := by
  simp [Gpoly, Spoly, eval_finsetSum, eval_mul, eval_C, eval_pow, Finset.sum_div, div_mul_eq_mul_div]

/-- The `T`-th derivative of the Rodrigues polynomial. -/
lemma derivative_R (hTN : T ≤ N) (hT1 : 1 ≤ T) :
    derivative^[T] (X ^ (N + 1) * (1 - X) ^ (T - 1) : ℝ[X]) =
      X ^ (N + 1 - T) * Spoly N T := by
  have hT' : T - 1 + 1 = T := Nat.sub_add_cancel hT1
  have hR : (X ^ (N + 1) * (1 - X) ^ (T - 1) : ℝ[X]) =
      ∑ m ∈ Finset.range T, C ((-1 : ℝ) ^ m * ((T - 1).choose m : ℝ)) * X ^ (N + 1 + m) := by
    have h1X : (1 : ℝ[X]) - X = -X + 1 := by ring
    rw [h1X, add_pow, hT']
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [one_pow, mul_one]
    rw [neg_pow]
    have hcast : (((T - 1).choose m : ℕ) : ℝ[X]) = C (((T - 1).choose m : ℝ)) := by
      rw [C_eq_natCast]
    rw [hcast]
    have hneg : ((-1 : ℝ[X]) ^ m) = C ((-1 : ℝ) ^ m) := by simp
    rw [hneg]
    calc
      X ^ (N + 1) * (C ((-1 : ℝ) ^ m) * X ^ m * C ((T - 1).choose m : ℝ))
          = (C ((-1 : ℝ) ^ m) * C ((T - 1).choose m : ℝ)) * (X ^ (N + 1) * X ^ m) := by
            ring
      _ = C ((-1 : ℝ) ^ m * ((T - 1).choose m : ℝ)) * X ^ (N + 1 + m) := by
            rw [← C_mul, ← pow_add]
  rw [hR, iterate_derivative_sum]
  unfold Spoly
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul]
  have hexp : N + 1 + m - T = (N + 1 - T) + m := by omega
  rw [hexp, pow_add, ← mul_assoc, ← C_mul]
  have hs : sCoef N T m = (-1 : ℝ) ^ m * ((T - 1).choose m : ℝ) *
      ((Nat.descFactorial (N + 1 + m) T : ℕ) : ℝ) := by
    unfold sCoef
    rw [descPochhammer_eval_eq_descFactorial]
  rw [hs]
  ring

/-- Derivatives of order `< T` of the Rodrigues polynomial vanish at `0`. -/
lemma deriv_R_eval_zero (hTN : T ≤ N) {m : ℕ} (hm : m < T) :
    (derivative^[m] (X ^ (N + 1) * (1 - X) ^ (T - 1) : ℝ[X])).eval 0 = 0 := by
  have hdvd : (X : ℝ[X]) ^ (N + 1) ∣ X ^ (N + 1) * (1 - X) ^ (T - 1) :=
    dvd_mul_right _ _
  have h := pow_sub_dvd_iterate_derivative_of_pow_dvd (p := X ^ (N + 1) * (1 - X) ^ (T - 1))
    (q := X) (n := N + 1) m hdvd
  have hexp : 0 < N + 1 - m := by omega
  have heval : (X ^ (N + 1 - m) : ℝ[X]).eval 0 = 0 := by simp [hexp.ne']
  exact eval_eq_zero_of_dvd_of_eval_eq_zero h heval

/-- Derivatives of order `< T - 1` of the Rodrigues polynomial vanish at `1`. -/
lemma deriv_R_eval_one {m : ℕ} (hm : m < T - 1) :
    (derivative^[m] (X ^ (N + 1) * (1 - X) ^ (T - 1) : ℝ[X])).eval 1 = 0 := by
  have hdvd : (1 - X : ℝ[X]) ^ (T - 1) ∣ X ^ (N + 1) * (1 - X) ^ (T - 1) := by
    rw [mul_comm]
    exact dvd_mul_right _ _
  have h := pow_sub_dvd_iterate_derivative_of_pow_dvd (p := X ^ (N + 1) * (1 - X) ^ (T - 1))
    (q := 1 - X) (n := T - 1) m hdvd
  have hexp : 0 < T - 1 - m := by omega
  have heval : ((1 - X) ^ (T - 1 - m) : ℝ[X]).eval 1 = 0 := by simp [hexp.ne']
  exact eval_eq_zero_of_dvd_of_eval_eq_zero h heval

/-- Integration by parts on `[0, 1]` for polynomial functions. -/
lemma ibp_step (q v : ℝ[X]) :
    ∫ x in (0 : ℝ)..1, q.eval x * v.derivative.eval x =
      q.eval 1 * v.eval 1 - q.eval 0 * v.eval 0 -
        ∫ x in (0 : ℝ)..1, q.derivative.eval x * v.eval x := by
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => q.hasDerivAt x) (fun x _ => v.hasDerivAt x)
    (q.derivative.continuous.intervalIntegrable 0 1)
    (v.derivative.continuous.intervalIntegrable 0 1)

/-- Iterated integration by parts: if the lower derivatives of `R` vanish at `0`,
and all but the top one vanish at `1`, then the integral against a low-degree polynomial
picks out only the boundary term at `1`. -/
lemma ibp (R q : ℝ[X]) : ∀ k : ℕ, q.natDegree < k + 1 →
    (∀ m < k, (derivative^[m] R).eval 1 = 0) →
    (∀ m ≤ k, (derivative^[m] R).eval 0 = 0) →
    ∫ x in (0 : ℝ)..1, q.eval x * (derivative^[k + 1] R).eval x =
      q.eval 1 * (derivative^[k] R).eval 1 := by
  intro k
  induction k generalizing q with
  | zero =>
      intro hq h1 h0
      have hq' : q.derivative = 0 := derivative_of_natDegree_zero (Nat.lt_one_iff.mp hq)
      have h := ibp_step q R
      simp only [Function.iterate_zero_apply, Function.iterate_one] at h ⊢
      have h0' : R.eval 0 = 0 := h0 0 (le_refl 0)
      simp [hq', h0'] at h ⊢
      exact h
  | succ k ih =>
      intro hq h1 h0
      have hstep : derivative^[k + 1 + 1] R = (derivative^[k + 1] R).derivative := by
        rw [Function.iterate_succ_apply']
      rw [hstep]
      have h := ibp_step q (derivative^[k + 1] R)
      have h0' : (derivative^[k + 1] R).eval 0 = 0 := h0 (k + 1) (le_refl _)
      have hqd : q.derivative.natDegree < k + 1 := by
        have := natDegree_derivative_le q
        omega
      have h1' : ∀ m < k, (derivative^[m] R).eval 1 = 0 := fun m hm =>
        h1 m (lt_trans hm (Nat.lt_succ_self k))
      have h0'' : ∀ m ≤ k, (derivative^[m] R).eval 0 = 0 := fun m hm =>
        h0 m (le_trans hm (Nat.le_succ k))
      have hih := ih q.derivative hqd h1' h0''
      have h1k : (derivative^[k] R).eval 1 = 0 := h1 k (Nat.lt_succ_self k)
      rw [hih, h1k, mul_zero, sub_zero, h0', mul_zero, sub_zero] at h
      exact h

/-- Orthogonality: the `T`-th derivative of the Rodrigues polynomial is orthogonal
to every polynomial of degree `< T` that vanishes at `1`. -/
lemma orthogonality (hTN : T ≤ N) (hT1 : 1 ≤ T) (q : ℝ[X])
    (hq : q.natDegree < T) (hq1 : q.eval 1 = 0) :
    ∫ x in (0 : ℝ)..1, q.eval x *
        (derivative^[T] (X ^ (N + 1) * (1 - X) ^ (T - 1) : ℝ[X])).eval x = 0 := by
  have hT' : T - 1 + 1 = T := Nat.sub_add_cancel hT1
  have h := ibp (X ^ (N + 1) * (1 - X) ^ (T - 1) : ℝ[X]) q (T - 1)
    (by rwa [hT'])
    (fun m hm => deriv_R_eval_one hm)
    (fun m hm => deriv_R_eval_zero hTN (by omega))
  rw [hT'] at h
  rw [h, hq1, zero_mul]

/-- Pointwise relation between `u^(N+1-T) F(u)` and the Rodrigues derivative. -/
lemma u_pow_F (hTN : T ≤ N) (hT1 : 1 ≤ T) (u : ℝ) :
    u ^ (N + 1 - T) * OMA.S_mo_165461.F N T u =
      (1 - u) / sCoef N T 0 *
        (derivative^[T] (X ^ (N + 1) * (1 - X) ^ (T - 1) : ℝ[X])).eval u := by
  have hder := derivative_R hTN hT1
  have hder' : (derivative^[T] (X ^ (N + 1) * (1 - X) ^ (T - 1) : ℝ[X])).eval u =
      u ^ (N + 1 - T) * (Spoly N T).eval u := by
    rw [hder, eval_mul, eval_pow, eval_X]
  have hF := F_eq hTN hT1 u
  rw [eval_Gpoly] at hF
  rw [hder', hF]
  ring

/-- The moments of `F` against the Jacobi weight vanish in the required range. -/
lemma J_eq_zero (hTN : T ≤ N) (hT1 : 1 ≤ T) (hT2 : 2 ≤ T) {r : ℕ} (hr : r ≤ T - 2) :
    ∫ u in (0 : ℝ)..1, u ^ (N + 1 - T + r) * (1 - u) ^ (T - 2 - r) *
        OMA.S_mo_165461.F N T u = 0 := by
  set q : ℝ[X] := X ^ r * (1 - X) ^ (T - 1 - r)
  have hqeval : ∀ u : ℝ, q.eval u = u ^ r * (1 - u) ^ (T - 1 - r) := by
    intro u
    simp [q, eval_mul, eval_pow, eval_X, eval_sub, eval_one]
  have hqdeg : q.natDegree < T := by
    have hXr : (X ^ r : ℝ[X]).natDegree ≤ r := by
      have := natDegree_pow_le (p := (X : ℝ[X])) (n := r)
      simpa using this
    have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := by
      calc
        (1 - X : ℝ[X]).natDegree ≤ max (1 : ℝ[X]).natDegree X.natDegree :=
          natDegree_sub_le _ _
        _ ≤ 1 := by simp
    have hpow : ((1 - X) ^ (T - 1 - r) : ℝ[X]).natDegree ≤ T - 1 - r := by
      have := natDegree_pow_le (p := (1 - X : ℝ[X])) (n := T - 1 - r)
      calc
        ((1 - X) ^ (T - 1 - r) : ℝ[X]).natDegree ≤ (T - 1 - r) * (1 - X : ℝ[X]).natDegree := this
        _ ≤ (T - 1 - r) * 1 := Nat.mul_le_mul_left _ h1X
        _ = T - 1 - r := Nat.mul_one _
    calc
      q.natDegree ≤ (X ^ r : ℝ[X]).natDegree + ((1 - X) ^ (T - 1 - r) : ℝ[X]).natDegree :=
        natDegree_mul_le
      _ ≤ r + (T - 1 - r) := Nat.add_le_add hXr hpow
      _ = T - 1 := by omega
      _ < T := by omega
  have hq1 : q.eval 1 = 0 := by
    have hexp : 0 < T - 1 - r := by omega
    simp [q, eval_mul, eval_pow, eval_X, eval_sub, eval_one, hexp.ne']
  have hpoint : ∀ u : ℝ, u ^ (N + 1 - T + r) * (1 - u) ^ (T - 2 - r) *
        OMA.S_mo_165461.F N T u =
      (1 / sCoef N T 0) *
        (q.eval u *
          (derivative^[T] (X ^ (N + 1) * (1 - X) ^ (T - 1) : ℝ[X])).eval u) := by
    intro u
    have hderF := u_pow_F hTN hT1 u
    have hexp : T - 2 - r + 1 = T - 1 - r := by omega
    rw [hqeval, pow_add]
    calc
      u ^ (N + 1 - T) * u ^ r * (1 - u) ^ (T - 2 - r) * OMA.S_mo_165461.F N T u
          = u ^ r * (1 - u) ^ (T - 2 - r) *
              (u ^ (N + 1 - T) * OMA.S_mo_165461.F N T u) := by ring
      _ = u ^ r * (1 - u) ^ (T - 2 - r) *
              ((1 - u) / sCoef N T 0 *
                (derivative^[T] (X ^ (N + 1) * (1 - X) ^ (T - 1) : ℝ[X])).eval u) := by
            rw [hderF]
      _ = (1 / sCoef N T 0) *
              (u ^ r * ((1 - u) ^ (T - 2 - r) * (1 - u)) *
                (derivative^[T] (X ^ (N + 1) * (1 - X) ^ (T - 1) : ℝ[X])).eval u) := by ring
      _ = (1 / sCoef N T 0) *
              (u ^ r * (1 - u) ^ (T - 1 - r) *
                (derivative^[T] (X ^ (N + 1) * (1 - X) ^ (T - 1) : ℝ[X])).eval u) := by
            rw [← pow_succ, hexp]
      _ = (1 / sCoef N T 0) *
              ((u ^ r * (1 - u) ^ (T - 1 - r)) *
                (derivative^[T] (X ^ (N + 1) * (1 - X) ^ (T - 1) : ℝ[X])).eval u) := by ring
  have hint : (∫ u in (0 : ℝ)..1, u ^ (N + 1 - T + r) * (1 - u) ^ (T - 2 - r) *
        OMA.S_mo_165461.F N T u) =
      ∫ u in (0 : ℝ)..1, (1 / sCoef N T 0) *
        (q.eval u *
          (derivative^[T] (X ^ (N + 1) * (1 - X) ^ (T - 1) : ℝ[X])).eval u) := by
    apply intervalIntegral.integral_congr
    intro u _
    exact hpoint u
  rw [hint, intervalIntegral.integral_const_mul, orthogonality hTN hT1 q hqdeg hq1, mul_zero]

/-- The vanishing of the moments needed for the asymptotic expansion. -/
lemma J_j_eq_zero (hTN : T ≤ N) (hT1 : 1 ≤ T) (hT2 : 2 ≤ T) (hn : 2 ≤ n)
    (hnT : n ≤ T) {j : ℕ} (hj : j ≤ T - n) :
    ∫ u in (0 : ℝ)..1, u ^ (N + 1 - n - j) * (1 - u) ^ (n - 2 + j) *
        OMA.S_mo_165461.F N T u = 0 := by
  have hr : T - n - j ≤ T - 2 := by omega
  have h := J_eq_zero hTN hT1 hT2 (r := T - n - j) hr
  have hexp1 : N + 1 - T + (T - n - j) = N + 1 - n - j := by omega
  have hexp2 : T - 2 - (T - n - j) = n - 2 + j := by omega
  rwa [hexp1, hexp2] at h

/-- The polynomial whose coefficient gives the limit. -/
noncomputable def Bpoly (n N : ℕ) : ℝ[X] :=
  (1 + X) ^ (N + 3 - 2 * n) * (2 + X) ^ (n - 2)

/-- The expansion of the homogeneous factor in the integrand. -/
lemma expand_A (hN : N = n.choose 2) (hn : 3 ≤ n) (hnN : n ≤ N) (u s : ℝ) :
    (u + s) ^ (N + 3 - 2 * n) * (2 * u + s) ^ (n - 2) =
      ∑ j ∈ Finset.range (N + 1 - n + 1),
        (Bpoly n N).coeff j * u ^ (N + 1 - n - j) * s ^ j := by
  have ha : 2 * n ≤ N + 3 := two_mul_le hN hn
  have hD : (N + 3 - 2 * n) + (n - 2) = N + 1 - n := by omega
  have h1X : (1 + X : ℝ[X]) = X + C 1 := by rw [add_comm]; simp
  have h2X : (2 + X : ℝ[X]) = X + C 2 := by rw [add_comm]; simp [C_ofNat]
  have hmon1 : (1 + X : ℝ[X]).Monic := by
    rw [h1X]
    exact monic_X_add_C 1
  have hmon2 : (2 + X : ℝ[X]).Monic := by
    rw [h2X]
    exact monic_X_add_C 2
  have hmon : (Bpoly n N).Monic := (hmon1.pow _).mul (hmon2.pow _)
  have hnd1 : (1 + X : ℝ[X]).natDegree = 1 := by
    rw [h1X]
    exact natDegree_X_add_C 1
  have hnd2 : (2 + X : ℝ[X]).natDegree = 1 := by
    rw [h2X]
    exact natDegree_X_add_C 2
  have hBnat : (Bpoly n N).natDegree = N + 1 - n := by
    unfold Bpoly
    rw [natDegree_mul (hmon1.pow _).ne_zero (hmon2.pow _).ne_zero,
      natDegree_pow, natDegree_pow, hnd1, hnd2, mul_one, mul_one, hD]
  have hcoeffD : (Bpoly n N).coeff (N + 1 - n) = 1 := by
    rw [← hBnat]
    exact hmon.coeff_natDegree
  by_cases hu : u = 0
  · subst u
    simp only [zero_add, mul_zero]
    rw [← pow_add, hD]
    have hsingle : (∑ j ∈ Finset.range (N + 1 - n + 1),
          (Bpoly n N).coeff j * 0 ^ (N + 1 - n - j) * s ^ j) =
        (Bpoly n N).coeff (N + 1 - n) * 0 ^ (N + 1 - n - (N + 1 - n)) * s ^ (N + 1 - n) := by
      apply Finset.sum_eq_single (N + 1 - n)
      · intro j hj hjD
        have hjlt : j < N + 1 - n := by
          have := Finset.mem_range.mp hj
          omega
        have hne : N + 1 - n - j ≠ 0 := by omega
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (N + 1 - n))) hnot
    rw [hsingle]
    simp [hcoeffD]
  · have hBeval : (Bpoly n N).eval (s / u) =
        ∑ j ∈ Finset.range (N + 1 - n + 1),
          (Bpoly n N).coeff j * (s / u) ^ j := by
      have h := as_sum_range_C_mul_X_pow (Bpoly n N)
      rw [hBnat] at h
      have := congrArg (fun p : ℝ[X] => p.eval (s / u)) h
      simpa [eval_finsetSum, eval_mul, eval_C, eval_pow] using this
    have hA : u ^ (N + 1 - n) * (Bpoly n N).eval (s / u) =
        (u + s) ^ (N + 3 - 2 * n) * (2 * u + s) ^ (n - 2) := by
      unfold Bpoly
      rw [eval_mul, eval_pow, eval_pow, eval_add, eval_one, eval_X, eval_add,
        eval_ofNat, eval_X]
      rw [← hD, pow_add]
      calc
        (u ^ (N + 3 - 2 * n) * u ^ (n - 2)) * ((1 + s / u) ^ (N + 3 - 2 * n) *
              (2 + s / u) ^ (n - 2))
            = (u ^ (N + 3 - 2 * n) * (1 + s / u) ^ (N + 3 - 2 * n)) *
                (u ^ (n - 2) * (2 + s / u) ^ (n - 2)) := by ring
        _ = (u * (1 + s / u)) ^ (N + 3 - 2 * n) * (u * (2 + s / u)) ^ (n - 2) := by
              rw [mul_pow, mul_pow]
        _ = (u + s) ^ (N + 3 - 2 * n) * (2 * u + s) ^ (n - 2) := by
              congr 1
              · congr 1
                field_simp [hu]
              · congr 1
                field_simp [hu]
    rw [← hA, hBeval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjD : j ≤ N + 1 - n := by
      have := Finset.mem_range.mp hj
      omega
    rw [div_pow, pow_sub₀ u hu hjD]
    field_simp [hu]

/-- The `j`-th moment occurring in the expansion. -/
noncomputable def Jterm (N T n j : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, u ^ (N + 1 - n - j) * (1 - u) ^ (n - 2 + j) *
    OMA.S_mo_165461.F N T u

/-- The hypergeometric function is a polynomial, hence continuous. -/
lemma continuous_F : Continuous (fun u : ℝ => OMA.S_mo_165461.F N T u) := by
  have h : (fun u : ℝ => OMA.S_mo_165461.F N T u) =
      fun u : ℝ => (Fpoly N T).eval u := funext fun u => F_eq_Fpoly u
  rw [h]
  exact (Fpoly N T).continuous

/-- Each expanded summand is continuous. -/
lemma continuous_Jterm_fun (n j : ℕ) :
    Continuous (fun u : ℝ => u ^ (N + 1 - n - j) * (1 - u) ^ (n - 2 + j) *
      OMA.S_mo_165461.F N T u) := by
  exact ((continuous_pow _).mul ((continuous_const.sub continuous_id).pow _)).mul continuous_F

/-- Expanding the homogeneous factor under the integral gives a finite sum of moments. -/
lemma I_eq_sum (hN : N = n.choose 2) (hn : 3 ≤ n) (hnN : n ≤ N) (z : ℝ) :
    ∫ u in (0 : ℝ)..1,
        (1 - u) ^ (n - 2) * (2 * u + z * (1 - u)) ^ (n - 2) *
          (u + z * (1 - u)) ^ (N + 3 - 2 * n) * OMA.S_mo_165461.F N T u =
      ∑ j ∈ Finset.range (N + 1 - n + 1),
        (Bpoly n N).coeff j * z ^ j * Jterm N T n j := by
  have hpoint : ∀ u : ℝ,
      (1 - u) ^ (n - 2) * (2 * u + z * (1 - u)) ^ (n - 2) *
          (u + z * (1 - u)) ^ (N + 3 - 2 * n) * OMA.S_mo_165461.F N T u =
        ∑ j ∈ Finset.range (N + 1 - n + 1),
          (Bpoly n N).coeff j * z ^ j *
            (u ^ (N + 1 - n - j) * (1 - u) ^ (n - 2 + j) * OMA.S_mo_165461.F N T u) := by
    intro u
    have hA := expand_A hN hn hnN u (z * (1 - u))
    calc
      (1 - u) ^ (n - 2) * (2 * u + z * (1 - u)) ^ (n - 2) *
            (u + z * (1 - u)) ^ (N + 3 - 2 * n) * OMA.S_mo_165461.F N T u =
          (1 - u) ^ (n - 2) * ((u + z * (1 - u)) ^ (N + 3 - 2 * n) *
            (2 * u + z * (1 - u)) ^ (n - 2)) * OMA.S_mo_165461.F N T u := by ring
      _ = (1 - u) ^ (n - 2) *
            (∑ j ∈ Finset.range (N + 1 - n + 1),
              (Bpoly n N).coeff j * u ^ (N + 1 - n - j) * (z * (1 - u)) ^ j) *
              OMA.S_mo_165461.F N T u := by rw [hA]
      _ = ∑ j ∈ Finset.range (N + 1 - n + 1),
            (1 - u) ^ (n - 2) * ((Bpoly n N).coeff j * u ^ (N + 1 - n - j) * (z * (1 - u)) ^ j) *
              OMA.S_mo_165461.F N T u := by rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ j ∈ Finset.range (N + 1 - n + 1),
            (Bpoly n N).coeff j * z ^ j *
              (u ^ (N + 1 - n - j) * (1 - u) ^ (n - 2 + j) * OMA.S_mo_165461.F N T u) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hsj : (z * (1 - u)) ^ j = z ^ j * (1 - u) ^ j := mul_pow _ _ _
            have hp : (1 - u) ^ (n - 2) * (1 - u) ^ j = (1 - u) ^ (n - 2 + j) :=
              (pow_add _ _ _).symm
            calc
              (1 - u) ^ (n - 2) * ((Bpoly n N).coeff j * u ^ (N + 1 - n - j) * (z * (1 - u)) ^ j) *
                    OMA.S_mo_165461.F N T u =
                  (Bpoly n N).coeff j * u ^ (N + 1 - n - j) * z ^ j *
                    ((1 - u) ^ (n - 2) * (1 - u) ^ j) * OMA.S_mo_165461.F N T u := by
                    rw [hsj]; ring
              _ = (Bpoly n N).coeff j * z ^ j *
                    (u ^ (N + 1 - n - j) * (1 - u) ^ (n - 2 + j) * OMA.S_mo_165461.F N T u) := by
                    rw [hp]; ring
  have hint : (fun u : ℝ =>
        (1 - u) ^ (n - 2) * (2 * u + z * (1 - u)) ^ (n - 2) *
          (u + z * (1 - u)) ^ (N + 3 - 2 * n) * OMA.S_mo_165461.F N T u) =
      fun u : ℝ => ∑ j ∈ Finset.range (N + 1 - n + 1),
        (Bpoly n N).coeff j * z ^ j *
          (u ^ (N + 1 - n - j) * (1 - u) ^ (n - 2 + j) * OMA.S_mo_165461.F N T u) :=
    funext hpoint
  rw [hint]
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => ((continuous_Jterm_fun n j).const_mul _).intervalIntegrable 0 1)]
  apply Finset.sum_congr rfl
  intro j hj
  unfold Jterm
  rw [intervalIntegral.integral_const_mul]

/-- Factoring out the first nonvanishing power of `z` from the expanded integral. -/
lemma I_eq_zpow_mul (hN : N = n.choose 2) (hn : 3 ≤ n) (hnN : n ≤ N)
    (hTN : T ≤ N) (hnT : n ≤ T) (hT1 : 1 ≤ T) (hT2 : 2 ≤ T) (z : ℝ) :
    ∫ u in (0 : ℝ)..1,
        (1 - u) ^ (n - 2) * (2 * u + z * (1 - u)) ^ (n - 2) *
          (u + z * (1 - u)) ^ (N + 3 - 2 * n) * OMA.S_mo_165461.F N T u =
      z ^ (T + 1 - n) *
        ((Bpoly n N).coeff (T + 1 - n) * Jterm N T n (T + 1 - n) +
          ∑ j ∈ Finset.Ico (T + 2 - n) (N + 2 - n),
            (Bpoly n N).coeff j * z ^ (j - (T + 1 - n)) * Jterm N T n j) := by
  rw [I_eq_sum hN hn hnN z]
  have hle : T + 2 - n ≤ N + 2 - n := by omega
  have hsum := Finset.sum_range_add_sum_Ico
    (fun j => (Bpoly n N).coeff j * z ^ j * Jterm N T n j) hle
  have hD : N + 1 - n + 1 = N + 2 - n := by omega
  rw [hD]
  rw [← hsum]
  have hsucc : T + 2 - n = (T + 1 - n) + 1 := by omega
  rw [hsucc, Finset.sum_range_succ]
  have hlower : (∑ j ∈ Finset.range (T + 1 - n),
        (Bpoly n N).coeff j * z ^ j * Jterm N T n j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjm : j ≤ T - n := by
      have := Finset.mem_range.mp hj
      omega
    have hJ : Jterm N T n j = 0 :=
      J_j_eq_zero hTN hT1 hT2 (by omega) hnT hjm
    rw [hJ, mul_zero]
  rw [hlower, zero_add]
  have hIco : (∑ j ∈ Finset.Ico (T + 1 - n + 1) (N + 2 - n),
        (Bpoly n N).coeff j * z ^ j * Jterm N T n j) =
      z ^ (T + 1 - n) * ∑ j ∈ Finset.Ico (T + 1 - n + 1) (N + 2 - n),
        (Bpoly n N).coeff j * z ^ (j - (T + 1 - n)) * Jterm N T n j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hmj : T + 1 - n ≤ j := by
      have := (Finset.mem_Ico.mp hj).1
      omega
    have hzj : z ^ j = z ^ (T + 1 - n) * z ^ (j - (T + 1 - n)) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hzj]
    ring
  rw [hIco]
  have hIco' : Finset.Ico (T + 1 - n + 1) (N + 2 - n) = Finset.Ico (T + 2 - n) (N + 2 - n) := by
    congr 1
    omega
  rw [hIco']
  have hmain : (Bpoly n N).coeff (T + 1 - n) * z ^ (T + 1 - n) * Jterm N T n (T + 1 - n) =
      z ^ (T + 1 - n) * ((Bpoly n N).coeff (T + 1 - n) * Jterm N T n (T + 1 - n)) := by ring
  rw [hmain, ← mul_add]

/-- The substitution `t = u / (z + (1 - z) u)`. -/
noncomputable def tFun (z u : ℝ) : ℝ := u / (z + (1 - z) * u)

/-- The integrand of `P`, as a function of `t`. -/
noncomputable def HFun (n N T : ℕ) (z t : ℝ) : ℝ :=
  (1 - t ^ 2) ^ (n - 2) / (1 - (1 - z) * t) ^ (N + 1) *
    OMA.S_mo_165461.F N T (t * z / (1 - (1 - z) * t))

lemma tFun_zero (z : ℝ) : tFun z 0 = 0 := by simp [tFun]

lemma tFun_one (z : ℝ) : tFun z 1 = 1 := by simp [tFun]

/-- Change of variables in the integral defining `P`. -/
lemma P_sub (hz : 0 < z) :
    OMA.S_mo_165461.P n N T z =
      z ^ (N + 1 - T) * ∫ u in (0 : ℝ)..1,
        HFun n N T z (tFun z u) * (z / (z + (1 - z) * u) ^ 2) := by
  have hQpos : ∀ u ∈ Set.uIcc (0 : ℝ) 1, 0 < z + (1 - z) * u := by
    intro u hu
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
    have hu0 := hu.1
    have hu1 := hu.2
    have h1 : 0 ≤ z * (1 - u) := mul_nonneg hz.le (sub_nonneg.mpr hu1)
    have hQ : z + (1 - z) * u = u + z * (1 - u) := by ring
    rw [hQ]
    rcases eq_or_lt_of_le hu0 with h | h
    · rw [← h]
      simpa using hz
    · exact add_pos_of_pos_of_nonneg h h1
  have htcont : ContinuousOn (tFun z) (Set.uIcc (0 : ℝ) 1) := by
    apply ContinuousOn.div continuousOn_id
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    intro u hu
    exact ne_of_gt (hQpos u hu)
  have hderiv : ∀ u ∈ Set.Ioo (min (0 : ℝ) 1) (max 0 1),
      HasDerivAt (tFun z) (z / (z + (1 - z) * u) ^ 2) u := by
    intro u hu
    simp only [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1),
      max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)] at hu
    have hune : z + (1 - z) * u ≠ 0 := by
      apply ne_of_gt
      apply hQpos u
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    have hQ : HasDerivAt (fun u => z + (1 - z) * u) (1 - z) u := by
      simpa using ((hasDerivAt_id u).const_mul (1 - z)).const_add z
    have h := (hasDerivAt_id u).div hQ hune
    unfold tFun
    apply h.congr_deriv
    congr 1
    dsimp
    ring
  have hnonneg : ∀ u ∈ Set.Ioo (min (0 : ℝ) 1) (max 0 1),
      0 ≤ z / (z + (1 - z) * u) ^ 2 := by
    intro u hu
    exact div_nonneg hz.le (sq_nonneg _)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (f := tFun z) (f' := fun u => z / (z + (1 - z) * u) ^ 2)
    (g := HFun n N T z) htcont hderiv hnonneg
  rw [tFun_zero, tFun_one] at hsub
  unfold OMA.S_mo_165461.P
  change z ^ (N + 1 - T) * (∫ t in (0 : ℝ)..1, HFun n N T z t) =
    z ^ (N + 1 - T) * ∫ u in (0 : ℝ)..1,
      HFun n N T z (tFun z u) * (z / (z + (1 - z) * u) ^ 2)
  congr 1
  simpa [Function.comp_apply] using hsub.symm

/-- Pointwise simplification after the substitution. -/
lemma H_comp (hN : N = n.choose 2) (hn : 3 ≤ n) (hnN : n ≤ N) (hz : 0 < z) (u : ℝ) (hQ : z + (1 - z) * u ≠ 0) :
    HFun n N T z (tFun z u) * (z / (z + (1 - z) * u) ^ 2) =
      (z ^ (n - 1) / z ^ (N + 1)) *
        ((1 - u) ^ (n - 2) * (2 * u + z * (1 - u)) ^ (n - 2) *
          (u + z * (1 - u)) ^ (N + 3 - 2 * n) * OMA.S_mo_165461.F N T u) := by
  set Q := u + z * (1 - u) with hQdef
  set R := 2 * u + z * (1 - u) with hRdef
  have hQeq : z + (1 - z) * u = Q := by rw [hQdef]; ring
  have hQ' : Q ≠ 0 := by rwa [hQeq] at hQ
  have hQexp : u + z * (1 - u) ≠ 0 := by
    have := hQ'
    rwa [hQdef] at this
  have hD : 1 - (1 - z) * (u / Q) = z / Q := by
    rw [hQdef] at ⊢
    field_simp [hQexp]
    ring
  have ht2 : 1 - (u / Q) ^ 2 = z * (1 - u) * R / Q ^ 2 := by
    rw [hQdef, hRdef] at ⊢
    field_simp [hQexp]
    ring
  have hFarg : u / Q * z / (z / Q) = u := by
    field_simp [hQ', ne_of_gt hz]
  unfold HFun tFun
  rw [hQeq, ht2, hD, hFarg]
  have ha : 2 * n ≤ N + 3 := two_mul_le hN hn
  have hexp : (N + 3 - 2 * n) + 2 * (n - 2) + 2 = N + 1 := by omega
  have hQpow : Q ^ (N + 1) =
      Q ^ (N + 3 - 2 * n) * (Q ^ 2) ^ (n - 2) * Q ^ 2 := by
    rw [← pow_mul, ← pow_add, ← pow_add, hexp]
  rw [div_pow, div_pow, mul_pow, hQpow]
  field_simp [hQ', ne_of_gt hz]
  rw [mul_pow]
  have hsub : n - 2 + 1 = n - 1 := by omega
  have hzn : z * z ^ (n - 2) = z ^ (n - 1) := by
    rw [mul_comm, ← pow_succ, hsub]
  rw [← hzn]
  ring

/-- The denominator in the substitution is nonzero on `[0, 1]`. -/
lemma Q_ne_zero (hz : 0 < z) (u : ℝ) (hu : u ∈ Set.uIcc (0 : ℝ) 1) :
    z + (1 - z) * u ≠ 0 := by
  rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
  have hu0 := hu.1
  have hu1 := hu.2
  have h1 : 0 ≤ z * (1 - u) := mul_nonneg hz.le (sub_nonneg.mpr hu1)
  have hQ : z + (1 - z) * u = u + z * (1 - u) := by ring
  rw [hQ]
  apply ne_of_gt
  rcases eq_or_lt_of_le hu0 with h | h
  · rw [← h]
    simpa using hz
  · exact add_pos_of_pos_of_nonneg h h1

/-- The outer power of `z` coming from the substitution. -/
lemma outer_factor (hTN : T ≤ N) (hnT : n ≤ T) (hn1 : 1 ≤ n) {z : ℝ} (hz : 0 < z) :
    z ^ (N + 1 - T) * (z ^ (n - 1) / z ^ (N + 1)) = 1 / z ^ (T - n + 1) := by
  have hzne : z ≠ 0 := ne_of_gt hz
  have hexp : (N + 1 - T) + (n - 1) + (T - n + 1) = N + 1 := by omega
  have hpow : z ^ (N + 1 - T) * z ^ (n - 1) * z ^ (T - n + 1) = z ^ (N + 1) := by
    rw [← pow_add, ← pow_add, hexp]
  have hC : z ^ (T - n + 1) ≠ 0 := pow_ne_zero _ hzne
  have hD : z ^ (N + 1) ≠ 0 := pow_ne_zero _ hzne
  apply (eq_div_iff hC).2
  calc
    z ^ (N + 1 - T) * (z ^ (n - 1) / z ^ (N + 1)) * z ^ (T - n + 1) =
        (z ^ (N + 1 - T) * z ^ (n - 1) * z ^ (T - n + 1)) / z ^ (N + 1) := by ring
    _ = z ^ (N + 1) / z ^ (N + 1) := by rw [hpow]
    _ = 1 := div_self hD

/-- The exact transformed form of `P`. -/
lemma P_eq (hN : N = n.choose 2) (hn : 3 ≤ n) (hnN : n ≤ N)
    (hTN : T ≤ N) (hnT : n ≤ T) (hz : 0 < z) :
    OMA.S_mo_165461.P n N T z =
      (1 / z ^ (T - n + 1)) * ∫ u in (0 : ℝ)..1,
        (1 - u) ^ (n - 2) * (2 * u + z * (1 - u)) ^ (n - 2) *
          (u + z * (1 - u)) ^ (N + 3 - 2 * n) * OMA.S_mo_165461.F N T u := by
  rw [P_sub hz]
  have hint : (∫ u in (0 : ℝ)..1, HFun n N T z (tFun z u) * (z / (z + (1 - z) * u) ^ 2)) =
      ∫ u in (0 : ℝ)..1, (z ^ (n - 1) / z ^ (N + 1)) *
        ((1 - u) ^ (n - 2) * (2 * u + z * (1 - u)) ^ (n - 2) *
          (u + z * (1 - u)) ^ (N + 3 - 2 * n) * OMA.S_mo_165461.F N T u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    exact H_comp hN hn hnN hz u (Q_ne_zero hz u hu)
  rw [hint, intervalIntegral.integral_const_mul, ← mul_assoc]
  rw [outer_factor hTN hnT (by omega) hz]

/-- The factored form of `P`: the constant term plus higher-order terms. -/
lemma P_factored (hN : N = n.choose 2) (hn : 3 ≤ n) (hnN : n ≤ N)
    (hTN : T ≤ N) (hnT : n ≤ T) (hT1 : 1 ≤ T) (hT2 : 2 ≤ T) {z : ℝ} (hz : 0 < z) :
    OMA.S_mo_165461.P n N T z =
      (Bpoly n N).coeff (T + 1 - n) * Jterm N T n (T + 1 - n) +
        ∑ j ∈ Finset.Ico (T + 2 - n) (N + 2 - n),
          (Bpoly n N).coeff j * z ^ (j - (T + 1 - n)) * Jterm N T n j := by
  have hm : T - n + 1 = T + 1 - n := by omega
  rw [P_eq hN hn hnN hTN hnT hz, hm,
    I_eq_zpow_mul hN hn hnN hTN hnT hT1 hT2 z]
  have hzne : z ^ (T + 1 - n) ≠ 0 := pow_ne_zero _ (ne_of_gt hz)
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hzne, one_mul]

/-- The principal moment is exactly the integral appearing in the claim. -/
lemma Jterm_main (hn : 3 ≤ n) (hTN : T ≤ N) (hnT : n ≤ T) :
    Jterm N T n (T + 1 - n) =
      ∫ u in (0 : ℝ)..1, u ^ (N - T) * (1 - u) ^ (T - 1) * OMA.S_mo_165461.F N T u := by
  unfold Jterm
  have h1 : N + 1 - n - (T + 1 - n) = N - T := by omega
  have h2 : n - 2 + (T + 1 - n) = T - 1 := by omega
  apply intervalIntegral.integral_congr
  intro u hu
  rw [h1, h2]

/-- The higher-order part tends to zero as `z` tends to zero from the right. -/
lemma tendsto_higher (hnT : n ≤ T) :
    Filter.Tendsto (fun z : ℝ =>
        ∑ j ∈ Finset.Ico (T + 2 - n) (N + 2 - n),
          (Bpoly n N).coeff j * z ^ (j - (T + 1 - n)) * Jterm N T n j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hterm : ∀ j ∈ Finset.Ico (T + 2 - n) (N + 2 - n),
      Filter.Tendsto (fun z : ℝ =>
        (Bpoly n N).coeff j * z ^ (j - (T + 1 - n)) * Jterm N T n j)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro j hj
    have hpos : 0 < j - (T + 1 - n) := by
      have := (Finset.mem_Ico.mp hj).1
      omega
    have hp0 : Filter.Tendsto (fun z : ℝ => z ^ (j - (T + 1 - n)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ (j - (T + 1 - n)))) :=
      ((continuous_pow (j - (T + 1 - n))).tendsto 0).mono_left nhdsWithin_le_nhds
    have hp : Filter.Tendsto (fun z : ℝ => z ^ (j - (T + 1 - n)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      rwa [zero_pow (ne_of_gt hpos)] at hp0
    have hc := (hp.const_mul ((Bpoly n N).coeff j)).mul_const (Jterm N T n j)
    simpa using hc
  have hsum := tendsto_finsetSum (Finset.Ico (T + 2 - n) (N + 2 - n))
    (f := fun j z => (Bpoly n N).coeff j * z ^ (j - (T + 1 - n)) * Jterm N T n j)
    (a := fun _ => (0 : ℝ)) hterm
  simpa using hsum

end Helpers

/-- The limit of the hypergeometric integral is the stated coefficient times the stated moment. -/
theorem claim_holds : OMA.S_mo_165461.Claim := by
  intro n N T hN hn hnT hTN
  have hnN : n ≤ N := le_trans hnT hTN
  have hT1 : 1 ≤ T := by omega
  have hT2 : 2 ≤ T := by omega
  have hH := tendsto_higher (N := N) (T := T) (n := n) hnT
  have hconst : Filter.Tendsto
      (fun _ : ℝ => (Bpoly n N).coeff (T + 1 - n) * Jterm N T n (T + 1 - n))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Bpoly n N).coeff (T + 1 - n) * Jterm N T n (T + 1 - n))) :=
    tendsto_const_nhds
  have hsum := hconst.add hH
  have hev : (fun z : ℝ =>
        (Bpoly n N).coeff (T + 1 - n) * Jterm N T n (T + 1 - n) +
          ∑ j ∈ Finset.Ico (T + 2 - n) (N + 2 - n),
            (Bpoly n N).coeff j * z ^ (j - (T + 1 - n)) * Jterm N T n j) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)] OMA.S_mo_165461.P n N T := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (P_factored hN hn hnN hTN hnT hT1 hT2 hz).symm
  have hP := hsum.congr' hev
  have hJ := Jterm_main (N := N) (T := T) (n := n) hn hTN hnT
  have hL : (Bpoly n N).coeff (T + 1 - n) * Jterm N T n (T + 1 - n) + 0 =
      (((1 + Polynomial.X : Polynomial ℝ) ^ (N + 3 - 2 * n)) *
          (2 + Polynomial.X) ^ (n - 2)).coeff (T + 1 - n) *
        (∫ (u : ℝ) in 0..1, u ^ (N - T) * (1 - u) ^ (T - 1) *
          OMA.S_mo_165461.F N T u) := by
    rw [add_zero, hJ]
    rfl
  rwa [hL] at hP

end Task

theorem OMA.solution : type_of% @OMA.S_mo_165461.main := Task.claim_holds
