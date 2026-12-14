import OMAStatements.S_mo_93733

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_93733.main := by
  constructor
  · intro ⟨x, y⟩
    constructor
    · intro h
      have h2 := h (Units.mk0 (2 : ℚ) (by norm_num))
      have h1 : (2 : ℚ) * x = x := by
        simpa using congrArg Prod.fst h2
      have h2' : (2 : ℚ)⁻¹ * y = y := by
        simpa using congrArg Prod.snd h2
      ext
      · linarith
      · linarith
    · intro h t
      rw [h]
      simp
  · refine ⟨fun n => (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ^ n, ?_, ?_⟩
    · rw [linearIndependent_iff']
      intro s g hsum i hi
      have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single 0 i + Finsupp.single 1 i)) hsum
      rw [coeff_sum, coeff_zero] at hcoeff
      have hterm : ∀ j ∈ s,
          MvPolynomial.coeff (Finsupp.single 0 i + Finsupp.single 1 i)
            (g j • (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ^ j) =
          if j = i then g j else 0 := by
        intro j _
        rw [coeff_smul, smul_eq_mul]
        have hpow : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ^ j =
            monomial (Finsupp.single 0 j + Finsupp.single 1 j) 1 := by
          rw [mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
        rw [hpow, coeff_monomial]
        by_cases hji : j = i
        · subst hji; simp
        · have hne : Finsupp.single (0 : Fin 2) j + Finsupp.single 1 j ≠
              Finsupp.single 0 i + Finsupp.single 1 i := by
            intro heq
            have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
            simp at h0
            exact hji h0
          simp [hne, hji]
      rw [Finset.sum_congr rfl hterm] at hcoeff
      simpa [hi] using hcoeff
    · intro n t
      rw [map_pow, map_mul, aeval_X, aeval_X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hmul : (C (t : ℚ) * X (0 : Fin 2)) * (C (t⁻¹ : ℚ) * X (1 : Fin 2)) =
          (X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) := by
        calc
          (C (t : ℚ) * X (0 : Fin 2)) * (C (t⁻¹ : ℚ) * X (1 : Fin 2))
              = (C (t : ℚ) * C (t⁻¹ : ℚ)) * (X (0 : Fin 2) * X (1 : Fin 2)) := by ring
          _ = C ((t : ℚ) * (t⁻¹ : ℚ)) * (X (0 : Fin 2) * X (1 : Fin 2)) := by rw [← map_mul]
          _ = C 1 * (X (0 : Fin 2) * X (1 : Fin 2)) := by simp
          _ = X (0 : Fin 2) * X (1 : Fin 2) := by simp
      rw [hmul]
