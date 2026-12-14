import OMAStatements.S_mo_388583

private lemma gamma_add_nat_eq (z : ℂ) (hz : ∀ k : ℕ, z ≠ -(k : ℂ)) (m : ℕ) :
    Complex.Gamma (z + (m : ℂ)) = (∏ k ∈ Finset.range m, (z + (k : ℂ))) * Complex.Gamma z := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one]
    · rw [ih, Finset.prod_range_succ]
      ring
    · intro h
      have h' : z = -(m : ℂ) := eq_neg_of_add_eq_zero_left h
      exact hz m h'

theorem OMA.solution : type_of% @OMA.S_mo_388583.main := by
  intro a b c γ m h1 h2
  have hhalf : (2 * (m : ℂ)) / 2 = (m : ℂ) := by ring
  rw [hhalf]
  have hz1 : 1 + Complex.I * c / a + (m : ℂ) - γ = (1 + Complex.I * c / a - γ) + (m : ℂ) := by
    ring
  have hz2 : 1 - Complex.I * c / a + (m : ℂ) - γ = (1 - Complex.I * c / a - γ) + (m : ℂ) := by
    ring
  rw [hz1, hz2, gamma_add_nat_eq _ h1 m, gamma_add_nat_eq _ h2 m]
  have hg1 : Complex.Gamma (1 + Complex.I * c / a - γ) ≠ 0 := Complex.Gamma_ne_zero h1
  have hg2 : Complex.Gamma (1 - Complex.I * c / a - γ) ≠ 0 := Complex.Gamma_ne_zero h2
  have hratio :
      (Complex.Gamma (1 - Complex.I * c / a - γ) *
        ((∏ k ∈ Finset.range m, (1 + Complex.I * c / a - γ + (k : ℂ))) *
          Complex.Gamma (1 + Complex.I * c / a - γ))) /
      (Complex.Gamma (1 + Complex.I * c / a - γ) *
        ((∏ k ∈ Finset.range m, (1 - Complex.I * c / a - γ + (k : ℂ))) *
          Complex.Gamma (1 - Complex.I * c / a - γ))) =
      (∏ k ∈ Finset.range m, (1 + Complex.I * c / a - γ + (k : ℂ))) /
        (∏ k ∈ Finset.range m, (1 - Complex.I * c / a - γ + (k : ℂ))) := by
    have hnum :
        Complex.Gamma (1 - Complex.I * c / a - γ) *
          ((∏ k ∈ Finset.range m, (1 + Complex.I * c / a - γ + (k : ℂ))) *
            Complex.Gamma (1 + Complex.I * c / a - γ)) =
        (∏ k ∈ Finset.range m, (1 + Complex.I * c / a - γ + (k : ℂ))) *
          (Complex.Gamma (1 + Complex.I * c / a - γ) * Complex.Gamma (1 - Complex.I * c / a - γ)) := by
      ring
    have hden :
        Complex.Gamma (1 + Complex.I * c / a - γ) *
          ((∏ k ∈ Finset.range m, (1 - Complex.I * c / a - γ + (k : ℂ))) *
            Complex.Gamma (1 - Complex.I * c / a - γ)) =
        (∏ k ∈ Finset.range m, (1 - Complex.I * c / a - γ + (k : ℂ))) *
          (Complex.Gamma (1 + Complex.I * c / a - γ) * Complex.Gamma (1 - Complex.I * c / a - γ)) := by
      ring
    rw [hnum, hden, mul_div_mul_right _ _ (mul_ne_zero hg1 hg2)]
  rw [hratio]
