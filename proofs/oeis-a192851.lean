import OMAStatements.S_oeis_a192851

open OMA.S_oeis_a192851

private def b : Fin 6 → ℤ := ![6, 6, 36, 36, 216, 216]
private def a : Fin 6 → ℤ := ![-1, 1, -1, 1, -1, 1]

theorem OMA.solution : type_of% @OMA.S_oeis_a192851.main := by
  intro dickson
  have d : ∀ i, 0 < b i := by
    intro i
    fin_cases i <;> norm_num [b]
  have c : ∀ p : ℕ, p.Prime →
      ∃ n : ℤ, ∀ i, ¬ (p : ℤ) ∣ b i * n + a i := by
    intro p hp
    have e : ¬ (p : ℤ) ∣ (1 : ℤ) := by
      intro h
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h)
    refine ⟨0, ?_⟩
    intro i
    simp only [mul_zero, zero_add]
    fin_cases i <;> simpa [a] using e
  refine (dickson 6 b a d c).mono ?_
  intro n hn
  change 0 < n ∧ (∀ i : Fin 6, PositivePrime (b i * n + a i)) at hn
  obtain ⟨hnPos, hnPrime⟩ := hn
  exact ⟨hnPos, hnPrime 0, hnPrime 1, hnPrime 2, hnPrime 3, hnPrime 4, hnPrime 5⟩
