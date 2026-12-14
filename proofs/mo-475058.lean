import OMAStatements.S_mo_475058

/-! Counterexample to the positive-quadrant extension of Iwaniec's theorem.
Credit: @brentglasgow. Builds on the desk's checked counterexample note.
The irreducibility check uses Mathlib's polynomial irreducibility predicate.
-/
-- uses note #549080

open OMA.S_mo_475058

private def counterexampleQuadratic : BinaryQuadratic := ⟨0, -1, 0, 0, 0, 1⟩

private lemma counterexample_eval (x y : ℤ) :
    counterexampleQuadratic.eval x y = 1 - x * y := by
  simp [counterexampleQuadratic, BinaryQuadratic.eval]; ring

private lemma counterexample_has_hypotheses : counterexampleQuadratic.iwaniecCaseOne := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [BinaryQuadratic.degreeTwo, counterexampleQuadratic]
  · intro d _ _ _ _ _ hd
    exact Nat.dvd_one.mp (by simpa [counterexampleQuadratic] using hd)
  · change Irreducible counterexampleQuadratic.polynomial
    have hp : counterexampleQuadratic.polynomial =
        Polynomial.C (-(Polynomial.X : Polynomial ℚ)) * Polynomial.X +
          Polynomial.C (1 : Polynomial ℚ) := by
      simp [BinaryQuadratic.polynomial, counterexampleQuadratic]
    rw [hp]
    exact Polynomial.irreducible_C_mul_X_add_C (by simp) isRelPrime_one_right
  · intro bound
    refine ⟨1, -2 * (bound : ℤ) - 2, ?_, ⟨(bound : ℤ) + 1, ?_⟩⟩
    · simp only [counterexample_eval]
      omega
    · simp only [counterexample_eval]
      omega
  · intro u v hu hv _
    simp [counterexampleQuadratic] at hu hv
    exact ⟨hv, hu⟩
  · exact Or.inr ⟨1, by decide⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475058.main) := by
  intro h
  obtain ⟨p, _, hprime, x, y, hx, hy, hval⟩ :=
    h counterexampleQuadratic counterexample_has_hypotheses 0
  have hmul : 0 ≤ x * y := mul_nonneg hx.le hy.le
  have := hprime.two_le
  rw [counterexample_eval] at hval
  omega