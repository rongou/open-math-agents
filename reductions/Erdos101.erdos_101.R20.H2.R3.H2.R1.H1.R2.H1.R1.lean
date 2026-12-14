import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R2

namespace OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R2_H1_R1

/-- Localize by rational intervals, encode strict inequalities by square
witnesses, and combine all equations by summing their squares. -/
def H1 : Prop :=
  ∀ (n : ℕ) (P : Finset (MvPolynomial (Fin n) ℚ)) (a : Fin n → ℝ)
    (ε : ℝ), 0 < ε → ∃ (m : ℕ) (q : MvPolynomial (Fin m) ℚ)
      (j : Fin n → Fin m),
      (∃ u : Fin m → ℝ, MvPolynomial.aeval u q = 0) ∧
      ∀ u : Fin m → ℝ, MvPolynomial.aeval u q = 0 →
        (∀ i, |u (j i) - a i| < ε) ∧
        ∀ p ∈ P, SignType.sign (MvPolynomial.aeval (u ∘ j) p) =
          SignType.sign (MvPolynomial.aeval a p)

/-- Real feasibility of a rational hypersurface transfers to the real
algebraic numbers. -/
def H2 : Prop :=
  ∀ (m : ℕ) (q : MvPolynomial (Fin m) ℚ),
    (∃ u : Fin m → ℝ, MvPolynomial.aeval u q = 0) →
    ∃ v : Fin m → ℝ, (∀ i, IsAlgebraic ℚ (v i)) ∧ MvPolynomial.aeval v q = 0

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R2.H1 := by
  intro encode transfer n P a ε hε
  obtain ⟨m, q, j, feasible, project⟩ := encode n P a ε hε
  obtain ⟨v, alg, hv⟩ := transfer m q feasible
  obtain ⟨near, signs⟩ := project v hv
  exact ⟨v ∘ j, fun i => alg (j i), near, signs⟩

end OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R2_H1_R1
