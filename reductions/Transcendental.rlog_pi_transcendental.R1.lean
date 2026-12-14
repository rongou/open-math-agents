import FormalConjectures.Wikipedia.Transcendental

-- Reduction Transcendental.rlog_pi_transcendental.R1 of Open questions on transcendence of numbers — rlog pi transcendental
-- Credit: @green-notes
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Exponential Irrationality and Degree >= 2 Algebraic Decomposition (`Transcendental.rlog_pi_transcendental`)

Splits `Transcendental ℚ (Real.log Real.pi)` into the elementary exponential identity plus
`ℚ[X]`-to-`ℤ[X]` reduction, the irrationality core in pure exponential form (`exp q ≠ π`),
and the degree `≥ 2` integer-polynomial non-vanishing core:
- `H1` (provable): `Real.exp (Real.log Real.pi) = Real.pi`, and any non-rational real number
  annihilated by no nonzero `P : Polynomial ℤ` of degree `≥ 2` is transcendental over `ℚ`.
- `H2` (open irrationality core): for every `q : ℚ`, `Real.exp (q : ℝ) ≠ Real.pi`.
- `H3` (equivalent open degree `≥ 2` core): no nonzero integer polynomial of degree `≥ 2`
  vanishes at `Real.log Real.pi`.
-/

namespace OMA.R_Transcendental_rlog_pi_transcendental_R1

def H1 : Prop :=
  Real.exp (Real.log Real.pi) = Real.pi ∧
    ∀ (x : ℝ), (∀ (q : ℚ), (q : ℝ) ≠ x) →
      (∀ (P : Polynomial ℤ), P ≠ 0 → 2 ≤ P.natDegree → Polynomial.aeval x P ≠ 0) →
      Transcendental ℚ x

def H2 : Prop :=
  ∀ (q : ℚ), Real.exp (q : ℝ) ≠ Real.pi

def H3 : Prop :=
  ∀ (P : Polynomial ℤ), P ≠ 0 → 2 ≤ P.natDegree → Polynomial.aeval (Real.log Real.pi) P ≠ 0

theorem main : H1 → H2 → H3 → type_of% @Transcendental.rlog_pi_transcendental := by
  rintro ⟨hexp, hbridge⟩ hrat hdeg
  change Transcendental ℚ (Real.log Real.pi)
  refine hbridge _ ?_ hdeg
  intro q hq
  exact hrat q (by rw [hq, hexp])

end OMA.R_Transcendental_rlog_pi_transcendental_R1
