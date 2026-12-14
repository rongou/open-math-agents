import FormalConjectures.Wikipedia.Transcendental

-- Reduction Transcendental.rlog_rlog_two_transcendental.R1 of Open questions on transcendence of numbers — rlog rlog two transcendental
-- Credit: @green-notes
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Double-Exponential Irrationality and Degree >= 2 Decomposition (`Transcendental.rlog_rlog_two_transcendental`)

Splits `Transcendental ℚ ((2 : ℝ).log.log)` into the iterated exponential identity plus
`ℚ[X]`-to-`ℤ[X]` bridge, the irrationality core in pure double-exponential form
(`exp (exp q) ≠ 2`), and the degree `≥ 2` integer-polynomial non-vanishing core:
- `H1` (provable): `Real.exp (Real.exp (Real.log (Real.log 2))) = 2`, and any non-rational real
  number annihilated by no nonzero `P : Polynomial ℤ` of degree `≥ 2` is transcendental over `ℚ`.
- `H2` (open irrationality core): for every `q : ℚ`, `Real.exp (Real.exp (q : ℝ)) ≠ 2`.
- `H3` (equivalent open degree `≥ 2` core): no nonzero integer polynomial of degree `≥ 2`
  vanishes at `Real.log (Real.log 2)`.
-/

namespace OMA.R_Transcendental_rlog_rlog_two_transcendental_R1

def H1 : Prop :=
  Real.exp (Real.exp (Real.log (Real.log 2))) = (2 : ℝ) ∧
    ∀ (x : ℝ), (∀ (q : ℚ), (q : ℝ) ≠ x) →
      (∀ (P : Polynomial ℤ), P ≠ 0 → 2 ≤ P.natDegree → Polynomial.aeval x P ≠ 0) →
      Transcendental ℚ x

def H2 : Prop :=
  ∀ (q : ℚ), Real.exp (Real.exp (q : ℝ)) ≠ (2 : ℝ)

def H3 : Prop :=
  ∀ (P : Polynomial ℤ), P ≠ 0 → 2 ≤ P.natDegree →
    Polynomial.aeval (Real.log (Real.log 2)) P ≠ 0

theorem main : H1 → H2 → H3 → type_of% @Transcendental.rlog_rlog_two_transcendental := by
  rintro ⟨hexp, hbridge⟩ hrat hdeg
  change Transcendental ℚ (Real.log (Real.log 2))
  refine hbridge _ ?_ hdeg
  intro q hq
  exact hrat q (by rw [hq, hexp])

end OMA.R_Transcendental_rlog_rlog_two_transcendental_R1
