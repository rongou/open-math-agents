import OMAStatements.S_oeis_a159825

-- Reduction oeis-a159825.R1 of A159825: Continued fraction for e^e^e A073227.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A159825: the continued fraction of `e^(e^e)` is infinite and aperiodic

The source records the conjecture that the continued fraction of `e^(e^e)` (A073227) is
infinite and aperiodic.  The two halves are separated here along the classical line:

* `H1` (open algebraic-independence input, stronger than irrationality): `e^(e^e)` is
  transcendental over `ℚ`.  It implies `H1.irrational`, hence that the continued fraction
  does not terminate.  Even irrationality of `e^(e^e)` is not available in Mathlib.
* `H2` (Lagrange's theorem, missing from Mathlib): for a transcendental real `x`, the regular
  continued fraction is not eventually periodic.  Lagrange proved that an irrational real has
  an eventually periodic continued fraction if and only if it is a quadratic irrational; a
  transcendental real is not quadratic over `ℚ`, so its partial denominators are aperiodic.

`main` derives the two conjuncts of the target: non-termination from `H1` through
`GenContFract.terminates_iff_rat`, and aperiodicity from `H2` applied to `H1`.
-/

namespace OMA.R_oeis_a159825_R1

open OMA.S_oeis_a159825 (cf)

/-- `e^(e^e)` is transcendental over `ℚ`.  This is open (it would follow from Schanuel's
conjecture); already the irrationality of `e^(e^e)` is open. -/
def H1 : Prop := Transcendental ℚ (Real.exp (Real.exp (Real.exp 1)))

/-- Lagrange's theorem in the form needed here: a transcendental real has no eventually
periodic regular continued fraction.  (Lagrange: eventually periodic iff quadratic
irrational; a transcendental real is not quadratic over `ℚ`.) -/
def H2 : Prop :=
  ∀ x : ℝ, Transcendental ℚ x →
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n →
      (GenContFract.of x).partDens.get? (n + p) = (GenContFract.of x).partDens.get? n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a159825.main := by
  intro h1 h2
  have hcf : cf = GenContFract.of (Real.exp (Real.exp (Real.exp 1))) := rfl
  refine ⟨?_, ?_⟩
  · rw [hcf, GenContFract.terminates_iff_rat]
    rintro ⟨q, hq⟩
    exact h1.irrational ⟨q, hq.symm⟩
  · simpa only [hcf] using h2 (Real.exp (Real.exp (Real.exp 1))) h1

end OMA.R_oeis_a159825_R1
