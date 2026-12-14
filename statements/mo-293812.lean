import Mathlib

/-!
# Which part of Weil's conjecture fails for a nice singular variety

Source: https://mathoverflow.net/questions/293812
Credit: @pankajarm

What is stated: a counterexample for question 2 (the usual functional equation). Take the
projective nodal cubic X : y^2 z = x^3 + x^2 z over Z; its only singularity is the Z-valued double
point (0:0:1), and it keeps exactly this one node mod every odd prime p. Part 1 of the Lean
statement: for every finite field F of characteristic not 2, the nonzero solutions (x,y,z) in F^3
number q(q-1), q = card F, i.e. X has exactly q points over F (the node counted once). Applied to
F = F_(p^n) this gives N_n = p^n for all n, so Z(X,T) = exp(sum N_n T^n / n) = 1/(1 - qT) with q = p.
Part 2: this function does not satisfy any relation Z(1/(qT)) = c T^chi Z(T) (c real, chi an
integer), on the reals with T not 0, 1, 1/q; the usual functional equation of a curve is the case
c = plus or minus q^(chi/2), so it fails.
Reading choices: points counted without multiplicity (as in the question's first bullet, the
double point is counted once); characteristic 2 is excluded since the curve is not of the asked type
there; the zeta function is the usual exp of the point-count generating series.
Asks left out: whether rationality holds in general, a cohomological formula, the Riemann
hypothesis part, and the multiplicity convention question.
How it is settled: proved; the count by an explicit bijection with F x F^* via the
parametrisation t -> (t^2-1, t^3-t, 1), the failure by evaluating at T = 2 and T = -2.
-/

namespace OMA.S_mo_293812

theorem main : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
    (Finset.univ.filter (fun v : F × F × F =>
        v ≠ (0, 0, 0) ∧ v.2.1 ^ 2 * v.2.2 = v.1 ^ 3 + v.1 ^ 2 * v.2.2)).card =
      Fintype.card F * (Fintype.card F - 1) ∧
    ¬ ∃ (c : ℝ) (χ : ℤ), ∀ T : ℝ, T ≠ 0 → T ≠ 1 → (Fintype.card F : ℝ) * T ≠ 1 →
      1 / (1 - (Fintype.card F : ℝ) * (1 / ((Fintype.card F : ℝ) * T))) =
        c * T ^ χ * (1 / (1 - (Fintype.card F : ℝ) * T)) := by sorry

end OMA.S_mo_293812
