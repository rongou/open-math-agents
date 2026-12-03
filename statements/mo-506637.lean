import Mathlib

/-!
# A Bernstein-type inequality for the second derivative of harmonic polynomials on the ball

Source: https://mathoverflow.net/questions/506637
Credit: @i-kacba

The optimal order is linear in the degree, for any pure or mixed second
coordinate derivative. The upper bound holds for every normalized polynomial,
and the lower bound is witnessed by a normalized polynomial for each degree
and derivative.
-/

namespace OMA.S_mo_506637

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Poly := MvPolynomial (Fin 3) ℝ

/-- Formal partial derivatives of a real polynomial agree with the corresponding
coordinate derivatives of its evaluation on Euclidean space. Thus vanishing
of this polynomial is equivalent to harmonicity on all of `ℝ³`. -/
def polynomialLaplacian (P : Poly) : Poly :=
  ∑ k : Fin 3, MvPolynomial.pderiv k (MvPolynomial.pderiv k P)

def unitBallSup (P : Poly) : ℝ :=
  sSup ((fun x : E => |MvPolynomial.eval (fun k => x k) P|) '' {x : E | ‖x‖ ≤ 1})

def Admissible (n : ℕ) (P : Poly) : Prop :=
  P.totalDegree = n ∧ polynomialLaplacian P = 0 ∧ unitBallSup P = 1

def weightedSecond (P : Poly) (i j : Fin 3) (x : E) : ℝ :=
  (1 - ‖x‖ ^ 2) * |MvPolynomial.eval (fun k => x k)
    (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))|

theorem main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ i j : Fin 3,
      (∀ (P : Poly), Admissible n P → ∀ x : E, ‖x‖ ≤ 1 →
        weightedSecond P i j x ≤ C * (n : ℝ)) ∧
      ∃ (P : Poly) (x : E), Admissible n P ∧ ‖x‖ ≤ 1 ∧
        c * (n : ℝ) ≤ weightedSecond P i j x := by
  sorry

end

end OMA.S_mo_506637

