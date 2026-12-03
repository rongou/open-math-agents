import Mathlib

/-!
# Bounding expected value of maximum of dot product with random chirp

Source: https://mathoverflow.net/questions/181220
Credit: @bufoproover

Let n and N be positive integers, with N the Fourier grid size and n < N/2
using real division. Fix a deterministic vector x ∈ ℂ^n of Euclidean norm 1,
then draw γ uniformly on [0,1]. For each k from 1 through n, form the sum over
a from 1 through n of
`exp(-2πi ((a-1)(k-1)/N + γ(a-1)^2)) x_a`.
Take the maximum of the squared moduli of these sums before taking the
expectation over γ. A bound for each fixed k is not the bound being asked for.

The remaining question is whether this expectation is at most
`C * (1 + log n)` for a single positive constant C independent of n, N, and x.
The logarithm is natural, and the added 1 keeps the bound nonzero at n = 1.
The Lean indices are zero-based, so their values represent a-1 and k-1.
The expectation is the Lebesgue interval integral from 0 to 1.
-/

namespace OMA.S_mo_181220

open MeasureTheory

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n N : ℕ) (hn : 0 < n), (n : ℝ) < (N : ℝ) / 2 →
        ∀ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 →
          (∫ γ in (0 : ℝ)..1,
            (Finset.univ : Finset (Fin n)).sup'
              (by exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
              (fun k =>
                Complex.normSq
                  (Finset.univ.sum fun a : Fin n =>
                    Complex.exp
                      (-2 * (Real.pi : ℂ) * Complex.I *
                        Complex.ofReal
                          ((a.val : ℝ) * (k.val : ℝ) / (N : ℝ) +
                            γ * (a.val : ℝ) ^ 2)) * x a))) ≤
            C * (1 + Real.log (n : ℝ)) := by
  sorry

end OMA.S_mo_181220
