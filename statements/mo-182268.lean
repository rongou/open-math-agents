import Mathlib

namespace OMA.S_mo_182268

/-- An instance of the usual simultaneous approximation problem, with all
rational inputs written over a common positive denominator `Q`. -/
def usual {d : ℕ} (a : Fin d → ℤ) (Q N K : ℤ) : Prop :=
  ∃ w : ℤ, 1 ≤ w ∧ w ≤ N ∧ ∀ i, ∃ n : ℤ, |w * a i - Q * n| < K

/-- An instance of the modified problem in the question. Clearing the
positive denominators `Q` and `w` gives the integer inequality below. -/
def weak {d : ℕ} (a : Fin d → ℤ) (Q N K : ℤ) : Prop :=
  ∃ w : ℤ, 1 ≤ w ∧ w ≤ N ∧ ∀ i, ∃ n : ℤ, |w * a i - Q * n| < w * K

/-- Title: Is simultaneous diophantine approximation (in a weaker sense) NP hard?
Source: https://mathoverflow.net/questions/182268

An explicit many-one reduction from the usual simultaneous approximation
problem (in the nontrivial range of tolerances) to the modified problem.
The map uses only a fixed number of binary integer operations per coordinate.
-/
theorem main : ∀ (d : ℕ) (a : Fin d → ℤ) (Q N K : ℤ),
    0 < Q → 0 ≤ N → 0 < K → 2 * K ≤ Q →
    let M := (N + 1) * Q
    let T := 2 * K - 1
    usual a Q N K ↔
      weak (Fin.cons (2 * Q - T) (fun i => 2 * M * a i)) (2 * Q * M) (M + N) T := by
  sorry

end OMA.S_mo_182268
