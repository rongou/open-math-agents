import Mathlib
/-! # On Cayley Bacharach property
https://mathoverflow.net/questions/390369

Counterexamples among divisors on the coordinate line in P³ over ℂ. For monic f,
Z is the complete intersection Y=Z=0, f homogenized =0; it misses infinity
and has affine ring ℂ[X]/(f), length deg f. All colength-one subschemes correspond
to monic divisors of degree deg f - 1 (the polynomial ring is a PID). Restrictions
of degree-n homogeneous forms to this chart on the line are exactly polynomials
of degree at most n. Reduction replaces (f) by its radical.
-/
namespace OMA.S_mo_390369
open Polynomial
abbrev P := Polynomial ℂ
theorem main : ∃ (f : P) (n : ℕ), f.Monic ∧ 0 < f.natDegree ∧
  f.natDegree < (n+3).choose 3 ∧
  (∀ g : P, g.Monic → g ∣ f → g.natDegree + 1 = f.natDegree →
    ∀ s : P, s.natDegree ≤ n → g ∣ s → f ∣ s) ∧
  (∃ p : P, ∀ s : P, s.natDegree ≤ n → ¬ f ∣ p-s) ∧
  (∀ p : P, ∃ s : P, s.natDegree ≤ n ∧ ∃ k : ℕ, f ∣ (p-s)^k) := by sorry
end OMA.S_mo_390369
