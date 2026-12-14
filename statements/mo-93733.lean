import Mathlib

namespace OMA.S_mo_93733

/-- Counterexample showing that a proper fixed locus for a torus action on a smooth
quasiprojective variety `X` does not suffice for the weight spaces of `H⁰(X, O_X)` to be
finite-dimensional. Take `X = 𝔸²` over `ℚ` with `T = 𝔾_m` acting by `t • (x, y) = (t x, t⁻¹ y)`:
1. The fixed locus on `𝔸²(ℚ) = ℚ × ℚ` is the single point `{(0, 0)}` (hence proper).
2. The weight-0 subspace of `H⁰(𝔸², O_{𝔸²}) = ℚ[x, y]` contains an infinite `ℚ`-linearly
   independent family (namely `{(xy)^n : n ∈ ℕ}`), so it is infinite-dimensional. -/
theorem main :
    (∀ p : ℚ × ℚ, (∀ t : ℚˣ, ((t : ℚ) * p.1, (t⁻¹ : ℚ) * p.2) = p) ↔ p = (0, 0)) ∧
    (∃ f : ℕ → MvPolynomial (Fin 2) ℚ,
      LinearIndependent ℚ f ∧
      ∀ n : ℕ, ∀ t : ℚˣ,
        MvPolynomial.aeval
          (![MvPolynomial.C (t : ℚ) * MvPolynomial.X 0,
             MvPolynomial.C (t⁻¹ : ℚ) * MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ)
          (f n) = f n) := by
  sorry

end OMA.S_mo_93733
