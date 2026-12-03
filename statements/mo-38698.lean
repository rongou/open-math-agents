import Mathlib

/-!
# Rate of cancellation for normalized standard polynomials

Denis Serre's question asks, among other things, for the limit of the
degree-th root of the dimension-uniform Frobenius norm of the normalized
alternating matrix product. This formulation asserts that its value is zero.

Source: https://mathoverflow.net/questions/38698/standard-polynomials-applied-to-matrices
-/

open scoped Matrix.Norms.Frobenius

namespace OMA.S_mo_38698

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The signed permutation sum, divided by the factorial of the degree. -/
noncomputable def normalizedStandard {r n : ℕ} (A : Fin r → Mat n) : Mat n :=
  (Nat.factorial r : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin r),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) • (List.ofFn (fun i => A (σ i))).prod

/-- Every positive exponential rate eventually bounds the Frobenius norm of
the normalized product, uniformly over the matrix size and unit-ball inputs. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ (n : ℕ) (A : Fin r → Mat n),
      (∀ i, ‖A i‖ ≤ 1) → ‖normalizedStandard A‖ ≤ ε ^ r := by
  sorry

end OMA.S_mo_38698
