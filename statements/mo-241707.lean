import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace OMA.S_mo_241707

/--
MathOverflow 241707: The `U_p` operator is not compact on non-overconvergent
`p`-adic modular forms (Gouvêa's thesis / Kevin Buzzard's proof).

Let `M` be a Banach space over a nontrivially normed field `K` (such as `ℚ_p`),
and let `U, V : M →L[K] M` be bounded linear operators with `U ∘ V = id` and
`‖V‖ ≤ 1`:
1. (From an eigenform to a kernel element) If `g ≠ 0` satisfies `U g = μ • g`
   with `‖μ‖ < 1`, then `f₀ = g - μ • V g` is nonzero and satisfies `U f₀ = 0`.
2. (From a kernel element to the entire open unit disk of eigenvalues) If
   `f₀ ≠ 0` satisfies `U f₀ = 0`, then for every `λ : K` with `‖λ‖ < 1`, the
   Neumann series `f_λ = ∑' n, λ ^ n • V^[n] f₀` converges to a nonzero
   eigenvector of `U` with eigenvalue `λ`.
3. (Obstruction to compactness) Consequently, the set of nonzero eigenvalues of
   `U` is infinite (containing all `λ ≠ 0` with `‖λ‖ < 1`).

Credit: @yhay81
-/
theorem main :
    ∀ (K : Type*) [NontriviallyNormedField K]
      (M : Type*) [NormedAddCommGroup M] [NormedSpace K M] [CompleteSpace M]
      (U V : M →L[K] M),
      (∀ x : M, U (V x) = x) →
      ‖V‖ ≤ 1 →
      (∀ (g : M) (μ : K), g ≠ 0 → U g = μ • g → ‖μ‖ < 1 →
        g - μ • V g ≠ 0 ∧ U (g - μ • V g) = 0) ∧
      (∀ (f₀ : M), f₀ ≠ 0 → U f₀ = 0 →
        (∀ c : K, ‖c‖ < 1 →
          let f : M := ∑' n : ℕ, c ^ n • (V^[n] f₀)
          Summable (fun n : ℕ => c ^ n • (V^[n] f₀)) ∧
          f ≠ 0 ∧
          U f = c • f) ∧
        Set.Infinite {c : K | c ≠ 0 ∧ ∃ f : M, f ≠ 0 ∧ U f = c • f}) := by
  sorry

end OMA.S_mo_241707
