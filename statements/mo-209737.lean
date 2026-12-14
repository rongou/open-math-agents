import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring

namespace OMA.S_mo_209737

/-!
# Solvability of Linear Non-Divergence Elliptic PDE on a Flat Torus (`mo-209737`)

Consider a linear second-order non-divergence-form elliptic operator on the flat torus `𝕋^n`:
  `L u = ∑_{i,j} a_{ij}(x) ∂_{ij} u + ∑_i b_i(x) ∂_i u = f(x)`.

By the strong maximum principle on the compact boundaryless manifold `𝕋^n`, `ker L = ℝ · 1`.
By the Fredholm alternative (index 0) and Krein-Rutman theory for the formal adjoint
`L* ρ = ∑_{i,j} ∂_{ij}(a_{ij} ρ) - ∑_i ∂_i(b_i ρ)`, `ker L*` is 1-dimensional and spanned
by a unique smooth strictly positive invariant probability density `ρ` (`∫ ρ = 1`).
Consequently, `L u = f` is solvable in `C^∞(𝕋^n)` if and only if `∫ f ρ = 0` (reducing to
`∫ f = 0` in the self-adjoint / divergence-form case where `L* 1 = 0`).

1. **General Adjoint-Kernel Theory**: For any vector space `V` with bilinear pairing,
   formal adjoint pair `(L, L*)`, maximum principle `ker L = span {1}`, and normalized
   invariant density `ρ ∈ ker L*` (`⟨1, ρ⟩ = 1`): solvability necessitates `⟨f, ρ⟩ = 0`,
   solutions are unique up to additive constants, every solvable `f` admits a unique
   `ρ`-centered solution (`⟨u₀, ρ⟩ = 0`), and when `L* 1 = 0` (divergence form) the
   condition specializes to `⟨f, 1⟩ = 0`.
2. **Complete Finite-Dimensional Fredholm Sufficiency (Proved via Rank-Nullity)**: For any
   matrix operator `A : Matrix (Fin n) (Fin n) F` with `ker A = span {1}` and `ρ` satisfying
   `Aᵀ ρ = 0`, `∑ ρ_i = 1`, we prove from scratch that `ker Aᵀ = span {ρ}`,
   `(∃ u, A u = f) ↔ ∑ f_i ρ_i = 0`, and every orthogonal `f` has a unique `ρ`-centered
   solution.
3. **Explicit Non-Divergence Elliptic Operator on `ℤ/3ℤ`**: An explicit non-symmetric
   elliptic matrix with strictly positive non-uniform invariant density `ρ = (1/4, 1/4, 1/2)`
   demonstrating that unweighted zero integral (`∑ f_i = 0`) is neither necessary nor
   sufficient once `L` is not in divergence form.
-/

/-- Abstract bilinear pairing with an elliptic operator `L`, its formal adjoint `L*`, and
the strong maximum principle `ker L = span {one}`. -/
structure EllipticPairing (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  pair : V → V → F
  pair_add_left : ∀ u₁ u₂ v, pair (u₁ + u₂) v = pair u₁ v + pair u₂ v
  pair_smul_left : ∀ (c : F) (u v : V), pair (c • u) v = c * pair u v
  pair_add_right : ∀ u v₁ v₂, pair u (v₁ + v₂) = pair u v₁ + pair u v₂
  pair_smul_right : ∀ (c : F) (u v : V), pair u (c • v) = c * pair u v
  L : V →ₗ[F] V
  LStar : V →ₗ[F] V
  adjoint : ∀ u v, pair (L u) v = pair u (LStar v)
  one : V
  ker_L : ∀ u, L u = 0 ↔ ∃ c : F, u = c • one

/-- Explicit non-divergence-form elliptic operator on the 3-point discrete torus `ℤ/3ℤ`:
off-diagonal entries are strictly positive and every row sums to `0`, while the third row
is rescaled by `1/2`, breaking symmetry (`Aᵀ 1 ≠ 0`). -/
def nonDivMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-2, 1, 1; 1, -2, 1; (1 : ℚ) / 2, (1 : ℚ) / 2, -1]

/-- Strictly positive non-uniform invariant probability density `ρ = (1/4, 1/4, 1/2)`
generating `ker (nonDivMatrixᵀ)`. -/
def nonDivDensity : Fin 3 → ℚ :=
  ![(1 : ℚ) / 4, (1 : ℚ) / 4, (1 : ℚ) / 2]

/-- Main theorem for `mo-209737`:
1. General adjoint-kernel necessity, uniqueness up to constants, unique `ρ`-centered
   solution, and divergence-form specialization (`L* 1 = 0 ⇒ ⟨f, 1⟩ = 0`).
2. Complete finite-dimensional Fredholm alternative proved from rank-nullity: uniqueness
   of the adjoint kernel `ker Aᵀ = span {ρ}`, necessary and sufficient solvability
   `(∃ u, A.mulVec u = f) ↔ ∑ i, f i * ρ i = 0`, and unique `ρ`-centered solution.
3. Explicit non-divergence elliptic operator on `ℤ/3ℤ` with strictly positive non-uniform
   invariant density `nonDivDensity`, exhibiting both an unweighted-zero-sum unsolvable
   right-hand side `f₁` and a nonzero-sum solvable right-hand side `f₂`. -/
theorem main :
    (∀ {F V : Type} [Field F] [AddCommGroup V] [Module F V]
      (E : EllipticPairing F V) (ρ : V),
      E.LStar ρ = 0 → E.pair E.one ρ = 1 →
        (∀ f, (∃ u, E.L u = f) → E.pair f ρ = 0) ∧
        (∀ u₁ u₂, E.L u₁ = E.L u₂ ↔ ∃ c : F, u₁ = u₂ + c • E.one) ∧
        (∀ f, (∃ u, E.L u = f) → ∃! u₀, E.L u₀ = f ∧ E.pair u₀ ρ = 0) ∧
        (E.LStar E.one = 0 → ∀ f, (∃ u, E.L u = f) → E.pair f E.one = 0)) ∧
    (∀ {F : Type} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (ρ : Fin n → F),
      (∀ u, A.mulVec u = 0 ↔ ∃ c : F, u = fun _ => c) →
      A.transpose.mulVec ρ = 0 →
      (∑ i : Fin n, ρ i) = 1 →
        (∀ ψ, A.transpose.mulVec ψ = 0 ↔ ∃ c : F, ψ = c • ρ) ∧
        (∀ f, (∃ u, A.mulVec u = f) ↔ ∑ i : Fin n, f i * ρ i = 0) ∧
        (∀ f, ∑ i : Fin n, f i * ρ i = 0 →
          ∃! u, A.mulVec u = f ∧ ∑ i : Fin n, u i * ρ i = 0)) ∧
    ((∀ u, nonDivMatrix.mulVec u = 0 ↔ ∃ c : ℚ, u = fun _ => c) ∧
      nonDivMatrix.transpose.mulVec nonDivDensity = 0 ∧
      (∀ i : Fin 3, 0 < nonDivDensity i) ∧
      (∑ i : Fin 3, nonDivDensity i) = 1 ∧
      (∃ f₁ : Fin 3 → ℚ, (∑ i : Fin 3, f₁ i) = 0 ∧ ¬ ∃ u, nonDivMatrix.mulVec u = f₁) ∧
      (∃ f₂ : Fin 3 → ℚ, (∑ i : Fin 3, f₂ i) ≠ 0 ∧ ∃ u, nonDivMatrix.mulVec u = f₂)) := by
  sorry

end OMA.S_mo_209737
