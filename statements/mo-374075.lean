import Mathlib

/-!
# Solution without using any k-theory tools

Source: https://mathoverflow.net/questions/374075
Asked by Peg Leg Jonathan.
Credit: @evnsnclr

Two projections in the UHF algebra of type 2^∞ with equal values under its unique
normalized trace are the final and initial projections, respectively, of a partial
isometry in that algebra.

The first sentence specifies the UHF algebra of type 2^∞. We use its presentation
as a unital complex C⋆-algebra with a norm-dense increasing union of unital
⋆-subalgebras isomorphic to the full complex matrix algebras of sizes 2^n.
The second sentence specifies projections and the unique normalized trace.
Projections are self-adjoint idempotents. The normalized trace is a continuous
complex-linear functional taking 1 to 1, taking nonnegative real values on x⋆x,
and satisfying τ(xy) = τ(yx). The third sentence sets the convention for the
partial isometry: vv⋆ = p and v⋆v = q, with vv⋆v = v expressing partial isometry.

The final sentence asks for a proof without K-theory. This restriction concerns
the proof of the proposition stated below.

Controls with exact rational arithmetic covered all 76 ordered pairs of equal-rank
diagonal coordinate projections in sizes 2 and 4. A nondiagonal rank-one example
was checked in size 2 and after block-diagonal doubling to size 4. The checks
compared normalized traces, the two adjoint products, and the partial-isometry
identity. The doubling also preserved the trace in the nondiagonal example.
-/

namespace OMA.S_mo_374075

/-- A unital C⋆-algebra presented as the norm closure of a dyadic matrix chain. -/
def IsUHFTypeTwoInfinity (A : Type*) [CStarAlgebra A] : Prop :=
  ∃ B : ℕ → StarSubalgebra ℂ A,
    Monotone B ∧
      (∀ n, Nonempty (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ ≃⋆ₐ[ℂ] B n)) ∧
      Dense (⋃ n, (B n : Set A))

/-- A positive tracial functional normalized at the unit. -/
def IsNormalizedTrace {A : Type*} [CStarAlgebra A] (τ : A →L[ℂ] ℂ) : Prop :=
  τ 1 = 1 ∧
    (∀ x : A, ∃ r : ℝ, 0 ≤ r ∧ τ (star x * x) = (r : ℂ)) ∧
    ∀ x y : A, τ (x * y) = τ (y * x)

theorem main :
    ∀ {A : Type*} [CStarAlgebra A], IsUHFTypeTwoInfinity A →
    ∀ (τ : A →L[ℂ] ℂ), IsNormalizedTrace τ →
      (∀ σ : A →L[ℂ] ℂ, IsNormalizedTrace σ → σ = τ) →
    ∀ p q : A, IsStarProjection p → IsStarProjection q → τ p = τ q →
      ∃ v : A, v * star v * v = v ∧ v * star v = p ∧ star v * v = q := by
  sorry

end OMA.S_mo_374075
