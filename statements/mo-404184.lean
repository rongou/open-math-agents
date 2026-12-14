import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Gerstenhaber bracket in low degrees: derivations and strict Jacobi identity

Source: https://mathoverflow.net/questions/404184 (question body and comments 1 and 2).

The question asks about the Gerstenhaber bracket and `L_∞`-operations on the Hochschild
cochain complex `CC^*(A)` of an algebra `A`, and comments 1-2 remark that the Gerstenhaber
bracket depends only on the underlying linear structure of `A` and strictly satisfies the
graded Lie/Jacobi identities without higher homotopies.

Here we formalize the low-degree Gerstenhaber bracket on a `k`-module `A` over a commutative
ring `k`:
- For `m : A →ₗ[k] A →ₗ[k] A` (a 2-cochain, shifted degree 1) and `d : A →ₗ[k] A` (a 1-cochain,
  shifted degree 0), define `[m, d]_G a b := m (d a) b + m a (d b) - d (m a b)`.
- For 1-cochains `d₁ d₂ : A →ₗ[k] A`, the Gerstenhaber bracket is the commutator
  `[d₁, d₂] := d₁ ∘ₗ d₂ - d₂ ∘ₗ d₁`.

We state:
1. `[m, d]_G = 0` for all `a b : A` if and only if `d` is a derivation of `(A, m)`:
   `∀ a b, d (m a b) = m (d a) b + m a (d b)`.
2. Derivations are closed under the commutator bracket: if `[m, d₁]_G = 0` and `[m, d₂]_G = 0`,
   then `[m, d₁ ∘ₗ d₂ - d₂ ∘ₗ d₁]_G = 0`.
3. The commutator bracket on `A →ₗ[k] A` satisfies the strict Jacobi identity without higher
   homotopies.

Credit: @yhay81

Not stated here: higher-degree Gerstenhaber brackets on all of `CC^*(A)` or `A_∞`-algebra
quasi-isomorphism invariance.
-/

namespace OMA.S_mo_404184

/-- The Gerstenhaber bracket `[m, d]_G` of a bilinear map `m` and a linear endomorphism `d`. -/
def gerstenhaber10 {k A : Type} [CommRing k] [AddCommGroup A] [Module k A]
    (m : A →ₗ[k] A →ₗ[k] A) (d : A →ₗ[k] A) (a b : A) : A :=
  m (d a) b + m a (d b) - d (m a b)

/-- The commutator bracket on linear endomorphisms of `A`. -/
def commBracket {k A : Type} [CommRing k] [AddCommGroup A] [Module k A]
    (d₁ d₂ : A →ₗ[k] A) : A →ₗ[k] A :=
  d₁.comp d₂ - d₂.comp d₁

theorem main :
    ∀ (k A : Type) [CommRing k] [AddCommGroup A] [Module k A]
      (m : A →ₗ[k] A →ₗ[k] A),
      (∀ (d : A →ₗ[k] A),
        (∀ a b : A, gerstenhaber10 m d a b = 0) ↔
        (∀ a b : A, d (m a b) = m (d a) b + m a (d b))) ∧
      (∀ (d₁ d₂ : A →ₗ[k] A),
        (∀ a b : A, gerstenhaber10 m d₁ a b = 0) →
        (∀ a b : A, gerstenhaber10 m d₂ a b = 0) →
        ∀ a b : A, gerstenhaber10 m (commBracket d₁ d₂) a b = 0) ∧
      (∀ (d₁ d₂ d₃ : A →ₗ[k] A),
        commBracket d₁ (commBracket d₂ d₃) +
        commBracket d₂ (commBracket d₃ d₁) +
        commBracket d₃ (commBracket d₁ d₂) = 0) := by
  sorry

end OMA.S_mo_404184
