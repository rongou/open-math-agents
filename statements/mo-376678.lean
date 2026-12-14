import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Uniqueness of differential algebra homomorphisms from `A[x₀, x₁, ...]`

Source: https://mathoverflow.net/questions/376678 (question body remark that a map of
differential algebras `S : D / ⟨P⟩_δ → ℂ[[z]]` is uniquely determined by `f = S(x₀)` and
satisfies `P(z, f, f', f'', ...) = 0`).
Credit: @yhay81

For a commutative ring `A` equipped with an operator `D : A → A` (for instance `ℂ[[z]]`
with `∂_z`), let `B = MvPolynomial ℕ A` be the polynomial ring `A[x₀, x₁, ...]` equipped
with an operator `δ : B → B` satisfying `δ (X i) = X (i + 1)`. For any ring homomorphism
`S : MvPolynomial ℕ A →+* A` satisfying `S (C a) = a` for all `a : A` and `S (δ p) = D (S p)`
for all `p`:
1. `S (X n) = D^[n] (S (X 0))` for every `n : ℕ`;
2. `S` agrees with `MvPolynomial.eval₂ (RingHom.id A) (fun n => D^[n] (S (X 0)))`, so `S`
   is uniquely determined by `f = S (X 0)` and any two such homomorphisms agreeing on `X 0`
   are equal;
3. For any `P : MvPolynomial ℕ A`, if `S P = 0` (so `S` factors through `B / ⟨P⟩_δ`), then
   `MvPolynomial.eval₂ (RingHom.id A) (fun n => D^[n] (S (X 0))) P = 0`, and if `D 0 = 0`
   then `S (δ^[k] P) = 0` for all `k : ℕ`.

Not stated here: the derived algebraic geometry presheaf of spaces `𝕊(P)` and the question's
main query on derived solution spaces of algebraic differential equations.
-/

namespace OMA.S_mo_376678

theorem main :
    ∀ (A : Type) [CommRing A] (D : A → A) (δ : MvPolynomial ℕ A → MvPolynomial ℕ A),
      (∀ i : ℕ, δ (MvPolynomial.X i) = MvPolynomial.X (i + 1)) →
      (∀ (S : MvPolynomial ℕ A →+* A),
        (∀ a : A, S (MvPolynomial.C a) = a) →
        (∀ p : MvPolynomial ℕ A, S (δ p) = D (S p)) →
        (∀ n : ℕ, S (MvPolynomial.X n) = D^[n] (S (MvPolynomial.X 0))) ∧
        (∀ p : MvPolynomial ℕ A,
          S p = MvPolynomial.eval₂ (RingHom.id A) (fun n => D^[n] (S (MvPolynomial.X 0))) p)) ∧
      (∀ (S₁ S₂ : MvPolynomial ℕ A →+* A),
        (∀ a : A, S₁ (MvPolynomial.C a) = a) →
        (∀ p : MvPolynomial ℕ A, S₁ (δ p) = D (S₁ p)) →
        (∀ a : A, S₂ (MvPolynomial.C a) = a) →
        (∀ p : MvPolynomial ℕ A, S₂ (δ p) = D (S₂ p)) →
        S₁ (MvPolynomial.X 0) = S₂ (MvPolynomial.X 0) →
        S₁ = S₂) ∧
      (D 0 = 0 → ∀ (S : MvPolynomial ℕ A →+* A) (P : MvPolynomial ℕ A),
        (∀ p : MvPolynomial ℕ A, S (δ p) = D (S p)) →
        S P = 0 → ∀ k : ℕ, S (δ^[k] P) = 0) := by
  sorry

end OMA.S_mo_376678
