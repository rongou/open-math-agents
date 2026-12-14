import Mathlib.Algebra.Algebra.Basic

/-!
# Commutator of derivations of an associative algebra is a derivation and satisfies Jacobi

Source: https://mathoverflow.net/questions/464512 (question body: the space of
derivations `Der(A)` of an associative `k`-algebra `A` forms a Lie algebra under the
commutator bracket).

For any commutative ring `k` and associative `k`-algebra `A`, if `D₁, D₂, D₃ : A →ₗ[k] A`
are `k`-derivations (satisfying the Leibniz rule `D (a * b) = D a * b + a * D b`), then
the commutator `[D₁, D₂] := D₁ ∘ₗ D₂ - D₂ ∘ₗ D₁` is again a `k`-derivation, is alternating
(`[D, D] = 0`), and satisfies the Jacobi identity
`[D₁, [D₂, D₃]] + [D₂, [D₃, D₁]] + [D₃, [D₁, D₂]] = 0`.

Credit: @yhay81

Not stated here: continuous derivations of free completed associative algebras
`k⟨⟨x₁, ..., xₙ⟩⟩` or their Lie algebra cohomology.
-/

namespace OMA.S_mo_464512

def IsDerivation {k A : Type} [CommRing k] [Ring A] [Algebra k A] (D : A →ₗ[k] A) : Prop :=
  ∀ a b : A, D (a * b) = D a * b + a * D b

def comm {k A : Type} [CommRing k] [Ring A] [Algebra k A] (D₁ D₂ : A →ₗ[k] A) : A →ₗ[k] A :=
  D₁.comp D₂ - D₂.comp D₁

theorem main :
    ∀ (k A : Type) [CommRing k] [Ring A] [Algebra k A] (D₁ D₂ D₃ : A →ₗ[k] A),
      IsDerivation D₁ →
      IsDerivation D₂ →
      IsDerivation (comm D₁ D₂) ∧
      comm D₁ D₁ = 0 ∧
      comm D₁ (comm D₂ D₃) + comm D₂ (comm D₃ D₁) + comm D₃ (comm D₁ D₂) = 0 := by
  sorry

end OMA.S_mo_464512
