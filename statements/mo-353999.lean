import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Kernel–cokernel exact sequence for descent via isogeny

Source: https://mathoverflow.net/questions/353999 (question body)

The question quotes the exact sequence used in descent via isogeny for an elliptic curve
(from Silverman's AEC, Chapter X):
`0 → E'(K)[φ̂] / φ(E(K)[m]) → E'(K) / φ(E(K)) → E(K) / m E(K) → E(K) / φ̂(E'(K)) → 0`,
which is the general kernel–cokernel exact sequence for a composition of two homomorphisms
of abelian groups `φ : A →+ B` and `ψ : B →+ C` (here `ψ ∘ φ = [m]`).

We formalize this exact sequence for any additive commutative groups `A, B, C` and
homomorphisms `φ : A →+ B` and `ψ : B →+ C`: there exist canonical homomorphisms
- `f₁ : ψ.ker ⧸ ((ψ.comp φ).ker.map φ).addSubgroupOf ψ.ker →+ B ⧸ φ.range`,
- `f₂ : B ⧸ φ.range →+ C ⧸ (ψ.comp φ).range`,
- `f₃ : C ⧸ (ψ.comp φ).range →+ C ⧸ ψ.range`
induced by inclusion `b ↦ b`, `b ↦ ψ b`, and `c ↦ c` respectively, such that `f₁` is
injective, `f₁.range = f₂.ker`, `f₂.range = f₃.ker`, and `f₃` is surjective.

Conventions: `AddCommGroup`, `→+` (`AddMonoidHom`), `AddMonoidHom.ker`,
`AddMonoidHom.range`, `AddSubgroup.addSubgroupOf`, and `QuotientAddGroup` from Mathlib.

Credit: @yhay81

Not stated: elliptic curves over number fields, dual isogenies, Selmer and
Shafarevich–Tate groups, homogeneous spaces, and computational complexity of `m`-descent.
-/

namespace OMA.S_mo_353999

theorem main :
    ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      (φ : A →+ B) (ψ : B →+ C),
      ∃ (f₁ : (ψ.ker ⧸ ((ψ.comp φ).ker.map φ).addSubgroupOf ψ.ker) →+ (B ⧸ φ.range))
        (f₂ : (B ⧸ φ.range) →+ (C ⧸ (ψ.comp φ).range))
        (f₃ : (C ⧸ (ψ.comp φ).range) →+ (C ⧸ ψ.range)),
        (∀ b : ψ.ker, f₁ (QuotientAddGroup.mk b) = QuotientAddGroup.mk b.1) ∧
        (∀ b : B, f₂ (QuotientAddGroup.mk b) = QuotientAddGroup.mk (ψ b)) ∧
        (∀ c : C, f₃ (QuotientAddGroup.mk c) = QuotientAddGroup.mk c) ∧
        Function.Injective f₁ ∧
        f₁.range = f₂.ker ∧
        f₂.range = f₃.ker ∧
        Function.Surjective f₃ := by
  sorry

end OMA.S_mo_353999
