import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Defs

/-!
# Reduction of units of a local ring modulo 1 + maximal ideal

Source: https://mathoverflow.net/questions/443496 (second comment on the unanswered question).
Credit: @yhay81

In the second comment on the question, the commenter remarks that the reduction map on $E^0(K)$
corresponds to the reduction of $\mathcal{O}_K^\times$ modulo $1 + \mathfrak{m}$. This
statement formalizes that general local-ring fact: for any commutative local ring `R` with
maximal ideal `m = IsLocalRing.maximalIdeal R` and residue field `k = IsLocalRing.ResidueField R`,
the reduction homomorphism `φ := Units.map (IsLocalRing.residue R).toMonoidHom : Rˣ →* kˣ` is
surjective, its kernel is `{u : Rˣ | (u : R) - 1 ∈ m}`, and `Rˣ ⧸ φ.ker ≃* kˣ`.

Not stated here: Tate uniformization $E \simeq \mathbb{G}_m / q^{\mathbb{Z}}$, Néron models,
or reduction of elliptic curves over non-archimedean local fields.
-/

namespace OMA.S_mo_443496

/-- For any commutative local ring `R`, the unit reduction map `Rˣ →* (ResidueField R)ˣ` is
surjective with kernel `{u | (u : R) - 1 ∈ maximalIdeal R}`, inducing an isomorphism
`Rˣ ⧸ φ.ker ≃* (ResidueField R)ˣ`. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsLocalRing R],
      let φ : Rˣ →* (IsLocalRing.ResidueField R)ˣ :=
        Units.map (IsLocalRing.residue R).toMonoidHom
      Function.Surjective φ ∧
      (∀ u : Rˣ, u ∈ φ.ker ↔ (u : R) - 1 ∈ IsLocalRing.maximalIdeal R) ∧
      Nonempty (Rˣ ⧸ φ.ker ≃* (IsLocalRing.ResidueField R)ˣ) := by
  sorry

end OMA.S_mo_443496
