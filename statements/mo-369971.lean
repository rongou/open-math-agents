import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Algebraic Cocharacters of the n-Torus `G_m^n` and `ℤ^n`

Source: https://mathoverflow.net/questions/369971

The question states that algebraic cocharacters `u : 𝔾_m → 𝔾_m^n` of the
`n`-dimensional algebraic torus are in canonical bijection with `ℤ^n` via
`a = (a_1, ..., a_n) ↦ u_a`, where `u_a(z) = (z^{a_1}, ..., z^{a_n})`.

In terms of coordinate rings over any integral domain `k` (in particular `k = ℂ`),
the coordinate ring of `𝔾_m` is the Laurent polynomial algebra `AddMonoidAlgebra k ℤ`,
the coordinate ring of `𝔾_m^n` is `AddMonoidAlgebra k (Fin n → ℤ)`, and a group
homomorphism `𝔾_m → 𝔾_m^n` corresponds to a pointed `k`-algebra homomorphism
`φ : AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] AddMonoidAlgebra k ℤ` commuting with
the augmentation (evaluation at `1`), `ε₁ ∘ φ = εₙ`.

We prove:
1. Every unit of `AddMonoidAlgebra k ℤ` has the form `AddMonoidAlgebra.single m (c : k)`
   for unique `c : kˣ` and `m : ℤ`.
2. The pointed `k`-algebra homomorphisms
   `{φ : AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] AddMonoidAlgebra k ℤ // aug k ℤ |>.comp φ = aug k (Fin n → ℤ)}`
   are in bijection with `Fin n → ℤ`, sending `a : Fin n → ℤ` to the homomorphism
   mapping each coordinate generator `x_i = single (Pi.single i 1) 1` to `t^{a i} = single (a i) 1`.

Credit: @yhay81
-/

namespace OMA.S_mo_369971

/-- The augmentation (evaluation at `1`) `AddMonoidAlgebra k M →ₐ[k] k` sending
every monomial `single m 1` to `1`. -/
noncomputable def aug (k M : Type) [CommRing k] [AddMonoid M] :
    AddMonoidAlgebra k M →ₐ[k] k :=
  AddMonoidAlgebra.lift k k M (1 : Multiplicative M →* k)

theorem main :
    ∀ (k : Type) [CommRing k] [IsDomain k] (n : ℕ),
      (∀ f : AddMonoidAlgebra k ℤ,
        IsUnit f ↔ ∃ (c : kˣ) (m : ℤ), f = AddMonoidAlgebra.single m (c : k)) ∧
      (∃ e : (Fin n → ℤ) ≃
          {φ : AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] AddMonoidAlgebra k ℤ //
            (aug k ℤ).comp φ = aug k (Fin n → ℤ)},
        ∀ (a : Fin n → ℤ) (i : Fin n),
          (e a).1 (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k)) =
            AddMonoidAlgebra.single (a i) (1 : k)) := by
  sorry

end OMA.S_mo_369971
