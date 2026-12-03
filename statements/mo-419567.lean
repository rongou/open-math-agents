import Mathlib

/-!
Source: https://mathoverflow.net/questions/419567

What replaces Gallagher's character identity when the commutator with z is
taken twice? The character is the trace of a complex matrix representation.
The submodule hypothesis expresses irreducibility. The word is left-nested,
with the convention that the commutator of x and z is x z x⁻¹ z⁻¹.

The formula contracts four matrices at x against a single matrix P independent
of x. P is determined by linear equations using any generating set S. The
mixed tensor uses two copies of the representation and two dual copies. Thus
the right hand side can be evaluated without enumerating z for each x.

There was no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_419567

open scoped Kronecker Matrix commutatorElement

abbrev Four (n : ℕ) := (Fin n × Fin n) × (Fin n × Fin n)

noncomputable def mixed {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (g : G) : Matrix (Four n) (Four n) ℂ :=
  ((ρ g) ⊗ₖ (ρ g)) ⊗ₖ ((ρ g⁻¹)ᵀ ⊗ₖ (ρ g⁻¹)ᵀ)

def projectorEquations {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (S : Set G) (P : Matrix (Four n) (Four n) ℂ) : Prop :=
  (∀ s ∈ S, P * mixed ρ s = P) ∧
  ∀ C : Matrix (Four n) (Four n) ℂ, (∀ s ∈ S, mixed ρ s * C = C) → P * C = C

noncomputable def weight {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (p q : Four n) : ℂ :=
  A p.2.2 p.1.1 * B q.1.1 p.1.2 * A q.1.2 q.2.1 * B p.2.1 q.2.2

theorem main : ∀ (G : Type*) [Group G] [Fintype G] (n : ℕ), 0 < n →
    ∀ (ρ : G →* Matrix (Fin n) (Fin n) ℂ),
    (∀ U : Submodule ℂ (Fin n → ℂ), (∀ g v, v ∈ U → (ρ g).mulVec v ∈ U) → U = ⊥ ∨ U = ⊤) →
    ∀ S : Set G, Subgroup.closure S = ⊤ →
    (∃! P, projectorEquations ρ S P) ∧
    ∀ P, projectorEquations ρ S P → ∀ x : G,
      (Fintype.card G : ℂ)⁻¹ * (∑ z : G, (ρ ⁅⁅x,z⁆,z⁆).trace) =
        ∑ pq : Four n × Four n, weight (ρ x) (ρ x⁻¹) pq.1 pq.2 * P pq.1 pq.2 := by
  sorry

end OMA.S_mo_419567
