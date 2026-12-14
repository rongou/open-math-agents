import Mathlib

/-!
# Covering numbers - looking for a more combinatorial proof

Source: https://mathoverflow.net/questions/325184
Credit: @Eloitor

For the first clause, Todd Eisworth asks for a proof working directly with
subsets of μ of size below κ, avoiding the cov vs. pp theorem. He also asks
whether the fourth parameter needs to be uncountable.

The second clause is Gitik and Shelah's conjectured answer to that question.
See *More on simple forcing notions and forcings with ideals* (1993),
Definition 1.3(4), Theorem 1.5 and the conjecture on p. 224.
https://shelah.logic.at/files/95597/412.pdf

We retain θ ≤ κ from MathOverflow. Including θ = κ adds at most one value
to the range with θ < κ in the paper.
-/

namespace OMA.S_mo_325184

open Cardinal

universe u

/-- Every subset of size below θ is covered by fewer than σ members of P,
and each member of P has size below κ. -/
def IsCoveringFamily {X : Type u} (κ θ σ : Cardinal.{u}) (P : Set (Set X)) : Prop :=
  (∀ B ∈ P, Cardinal.mk B < κ) ∧
  ∀ A : Set X, Cardinal.mk A < θ →
    ∃ Q : Set (Set X), Q ⊆ P ∧ Cardinal.mk Q < σ ∧ A ⊆ ⋃₀ Q

/-- The least cardinality of a covering family on a set of size μ.
For θ ≤ κ and σ ≥ 2 the family of all subsets of size below κ witnesses
that the set of candidate cardinalities is nonempty. -/
noncomputable def cov (μ κ θ σ : Cardinal.{u}) : Cardinal.{u} :=
  sInf {ν | ∃ P : Set (Set μ.out), IsCoveringFamily κ θ σ P ∧ Cardinal.mk P = ν}

/-- Finiteness of the range for countable unions (σ = ℵ₁) and, conjecturally,
for covers by at most one member (σ = 2). -/
theorem main :
    ∀ μ κ : Cardinal.{u}, κ < μ →
      ((fun θ => cov μ κ θ ℵ₁) '' Set.Iic κ).Finite ∧
      ((fun θ => cov μ κ θ 2) '' Set.Iic κ).Finite := by
  sorry

end OMA.S_mo_325184

