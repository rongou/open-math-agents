import Mathlib

/-!
# Finiteness of finite-image irreducible representations in each dimension

Source [MathOverflow 376772](https://mathoverflow.net/questions/376772) (Feng Hao).
Credit @deepqntm.

Does there exist an infinite, residually finite, finitely presented group such
that for every positive integer `n` there are only finitely many conjugacy
classes of irreducible complex representations of dimension `n` with finite image?
-/

namespace OMA.S_mo_376772

universe u

/-- Irreducible complex representations on `ℂⁿ` whose images are finite. -/
abbrev FiniteImageIrreducible (G : Type u) [Group G] (n : ℕ) :=
  {ρ : Representation ℂ G (Fin n → ℂ) //
    (Set.range fun g : G => ρ g).Finite ∧ ρ.IsIrreducible}

theorem main :
    ∃ (G : Type u) (_ : Group G),
      Infinite G ∧ Group.ResiduallyFinite G ∧ Group.IsFinitelyPresented G ∧
        ∀ n : ℕ, 0 < n → ∃ representatives : Finset (FiniteImageIrreducible G n),
          ∀ ρ : FiniteImageIrreducible G n,
            ∃ σ ∈ representatives, Nonempty (Representation.Equiv ρ.val σ.val) := by
  sorry

end OMA.S_mo_376772
