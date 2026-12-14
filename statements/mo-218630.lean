import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Free action of the symmetric group on ordered configuration spaces

Source: https://mathoverflow.net/questions/218630 (question body: the action of the symmetric
group `Σ_k` by permuting coordinates on the ordered configuration space of `k` distinct points
in `M`, whose quotient is the braid space).

Conventions: for any type `M : Type` and `k : ℕ`, `Conf M k` is `{x : Fin k → M // Function.Injective x}`
and `permAct σ x` sends `x` to `i ↦ x (σ⁻¹ i)`. We state that `permAct` is a left group action of
`Equiv.Perm (Fin k)` on `Conf M k`, that the action is free (`permAct σ x = x → σ = 1`), and that
every orbit `Set.range (fun σ => permAct σ x)` has cardinality `k.factorial`.

Credit: @yhay81

Not stated here: the Coulomb potential energy stability condition and the main question on
computing the cohomology ring `H^*(S(M, k) / Σ_k)`.
-/

namespace OMA.S_mo_218630

/-- The ordered configuration space of `k` distinct points in `M`. -/
abbrev Conf (M : Type) (k : ℕ) : Type :=
  {x : Fin k → M // Function.Injective x}

/-- Left action of `Equiv.Perm (Fin k)` on `Conf M k` by permuting coordinates. -/
def permAct {M : Type} {k : ℕ} (σ : Equiv.Perm (Fin k)) (x : Conf M k) : Conf M k :=
  ⟨fun i => x.1 (σ⁻¹ i), x.2.comp σ⁻¹.injective⟩

/-- `Equiv.Perm (Fin k)` acts freely on `Conf M k`, and every orbit has cardinality `k!`. -/
theorem main :
    ∀ (M : Type) (k : ℕ),
      (∀ x : Conf M k, permAct 1 x = x) ∧
      (∀ (σ τ : Equiv.Perm (Fin k)) (x : Conf M k),
        permAct (σ * τ) x = permAct σ (permAct τ x)) ∧
      (∀ (σ : Equiv.Perm (Fin k)) (x : Conf M k), permAct σ x = x → σ = 1) ∧
      (∀ x : Conf M k,
        Nat.card (Set.range fun σ : Equiv.Perm (Fin k) => permAct σ x) = k.factorial) := by
  sorry

end OMA.S_mo_218630
