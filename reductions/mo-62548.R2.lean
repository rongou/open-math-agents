import OMAStatements.S_mo_62548

/-!
# Reduction R2 for mo-62548 (zero divisor conjecture for finite fields)

Credit: @bigdegenenergy

Split along the unique-product property.
* H1 (provable now, classical): if a torsion-free group `G` has unique products, then the
  group algebra `K[G]` over a finite field has no zero divisors. The proof takes the
  product of the "unique" terms of the supports (Mathlib: `NoZeroDivisors R[A]` for
  `UniqueProds A`). This covers left-orderable groups, torsion-free abelian groups, free
  groups, and so on.
* H2 (open remainder): the same statement for torsion-free groups *without* unique products,
  such as the Promislow group.

Combination: case split on `UniqueProds G` gives `ZeroDivisorConjecture`. Then
`SupportBound` holds with `R = 1`, because under the conjecture the hypotheses
`a ≠ 0`, `b ≠ 0`, `a * b = 0` cannot all hold.
-/

namespace OMA.R_mo_62548_R2

def H1 : Prop :=
  ∀ (G K : Type) [Group G] [Field K] [Finite K],
    (∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) → UniqueProds G →
    ∀ a b : MonoidAlgebra K G, a * b = 0 → a = 0 ∨ b = 0

def H2 : Prop :=
  ∀ (G K : Type) [Group G] [Field K] [Finite K],
    (∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) → ¬ UniqueProds G →
    ∀ a b : MonoidAlgebra K G, a * b = 0 → a = 0 ∨ b = 0

/-- H1 is a theorem today (unique products ⇒ no zero divisors). -/
theorem H1_holds : H1 := by
  intro G K _ _ _ _ hU a b hab
  haveI : UniqueProds G := hU
  exact mul_eq_zero.mp hab

theorem main : H1 → H2 → type_of% @OMA.S_mo_62548.main := by
  intro h1 h2
  have hZ : OMA.S_mo_62548.ZeroDivisorConjecture := by
    intro G K _ _ _ ht a b hab
    by_cases hU : UniqueProds G
    · exact h1 G K ht hU a b hab
    · exact h2 G K ht hU a b hab
  refine ⟨hZ, ?_⟩
  refine ⟨1, one_pos, ?_⟩
  intro G _ ht a b ha hb hab
  exfalso
  rcases hZ G (ZMod 2) ht a b hab with h | h
  · exact ha h
  · exact hb h

end OMA.R_mo_62548_R2
