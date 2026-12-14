import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# About a formula in Lawrence-Venkatesh's proof on Mordell conjecture

Source: https://mathoverflow.net/questions/460951 (comment on the question: the p-divisible group
`G = ℚ_p / ℤ_p` as a counterexample to the stated dimension-height formula for arbitrary
p-divisible groups).
Credit: @yhay81

For any prime `p` (`[Fact p.Prime]`), we model `ℤ_p ⊆ ℚ_p` as the additive subgroup
`padicIntSubgroup p := {q : ℚ_[p] | ‖q‖ ≤ 1}` and the `p`-Prüfer group `ℚ_p / ℤ_p` as the
additive quotient `Prufer p := ℚ_[p] ⧸ padicIntSubgroup p`. We state its two defining
group-theoretic properties:
1. It is `p`-power torsion: for every `x`, there exists `k : ℕ` with `(p ^ k) • x = 0`.
2. It is `p`-divisible: for every `x`, there exists `y` with `p • y = x`.

Not stated here: the height and dimension of `ℚ_p / ℤ_p` as a `p`-divisible group scheme, or the
question's comparison between the Lawrence-Venkatesh and Faltings formulas.
-/

namespace OMA.S_mo_460951

/-- The additive subgroup `ℤ_p = {q ∈ ℚ_p | ‖q‖ ≤ 1}` of `ℚ_p`. -/
def padicIntSubgroup (p : ℕ) [Fact p.Prime] : AddSubgroup ℚ_[p] where
  carrier := {q : ℚ_[p] | ‖q‖ ≤ 1}
  zero_mem' := by simp
  add_mem' := fun ha hb => le_trans (Padic.nonarchimedean _ _) (max_le ha hb)
  neg_mem' := fun ha => by simpa using ha

/-- The `p`-Prüfer group `ℚ_p / ℤ_p`. -/
abbrev Prufer (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ padicIntSubgroup p

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ x : Prufer p, ∃ k : ℕ, (p ^ k) • x = 0) ∧
      (∀ x : Prufer p, ∃ y : Prufer p, p • y = x) := by
  sorry

end OMA.S_mo_460951
