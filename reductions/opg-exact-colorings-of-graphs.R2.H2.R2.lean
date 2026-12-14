import OMAReductions.R_opg_exact_colorings_of_graphs_R2
import Mathlib

/-!
Reduction of the 2m < c case of Erickson's exact-coloring conjecture into two
constructive infinite families (m = 3, and clique-edge colorings avoiding m)
and the residual finite/open pairs.
-/

open scoped Sym2

namespace OMA.R_opg_exact_colorings_of_graphs_R2_H2_R2

/-- Construct a finite certificate for 2m < c when m = 3 or c = k*(k-1)/2 + 1
avoids m for all s <= k. -/
def H1 : Prop :=
  ∀ c m : ℕ, 10 < c → 3 ≤ m → 2 * m < c →
    (m = 3 ∨ ∃ k ≥ 5, c = k * (k - 1) / 2 + 1 ∧ ∀ s ≤ k, s * (s - 1) / 2 + 1 ≠ m) →
    ∃ n ≤ 2 * c, ∃ code : Sym2 (Option (Fin n)) → Fin c,
      let color := fun U : Finset (Option (Fin n)) =>
        insert (code s(none, none))
          (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1, p.2))
      color Finset.univ = Finset.univ ∧ ∀ U, none ∈ U → (color U).card ≠ m

/-- Construct a finite certificate for the residual pairs with 2m < c. -/
def H2 : Prop :=
  ∀ c m : ℕ, 10 < c → 3 ≤ m → 2 * m < c →
    m ≠ 3 → ¬ (∃ k ≥ 5, c = k * (k - 1) / 2 + 1 ∧ ∀ s ≤ k, s * (s - 1) / 2 + 1 ≠ m) →
    ∃ n ≤ 2 * c, ∃ code : Sym2 (Option (Fin n)) → Fin c,
      let color := fun U : Finset (Option (Fin n)) =>
        insert (code s(none, none))
          (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1, p.2))
      color Finset.univ = Finset.univ ∧ ∀ U, none ∈ U → (color U).card ≠ m

theorem main : H1 → H2 → OMA.R_opg_exact_colorings_of_graphs_R2.H2 := by
  intro h1 h2 c m hc hm h2m
  by_cases hcond : m = 3 ∨ ∃ k ≥ 5, c = k * (k - 1) / 2 + 1 ∧ ∀ s ≤ k, s * (s - 1) / 2 + 1 ≠ m
  · exact h1 c m hc hm h2m hcond
  · exact h2 c m hc hm h2m (not_or.mp hcond).1 (not_or.mp hcond).2

end OMA.R_opg_exact_colorings_of_graphs_R2_H2_R2
