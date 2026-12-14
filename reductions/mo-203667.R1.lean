import OMAStatements.S_mo_203667

/-!
# Reduction R1 for mo-203667 (Kaplansky zero divisor conjecture, residually finite case)

Credit: @bigdegenenergy

Split by whether `G` is commutative.
* H1 (classical, provable now): for a torsion-free *abelian* group `G` (no residual finiteness
  needed), `K[G]` has no zero divisors. Torsion-free abelian groups are orderable, hence have
  unique products, so `MonoidAlgebra K G` has no zero divisors.
* H2 (open remainder): the non-commutative torsion-free residually finite case.
Combination: case split on `∀ g h, g * h = h * g`.
-/

namespace OMA.R_mo_203667_R1

/-- Abelian torsion-free case (classical). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], (∀ g h : G, g * h = h * g) →
    (∀ g : G, g ≠ 1 → orderOf g = 0) →
    ∀ (K : Type) [Field K], ∀ a b : MonoidAlgebra K G, a * b = 0 → a = 0 ∨ b = 0

/-- Non-commutative torsion-free residually finite case (open). -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], (∃ g h : G, g * h ≠ h * g) →
    (∀ g : G, g ≠ 1 → orderOf g = 0) →
    (∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N.index ≠ 0 ∧ g ∉ N) →
    ∀ (K : Type) [Field K], ∀ a b : MonoidAlgebra K G, a * b = 0 → a = 0 ∨ b = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_203667.main := by
  intro h1 h2 G _ htf hrf K _ a b hab
  by_cases hc : ∀ g h : G, g * h = h * g
  · exact h1 G hc htf K a b hab
  · push_neg at hc
    exact h2 G hc htf hrf K a b hab

end OMA.R_mo_203667_R1
