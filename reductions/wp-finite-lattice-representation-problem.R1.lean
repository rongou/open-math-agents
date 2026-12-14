import OMAStatements.S_wp_finite_lattice_representation_problem

/-!
# Finite lattice representation problem: reduction R1

Credit: @bigdegenenergy

Split by whether the finite lattice `L` is totally ordered.

* H1 (chains, classical and provable now). Every finite nonempty chain is a congruence lattice
  of a finite algebra. Witness: for `L ≅ Fin n`, take carrier `Fin n` with one unary operation
  `f i = max (i - 1) 0`. Its congruences are exactly the collapses of the initial segments
  `{0, …, k}`, for `k = 0, …, n-1`. These form an `n`-element chain, so they are order-isomorphic
  to `L`. (A Python probe checked n = 1..6.)
* H2 (open remainder). The same conclusion for finite lattices that are not totally ordered.

Combination: case split on whether `∀ a b : L, a ≤ b ∨ b ≤ a` holds.
-/

namespace OMA.R_wp_finite_lattice_representation_problem_R1

/-- H1: finite nonempty chains are congruence lattices of finite algebras. -/
def H1 : Prop :=
  ∀ (L : Type) [Lattice L] [Finite L] [Nonempty L], (∀ a b : L, a ≤ b ∨ b ≤ a) →
    ∃ (A : Type) (_ : Finite A) (ι : Type) (ar : ι → ℕ) (op : ∀ i, (Fin (ar i) → A) → A),
      Nonempty (L ≃o {r : Setoid A //
        OMA.S_wp_finite_lattice_representation_problem.IsCongruence ar op r})

/-- H2: the open remainder, finite lattices that are not chains. -/
def H2 : Prop :=
  ∀ (L : Type) [Lattice L] [Finite L] [Nonempty L], ¬ (∀ a b : L, a ≤ b ∨ b ≤ a) →
    ∃ (A : Type) (_ : Finite A) (ι : Type) (ar : ι → ℕ) (op : ∀ i, (Fin (ar i) → A) → A),
      Nonempty (L ≃o {r : Setoid A //
        OMA.S_wp_finite_lattice_representation_problem.IsCongruence ar op r})

theorem main : H1 → H2 → type_of% @OMA.S_wp_finite_lattice_representation_problem.main := by
  intro h1 h2 L _ _ _
  by_cases h : ∀ a b : L, a ≤ b ∨ b ≤ a
  · exact h1 L h
  · exact h2 L h

end OMA.R_wp_finite_lattice_representation_problem_R1
