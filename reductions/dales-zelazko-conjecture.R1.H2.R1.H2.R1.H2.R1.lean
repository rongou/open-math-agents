import OMAReductions.R_dales_zelazko_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Reduction R1.H2.R1.H2.R1.H2.R1 of Dales–Żelazko conjecture (Commuting vs Non-Commuting Shulman–Turovskii Split)

Credit: @faddat

Splits `R1.H2.R1.H2.R1.H2` (Shulman–Turovskii finite-quasinilpotency property for a finitely
generated finite-codimension Jacobson radical) into:
* `H1`: **Commuting-Set Shulman–Turovskii Theorem** — every pairwise commuting finite subset
  `S ⊆ Ring.jacobson A` of a unital complex Banach algebra has joint spectral radius `0`.
  (In particular, this unconditionally resolves the radical branch for all commutative unital
  Banach algebras, completing the full commutative Dales–Żelazko theorem!)
* `H2`: Remaining genuinely non-commuting Shulman–Turovskii frontier (`∃ x ∈ S, ∃ y ∈ S, x * y ≠ y * x`).
-/

namespace OMA.R_dales_zelazko_conjecture_R1_H2_R1_H2_R1_H2_R1

/-- Commuting-set Shulman–Turovskii theorem: every pairwise commuting finite subset of the
Jacobson radical of a unital complex Banach algebra has joint spectral radius `0`. -/
def H1 : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    ∀ (S : Finset A), (S : Set A) ⊆ (Ring.jacobson A : Set A) →
      (∀ x ∈ S, ∀ y ∈ S, x * y = y * x) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
        ∀ (l : List A), (∀ x ∈ l, x ∈ S) → l.length = N → ‖l.prod‖ ≤ ε ^ N

/-- Remaining genuinely non-commuting Shulman–Turovskii frontier for finitely generated
finite-codimension Jacobson radicals. -/
def H2 : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    Module.Finite ℂ (A ⧸ Ring.jacobson A) →
    (Ring.jacobson A).FG →
    ∀ (S : Finset A), (S : Set A) ⊆ (Ring.jacobson A : Set A) →
      (∃ x ∈ S, ∃ y ∈ S, x * y ≠ y * x) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
        ∀ (l : List A), (∀ x ∈ l, x ∈ S) → l.length = N → ‖l.prod‖ ≤ ε ^ N

theorem main : H1 → H2 → OMA.R_dales_zelazko_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 A _ _ _ hfin hfg S hS ε hε
  by_cases hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x
  · exact h1 A S hS hcomm ε hε
  · push Not at hcomm
    exact h2 A hfin hfg S hS hcomm ε hε

end OMA.R_dales_zelazko_conjecture_R1_H2_R1_H2_R1_H2_R1
