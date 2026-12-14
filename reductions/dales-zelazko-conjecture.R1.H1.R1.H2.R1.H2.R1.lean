import OMAReductions.R_dales_zelazko_conjecture_R1_H1_R1_H2_R1
import Mathlib

/-!
# Reduction R1.H1.R1.H2.R1.H2.R1 of Dales–Żelazko conjecture (Sinclair–Tullo vs Non-Noetherian Split)

Credit: @faddat

Splits `R1.H1.R1.H2.R1.H2` (non-C* non-commutative semisimple Dales–Żelazko conjecture) into:
* `H1`: **Non-Commutative Semisimple Sinclair–Tullo Theorem (1974)** — every left-Noetherian
  semisimple unital complex Banach algebra is finite-dimensional over `ℂ`.
* `H2`: Remaining non-Noetherian non-C* non-commutative semisimple frontier (where a maximal
  non-finitely-generated closed left ideal `I ∈ 𝔐_∞(A)` is guaranteed to exist by Zorn's Lemma
  and Sinclair–Tullo Lemma 1).
-/

namespace OMA.R_dales_zelazko_conjecture_R1_H1_R1_H2_R1_H2_R1

/-- Non-commutative semisimple Sinclair–Tullo theorem (1974): every left-Noetherian semisimple
unital complex Banach algebra is finite-dimensional over `ℂ`. -/
def H1 : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    Ring.jacobson A = ⊥ → IsNoetherianRing A → Module.Finite ℂ A

/-- Non-Noetherian non-C* non-commutative semisimple Dales–Żelazko frontier. -/
def H2 : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    Ring.jacobson A = ⊥ →
    (∃ a b : A, a * b ≠ b * a) →
    (¬ ∃ (s : StarRing A), @CStarRing A _ s ∧ @StarModule ℂ A _ s.toStar _) →
    ¬ IsNoetherianRing A →
    (∀ M : Ideal A, M.IsMaximal → M.FG) → Module.Finite ℂ A

theorem main : H1 → H2 → OMA.R_dales_zelazko_conjecture_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 A _ _ _ hss hnc hnotcstar hDZ
  by_cases hnoeth : IsNoetherianRing A
  · exact h1 A hss hnoeth
  · exact h2 A hss hnc hnotcstar hnoeth hDZ

end OMA.R_dales_zelazko_conjecture_R1_H1_R1_H2_R1_H2_R1
