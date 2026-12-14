import OMAReductions.R_ComplexityTheory_P_ne_NP_R6_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R6.H2.R1.H2.R1 of step ComplexityTheory.P_ne_NP.R6.H2.R1.H2
-- Credit: @Zauberio

/-!
# Meyer–Stockmeyer Upward Collapse Reduction for `Π₂ᵖ ⊈ Σ₂ᵖ`

We reduce the level-2 Polynomial Hierarchy separation `ComplexityTheory.P_ne_NP.R6.H2.R1.H2`
(`Π₂ᵖ ⊈ Σ₂ᵖ` in the concrete `ComplexityTheory.IsPolyTime` model) to the full
Polynomial Hierarchy non-collapse conjecture `PH ⊈ Σ₂ᵖ`, completing the classical
Karp–Lipton–Meyer–Stockmeyer chain (`NP ⊆ P/poly → Π₂ᵖ ⊆ Σ₂ᵖ → PH = Σ₂ᵖ`):

* `H1` (**Meyer–Stockmeyer Upward Collapse Theorem**, Meyer–Stockmeyer 1972; Stockmeyer 1976,
  Theorem 3.1; Arora–Barak Theorem 5.4): if `Π₂ᵖ ⊆ Σ₂ᵖ`, then every existential level `Σ_k^p`
  of the Polynomial Hierarchy (`k : ℕ`, defined recursively via the prefix-free linear-length
  pairing `pair a b = a.flatMap (fun bit => [true, bit]) ++ [false, false] ++ b`, matching
  `pairBits` in `proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean`) collapses into `Σ₂ᵖ`.
* `H2` (**Non-collapse of the Polynomial Hierarchy to `Σ₂ᵖ`**, `PH ⊈ Σ₂ᵖ`): there exist a
  level `k : ℕ` and a language `L ∈ Σ_k^p` that does not belong to `Σ₂ᵖ`.

`main` is the contrapositive: if `Π₂ᵖ ⊆ Σ₂ᵖ`, then `H1` collapses every `Σ_k^p` into `Σ₂ᵖ`,
contradicting `H2`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R1_H2_R1

open ComplexityTheory

/--
**H1 (Meyer–Stockmeyer Upward Collapse, `Π₂ᵖ ⊆ Σ₂ᵖ → PH ⊆ Σ₂ᵖ`)**:
if every language in `Π₂ᵖ` lies in `Σ₂ᵖ`, then for every level `k : ℕ` of the Polynomial
Hierarchy, every language in `Σ_k^p` lies in `Σ₂ᵖ`.
-/
def H1 : Prop :=
  let InSigma2 := fun (L : DecisionProblem) =>
    ∃ (p q : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool),
      IsPolyTime V ∧ ∀ x : List Bool, L x = true ↔
        ∃ y : List Bool, y.length ≤ p.eval x.length ∧
          ∀ z : List Bool, z.length ≤ q.eval x.length → V (x, y, z) = true
  let InPi2 := fun (L : DecisionProblem) =>
    ∃ (p q : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool),
      IsPolyTime V ∧ ∀ x : List Bool, L x = true ↔
        ∀ y : List Bool, y.length ≤ p.eval x.length →
          ∃ z : List Bool, z.length ≤ q.eval x.length ∧ V (x, y, z) = true
  let pair : List Bool → List Bool → List Bool := fun a b =>
    a.flatMap (fun bit => [true, bit]) ++ [false, false] ++ b
  let ph : ℕ → (DecisionProblem → Prop) × (DecisionProblem → Prop) :=
    Nat.rec (fun L => IsPolyTime L, fun L => IsPolyTime L) (fun _ ih =>
      (fun L => ∃ (p : Polynomial ℕ) (M : DecisionProblem), ih.2 M ∧ ∀ x : List Bool,
          L x = true ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧ M (pair x y) = true,
       fun L => ∃ (p : Polynomial ℕ) (M : DecisionProblem), ih.1 M ∧ ∀ x : List Bool,
          L x = true ↔ ∀ y : List Bool, y.length ≤ p.eval x.length → M (pair x y) = true))
  (∀ L : DecisionProblem, InPi2 L → InSigma2 L) →
  ∀ (k : ℕ) (L : DecisionProblem), (ph k).1 L → InSigma2 L

/--
**H2 (Non-collapse of the Polynomial Hierarchy to `Σ₂ᵖ`, `PH ⊈ Σ₂ᵖ`)**:
there exist a level `k : ℕ` and a decision problem `L ∈ Σ_k^p` that does not lie in `Σ₂ᵖ`.
-/
def H2 : Prop :=
  let InSigma2 := fun (L : DecisionProblem) =>
    ∃ (p q : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool),
      IsPolyTime V ∧ ∀ x : List Bool, L x = true ↔
        ∃ y : List Bool, y.length ≤ p.eval x.length ∧
          ∀ z : List Bool, z.length ≤ q.eval x.length → V (x, y, z) = true
  let pair : List Bool → List Bool → List Bool := fun a b =>
    a.flatMap (fun bit => [true, bit]) ++ [false, false] ++ b
  let ph : ℕ → (DecisionProblem → Prop) × (DecisionProblem → Prop) :=
    Nat.rec (fun L => IsPolyTime L, fun L => IsPolyTime L) (fun _ ih =>
      (fun L => ∃ (p : Polynomial ℕ) (M : DecisionProblem), ih.2 M ∧ ∀ x : List Bool,
          L x = true ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧ M (pair x y) = true,
       fun L => ∃ (p : Polynomial ℕ) (M : DecisionProblem), ih.1 M ∧ ∀ x : List Bool,
          L x = true ↔ ∀ y : List Bool, y.length ≤ p.eval x.length → M (pair x y) = true))
  ∃ (k : ℕ) (L : DecisionProblem), (ph k).1 L ∧ ¬ InSigma2 L

/--
Contrapositive of Meyer–Stockmeyer upward collapse: if some language in `PH` lies outside
`Σ₂ᵖ`, then `Π₂ᵖ ⊈ Σ₂ᵖ`.
-/
theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R1.H2 := by
  intro hCollapse ⟨k, L, hLk, hNotSig2⟩
  by_contra hNot
  dsimp only [OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R1.H2] at hNot
  push Not at hNot
  exact hNotSig2 (hCollapse hNot k L hLk)

end OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R1_H2_R1
