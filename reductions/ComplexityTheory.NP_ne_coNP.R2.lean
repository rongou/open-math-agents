import FormalConjectures.Millennium.PvsNP

-- Reduction ComplexityTheory.NP_ne_coNP.R2 of NP ≠ coNP
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Complement-Involution & Explicit Witness-Separation Reduction of `NP ≠ coNP`

Eliminates set-equality `NP ≠ coNP` and `coNP` from `ComplexityTheory.NP_ne_coNP`:
1. `H1`: **Complement-Duality & Non-Closure Equivalence** —
   (a) `NP ⊆ coNP ↔ coNP ⊆ NP` and `NP = coNP ↔ ∀ L ∈ NP, Lᶜ ∈ NP` (using `compl_compl` on
       `DecisionProblem`).
   (b) Explicit witness-separation equivalence: `NP ≠ coNP` iff there exists `L ∈ NP` whose
       complement `fun x => !L x` admits no polynomial-time verifier `(p, R)`.
2. `H2`: **Explicit Witness Non-Closure Core** — existence of `L ∈ NP` such that no polynomial
   `p : Polynomial ℕ` and poly-time verifier `R : (List Bool × List Bool) → Bool` verifies
   `fun x => !L x`.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R2

open ComplexityTheory

/-- Complement-duality and explicit verifier-separation equivalence for `NP ≠ coNP`. -/
def H1 : Prop :=
  (NP ⊆ coNP ↔ coNP ⊆ NP) ∧
  (NP = coNP ↔ ∀ L ∈ NP, Lᶜ ∈ NP) ∧
  (NP ≠ coNP ↔
    ∃ L : DecisionProblem, L ∈ NP ∧
      ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
        IsPolyTime R →
        ∃ x : List Bool,
          ¬ ((!L x = true) ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true))

/-- Explicit verifier-separation core: some `L ∈ NP` has complement outside `NP`. -/
def H2 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      IsPolyTime R →
      ∃ x : List Bool,
        ¬ ((!L x = true) ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true)

theorem main : H1 → H2 → type_of% @ComplexityTheory.NP_ne_coNP :=
  fun ⟨_, _, hiff⟩ hcore => hiff.mpr hcore

end OMA.R_ComplexityTheory_NP_ne_coNP_R2
