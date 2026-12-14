import FormalConjectures.Millennium.PvsNP

/-!
# Exponential-Error Amplification Equivalence (`BPP_{2^{-(|x|+2)}} ⊆ P ⟹ P = BPP`)

Reduces `ComplexityTheory.P = ComplexityTheory.BPP` to deciding languages in
`BPP` with two-sided error at most `2 ^ (-(|x| + 2))` in polynomial time:

* `H1` (provable amplification equivalence): if every language with a polynomial-time
  randomized verifier achieving acceptance/agreement probability at least
  `1 - 2 ^ (-(|x| + 2))` is in `P`, then `P = BPP`.
* `H2` (open core): every language with a polynomial-time randomized verifier achieving
  error at most `2 ^ (-(|x| + 2))` lies in `P`.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R5

def H1 : Prop :=
  (∀ L : ComplexityTheory.DecisionProblem,
    (∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      ComplexityTheory.IsPolyTime R ∧
      ∀ x : List Bool,
        (2 ^ (x.length + 2) - 1) * 2 ^ p.eval x.length ≤
          2 ^ (x.length + 2) *
            (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
              R (x, List.ofFn r) = L x).card) →
    L ∈ ComplexityTheory.P) →
  ComplexityTheory.P = ComplexityTheory.BPP

def H2 : Prop :=
  ∀ L : ComplexityTheory.DecisionProblem,
    (∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      ComplexityTheory.IsPolyTime R ∧
      ∀ x : List Bool,
        (2 ^ (x.length + 2) - 1) * 2 ^ p.eval x.length ≤
          2 ^ (x.length + 2) *
            (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
              R (x, List.ofFn r) = L x).card) →
    L ∈ ComplexityTheory.P

theorem main : H1 → H2 → type_of% @ComplexityTheory.P_eq_BPP :=
  fun h1 h2 => h1 h2

end OMA.R_ComplexityTheory_P_eq_BPP_R5
