import Mathlib

/-!
# Time dilation and polynomial-time complexity

Source: https://math.stackexchange.com/questions/4973515/could-the-relativity-of-time-impact-the-p-vs-np-problem

The question asks whether a change of observer's clock can change the classes P and NP,
so that an NP-hard problem could become polynomial-time solvable in a different frame.
The answer explains that the formal complexity measure counts atomic Turing-machine steps.

We model a fixed clock-rate change by charging a positive real constant for each step
of the same machine. For every such constant, the class of languages with a polynomial-time
decider and the class of languages with a polynomial-time verifier and polynomial-length
certificates equal their respective classes with one unit charged per step. In particular,
the change preserves membership in P for every language, including NP-hard languages.
The model concerns a fixed clock rate and the same sequence of machine steps.
-/

namespace OMA.S_mse_4973515

open Turing

/-- A finite Turing machine computes the Boolean function within a polynomial bound on
elapsed time, where each machine step costs `rate` units. -/
def ClockPolytime {α : Type} (encode : α → List Bool) (rate : ℝ) (f : α → Bool) : Prop :=
  ∃ (machine : TM2ComputableAux Bool Bool) (bound : Polynomial ℕ),
    (∀ k, Finite (machine.tm.Γ k)) ∧
    ∀ a, ∃ run : TM2Outputs machine.tm
        ((encode a).map machine.inputAlphabet.symm)
        (some [machine.outputAlphabet.symm (f a)]),
      rate * (run.steps : ℝ) ≤ ((bound.eval (encode a).length : ℕ) : ℝ)

/-- Languages with a deterministic polynomial-time decider. -/
def P (rate : ℝ) : Set (Set (List Bool)) :=
  {L | ∃ decider : List Bool → Bool,
    ClockPolytime id rate decider ∧ ∀ x, x ∈ L ↔ decider x = true}

/-- Encode the input and certificate with a separator outside the binary alphabet.
The separator and the two possible symbols have fixed two-bit codes. -/
def encodePair (p : List Bool × List Bool) : List Bool :=
  p.1.flatMap (fun b => [false, b]) ++ [true, false] ++ p.2.flatMap (fun b => [false, b])

/-- Languages with a deterministic polynomial-time verifier and certificates of
polynomial length in the length of the input. -/
def NP (rate : ℝ) : Set (Set (List Bool)) :=
  {L | ∃ (verify : List Bool × List Bool → Bool) (bound : Polynomial ℕ),
    ClockPolytime encodePair rate verify ∧
    ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ bound.eval x.length ∧ verify (x, w) = true}

theorem main : ∀ rate : ℝ, 0 < rate → P rate = P 1 ∧ NP rate = NP 1 := by
  sorry

end OMA.S_mse_4973515
