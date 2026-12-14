import Mathlib.Data.Set.Basic

/-!
# Non-uniform constant circuits decide every unary language while diagonalization defeats uniform enumerations

Source: https://mathoverflow.net/questions/59775 (question body and comment 1).
The question contrasts the fact that non-uniform circuit families (`P/poly`) can decide any
unary language `{1^n | n ∈ S}` (even an undecidable halting set) via 1-bit advice strings with
the fact that no uniform enumeration of deciders can solve its own diagonal halting language.
We formalize both halves:
(1) for every unary language `S : Set ℕ`, there exists a family of constant-size Boolean
circuits `C : (n : ℕ) → (Fin n → Bool) → Bool` (depending only on input length `n` via a 1-bit
advice `a : ℕ → Bool`) such that for every `n : ℕ` and input `x : Fin n → Bool`,
`C n x = true ↔ n ∈ S`;
(2) for any countable enumeration `f : ℕ → ℕ → Bool` of unary deciders, the diagonal language
`S_f := {n : ℕ | f n n = false}` is not decided by any machine in the enumeration
(`∀ e : ℕ, ∃ n : ℕ, ¬ (f e n = true ↔ n ∈ S_f)`).
Credit: @yhay81

Not stated here: philosophical discussion of the Church-Turing thesis or formal Turing-machine
definitions of `P/poly`.
-/

namespace OMA.S_mo_59775

theorem main :
    (∀ S : Set ℕ,
      ∃ (a : ℕ → Bool) (C : (n : ℕ) → (Fin n → Bool) → Bool),
        (∀ (n : ℕ) (x : Fin n → Bool), C n x = a n) ∧
        (∀ (n : ℕ) (x : Fin n → Bool), C n x = true ↔ n ∈ S)) ∧
    (∀ f : ℕ → ℕ → Bool,
      ∀ e : ℕ, ∃ n : ℕ, ¬ (f e n = true ↔ f n n = false)) := by
  sorry

end OMA.S_mo_59775
