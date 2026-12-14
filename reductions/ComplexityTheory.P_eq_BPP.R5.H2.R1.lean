import OMAReductions.R_ComplexityTheory_P_eq_BPP_R5

/-!
# Reduction ComplexityTheory.P_eq_BPP.R5.H2.R1: Adleman's union bound

`R5.H2` asks to decide in polynomial time every language `L` that has a polynomial-time
randomized verifier `R` with error at most `2 ^ (-(|x| + 2))` on each input `x`.

* `H1` (Adleman 1978, a union bound over the `2 ^ n` inputs of length `n`): for such `L`,
  `R` and every `n`, at least three quarters of the random strings `r` are correct on all
  inputs of length `n` at once: `R (y, r) = L y` for every `y` of length `n`. No machine
  enters this step; it is a count.
* `H2` (the open core): a language whose polynomial-time verifier has, at every length, a
  three-quarters-dense set of random strings each correct on all inputs of that length, is
  in `P`.

`H2` follows from `P = BPP` (a string correct on all inputs is correct on each one, so `L`
is in `BPP`), hence it is no stronger than the root; with `H1` and the proved `R5.H1` it is
equivalent to it. What the split changes is the shape of the randomness to remove: one
random string decides the whole length, which is the form in which `BPP ⊆ P/poly` is
proved.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R5_H2_R1

/-- Adleman's union bound: error at most `2 ^ (-(|x| + 2))` on every input gives, at every
length `n`, a three-quarters-dense set of random strings correct on all inputs of length
`n`. -/
def H1 : Prop :=
  ∀ (L : ComplexityTheory.DecisionProblem) (p : Polynomial ℕ)
    (R : (List Bool × List Bool) → Bool),
    (∀ x : List Bool,
      (2 ^ (x.length + 2) - 1) * 2 ^ p.eval x.length ≤
        2 ^ (x.length + 2) *
          (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
            R (x, List.ofFn r) = L x).card) →
    ∀ n : ℕ,
      3 * 2 ^ p.eval n ≤
        4 * (Finset.univ.filter fun r : Fin (p.eval n) → Bool =>
          ∀ y : Fin n → Bool, R (List.ofFn y, List.ofFn r) = L (List.ofFn y)).card

/-- The open core: a language with a polynomial-time verifier for which, at every length,
three quarters of the random strings are correct on all inputs of that length, is in
`P`. -/
def H2 : Prop :=
  ∀ L : ComplexityTheory.DecisionProblem,
    (∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      ComplexityTheory.IsPolyTime R ∧
      ∀ n : ℕ,
        3 * 2 ^ p.eval n ≤
          4 * (Finset.univ.filter fun r : Fin (p.eval n) → Bool =>
            ∀ y : Fin n → Bool, R (List.ofFn y, List.ofFn r) = L (List.ofFn y)).card) →
    L ∈ ComplexityTheory.P

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R5.H2 := by
  intro h1 h2 L hL
  obtain ⟨p, R, hR, hprom⟩ := hL
  exact h2 L ⟨p, R, hR, h1 L p R hprom⟩

end OMA.R_ComplexityTheory_P_eq_BPP_R5_H2_R1
