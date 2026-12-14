import FormalConjectures.ErdosProblems.«242»

/-!
Reduction of Schinzel's generalisation of Erdős 242 (Erdős–Straus) by the size of the numerator `a`.
Credit: @bigdegenenergy.

* H1 (provable now): the classical cases `a ∈ {1, 2, 3}`. Explicit identities:
  `1/n = 1/(2n) + 1/(3n) + 1/(6n)`, `2/n = 1/n + 1/(n+1) + 1/(n(n+1))` (n ≥ 2),
  and for `a = 3` a case split on `n mod 3` (n = 3m: reduce to the `a = 1` identity with `m`;
  otherwise subtract `1/⌈n/3⌉` and split the remaining `2/N` as above).
* H2 (open): the case `a = 4`, i.e. Erdős–Straus for all sufficiently large `n`.
* H3 (open): the remaining numerators `a ≥ 5`.

Combination: for `0 < a`, either `a ≤ 3`, `a = 4`, or `5 ≤ a`.
-/

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R3

def H1 : Prop :=
  ∀ a : ℕ, 0 < a → a ≤ 3 → ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / n : ℚ) = 1 / x + 1 / y + 1 / z

def H2 : Prop :=
  ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      ((4 : ℕ) / n : ℚ) = 1 / x + 1 / y + 1 / z

def H3 : Prop :=
  ∀ a : ℕ, 5 ≤ a → ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / n : ℚ) = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 → H3 → type_of% @Erdos242.erdos_242.variants.schinzel_generalization := by
  intro h1 h2 h3 a ha
  rcases Nat.lt_or_ge a 4 with h | h
  · exact h1 a ha (by omega)
  · rcases Nat.lt_or_ge a 5 with h' | h'
    · have : a = 4 := by omega
      subst this
      exact h2
    · exact h3 a h'

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R3
