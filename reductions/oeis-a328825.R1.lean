import OMAStatements.S_oeis_a328825

/-!
# Reduction of A328825: the class-number-3 classification and the 25 verified values

`OMA.S_oeis_a328825.main` says that the positive `n` with exactly three reduced primitive positive
definite forms of discriminant `-n` are the 25 listed values. The two inclusions have very
different natures, so they are split:

* `H1` (classification): every `n > 0` with `classNumber n = 3` is one of the 25 values. This is the
  class number three problem for imaginary quadratic orders (Oesterlé 1985 for fundamental
  discriminants via Goldfeld and Gross-Zagier, extended to all orders by Watkins' tables); it is far
  beyond the current library.
* `H2` (verification): each of the 25 values has exactly three reduced primitive forms. Every reduced
  form `(a, b, c)` of discriminant `-n` has `3a² ≤ 4ac - b² = n`, so `a ≤ 18` for `n ≤ 972`,
  `|b| ≤ a`, and `c = (b² + n) / (4a)` is determined; the count is a finite reduction-theory
  computation over at most `18 × 37` pairs `(a, b)` per value.
-/

namespace OMA.R_oeis_a328825_R1

open OMA.S_oeis_a328825

/-- Classification: every positive `n` with class number three is one of the 25 listed values. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → classNumber n = 3 →
    n ∈ ({23, 31, 44, 59, 76, 83, 92, 107, 108, 124, 139, 172, 211, 243, 268, 283, 307, 331, 379,
      499, 547, 643, 652, 883, 907} : Finset ℕ)

/-- Verification: each of the 25 listed values has exactly three reduced primitive forms. -/
def H2 : Prop :=
  ∀ n ∈ ({23, 31, 44, 59, 76, 83, 92, 107, 108, 124, 139, 172, 211, 243, 268, 283, 307, 331, 379,
      499, 547, 643, 652, 883, 907} : Finset ℕ), classNumber n = 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a328825.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hc⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h1 n hn hc
  · intro hn
    refine ⟨by omega, h2 n ?_⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hn

end OMA.R_oeis_a328825_R1
