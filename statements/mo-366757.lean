import Mathlib

/-!
# Equidistribution of $\{\sqrt{p}: p \text{ primes }\}$ modulo 1

Source: https://mathoverflow.net/questions/366757
Credit: @aysms

The question asks to show that the square roots of the primes, taken in increasing order of the
primes ($\sqrt 2, \sqrt 3, \sqrt 5, \sqrt 7, \dots$), are equidistributed modulo 1. The poser's
route is Weyl's criterion together with Iwaniec and Kowalski, *Analytic Number Theory*, Chapter 13,
Exercise 2 (p. 348): for every real $\alpha \neq 0$,
$\sum_{n \le x} e(\alpha \sqrt n) \Lambda(n) \ll_\alpha x^{5/6} (\log x)^4$.
The claim itself is a classical theorem; it is stated here as the statement the question asks to
prove.

Conventions. The `n`-th prime, counted from `n = 0`, is `Nat.nth Nat.Prime n`, so the sequence is
`n ↦ √(Nat.nth Nat.Prime n)`. A real sequence `s` is equidistributed modulo 1 when, for every
closed subinterval `[c, d]` of `[0, 1]`, the proportion of indices `m < n` with
`Int.fract (s m) ∈ [c, d]` tends to `d - c` as `n → ∞`. This is the definition
`IsEquidistributedModuloOne` of formal-conjectures (`FormalConjecturesForMathlib`), restated here
over Mathlib alone.
-/

namespace OMA.S_mo_366757

open Filter Topology

open Classical in
/-- `s` is equidistributed modulo 1: for every closed interval `[c, d] ⊆ [0, 1]`, the proportion
of the first `n` terms whose fractional part lies in `[c, d]` tends to `d - c`. -/
def IsEquidistributedModOne (s : ℕ → ℝ) : Prop :=
  ∀ c d : ℝ, c ≤ d → Set.Icc c d ⊆ Set.Icc 0 1 →
    Tendsto
      (fun n : ℕ =>
        (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c d).card : ℝ) / n)
      atTop (𝓝 (d - c))

/-- The square roots of the primes, `√2, √3, √5, √7, ...`, are equidistributed modulo 1. -/
theorem main : IsEquidistributedModOne (fun n => Real.sqrt (Nat.nth Nat.Prime n)) := by
  sorry

end OMA.S_mo_366757
