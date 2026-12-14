import FormalConjectures.ErdosProblems.«1160»

/-!
# Erdős Problem 1160: the asymptotic regime and the finite window

The conjecture says that `g n ≤ g (2 ^ m)` whenever `0 < n ≤ 2 ^ m`, where `g` counts the
finite groups of a given order up to isomorphism.

Pantelidakis (DPhil thesis, Oxford 2003) proved the odd `n` case for all `m ≥ 3619`. The
argument there is asymptotic: it controls the number of groups of order `n` through the
factorisation of `n` once `n` is allowed to grow with the bound. What is left over is a
finite window of exponents, `m < 3619`, where the inequality becomes a concrete, in
principle computable statement about the numbers of groups of small order.

This reduction states exactly those two pieces. `H1` is the asymptotic regime from
`m = 3619` on; `H2` is the finite window below it. Neither is proved here.
-/

namespace OMA.R_Erdos1160_erdos_1160_R3

open Erdos1160

/-- The asymptotic regime: the conjecture from `m = 3619` onwards. This is the range that the
published argument (Pantelidakis 2003, for odd `n`) reaches. -/
def H1 : Prop :=
  ∀ n m : ℕ, 3619 ≤ m → 0 < n → n ≤ 2 ^ m → g n ≤ g (2 ^ m)

/-- The finite window `m < 3619`. For each such `m` the inequality is a finite statement about
the numbers of groups of order at most `2 ^ m`, in principle decidable by enumerating
multiplication tables, although far too large to run here. -/
def H2 : Prop :=
  ∀ n m : ℕ, m < 3619 → 0 < n → n ≤ 2 ^ m → g n ≤ g (2 ^ m)

theorem main : H1 → H2 → type_of% @Erdos1160.erdos_1160 := by
  intro h1 h2 n m hn hnm
  by_cases hm : 3619 ≤ m
  · exact h1 n m hm hn hnm
  · exact h2 n m (by omega) hn hnm

end OMA.R_Erdos1160_erdos_1160_R3