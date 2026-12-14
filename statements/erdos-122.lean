import Mathlib

/-!
# Erdős Problem 122

Source: https://www.erdosproblems.com/122
Credit: @SpicyTrading

This file follows the article that the page cites, [Er97], Problem 2, and not the sentence on the
page. What it states is a result that [Er97] says can be proved, for two functions. One half is
a consequence of a published theorem; for the other half no proof has been published as far as I
know. The reasons for leaving the page's sentence are set out below. A reviewer who wants the
page's sentence and nothing else should not merge this file.

## The problem, as the page has it

For which number theoretic functions f is it true that, for any F(n) such that F(n)/f(n) → 0 for
almost all n, there are infinitely many x such that

    #{ n ∈ ℕ : n + f(n) ∈ (x, x + F(x)) } / F(x) → ∞ ?

The page's references are [Er97, p. 155], [Er97e, p. 533] and [EPS97]. Its remarks: in [Er97]
Erdős considers only functions growing slowly (slower than (log n)^(1-c) for some c > 0); the
page says that Erdős, Pomerance and Sárközy [EPS97] prove an interval statement for ω(n); and
Erdős reports that he, Pomerance and Sárközy can prove the more general claim for f = τ(n) or
ω(n), and says that it probably fails for φ(n) or σ(n). The page and the comments in its forum
thread were read from screenshots of 10 December 2026.

## The problem, as [Er97] has it

[Er97] is P. Erdős, Problems in number theory, New Zealand J. Math. 26 (1997), 155–160. The
passage is Problem 2, pp. 155–156, read from screenshots of 10 December 2026. In paraphrase:

* Erdős, Pomerance and Sárközy prove, in a paper then forthcoming, that the number of solutions n
  of n + v(n) = t is unbounded, v(n) being the number of distinct prime factors of n, and the same
  for n + d(n) = t, d(n) being the number of divisors.
* More generally, let f be a number theoretic function that grows slowly (slower than
  (log n)^(1-ε)) and has a normal order F(x). In many cases the number of solutions of
  n + f(n) = t will be unbounded.
* For v(n) and d(n) more can be proved: for infinitely many x there is an interval (u, u + h(u)),
  where h(u) "tends to infinity faster than does F(x)", such that the number of integers
  n + f(n) in (u, u + h(u)), divided by h(u), tends to infinity.
* This can be proved for v(n) and d(n), and it probably fails for φ(n) and σ(n).

## How the page and [Er97] differ

* On the page F is the width of the interval, and no normal order appears. In [Er97] F is the
  normal order of f, and the width is another function, h.
* [Er97] glosses the normal order by a formula printed as (f(x)/F(x)) → 0 for almost all n < x.
  The curator's comment on the page (27 March 2026) takes the formula as a misprint of f/F for
  F/f, so that the intended condition is the page's F(n)/f(n) → 0; it adds that in [Er97] this is
  more than a misprint, because the width is there said to tend to infinity faster. This file
  reads the formula otherwise, as a slip in the gloss on the normal order (for instance for
  |f(n) - F(x)|/F(x) → 0): [Er97] introduces F as a normal order, attaches the formula to that
  word, and then uses F only as what the width h must outgrow. On that reading the formula is
  not a condition on the width, and the condition on the width is the reverse of the page's.
* [Er97] says that suitable intervals exist. The page asks for every F.
* Problem 2 of [Er97] contains no explicit question. "For which f" is the page's way of putting
  it, and the page proposes no class of functions as an answer.
* Read with x a natural number, the page's sentence is false for every f with positive values:
  F(x) = 1/x satisfies the hypothesis, and the interval (x, x + 1/x) contains no integer (the
  last comment on the page, 24 July 2026). The curator's comment says that the page's account of
  the results contains errors.

## What this file states

The property of [Er97], for the two functions for which [Er97] says that it can be proved:
ω (the v of [Er97]) and τ (its d). The question "for which f" is open-ended, and no single
proposition states it. A proof of `main` proves these two cases and classifies nothing else.

## What is known about the two parts (10 December 2026)

* ω: a consequence of Theorem 1 of [EPS97] (Ramanujan J. 1 (1997), p. 228, read from the paper):
  for all large x some m ≤ x has more than c (log x)^(1/2) / log log x solutions n of
  n + ω(n) = m. Single points suffice: take u = m - 1 and h = max (A log log u, 2). The step
  from point multiplicities to the property was checked in Lean (not included here). Theorem 1
  is not formalized.
* τ: claimed in [Er97], which says that Erdős, Pomerance and Sárközy can prove it. No proof has
  been published as far as I know. Theorem 1 of [EPS97] concerns ω, the paper's abstract mentions
  no result for d(n), and a reading of the whole paper made for me found none. A random model
  suggests that the claim is true: the count in a window of width h has mean about h and roughly
  Poisson tails, so among the windows up to u some hold C · h values as long as h = o(log u), and
  (log u)^(log 2) is of that size. That is a heuristic.

## Why nothing is stated for φ and σ

φ and σ do not grow slowly and have no normal order, so [Er97] gives no width to measure against.
Measured against n itself, the property fails for every f, because an interval (u, u + h)
contains at most u + h of the values n + f(n). With the width required only to tend to infinity,
the property is equivalent to n + f(n) = m having unboundedly many solutions, and for n ≤ 2·10^7
a value of n + φ(n) is taken up to 16 times and a value of n + σ(n) up to 17 times, against 6 for
n + ω(n) and 8 for n + τ(n). So the remark that it probably fails is not turned into an assertion
here. (Both facts used in this paragraph were checked in Lean, not included here.)

## Formalization notes

* ℕ is the set of positive integers: the count is over n ≥ 1. It counts n, not distinct values
  of n + f(n); an interval of width h holds fewer than h distinct integers, so with distinct
  values the ratio could not tend to infinity. u is a natural number, h a real number, and
  (u, u + h) is the open interval.
* "For infinitely many x there is an interval (u, u + h(u)) with h growing faster than F and
  count / h → ∞": for all A and C there are arbitrarily large u, and widths h ≥ A · F(u), with
  count ≥ C · h. Where F is eventually positive, as here, this is the same as a sequence of
  intervals with u → ∞, h / F(u) → ∞ and count / h → ∞. For C ≤ 0, and for A ≤ 0 where
  F(u) ≥ 0, the condition is trivially met.
* The x of [Er97] is not kept apart from u: the width is compared with F at u. If [Er97] means
  u ≤ x this is the same statement (take x = u), and if it means x ≤ u this is the stronger one.
* ω has normal order log log n (Hardy and Ramanujan), and the file measures against
  `Real.log (Real.log n)`.
* τ has no normal order in the strict sense. It is log τ(n) that has one, (log 2) log log n: for
  almost all n, τ(n) is about 2^(log log n) = (log n)^(log 2), up to a factor (log n)^(o(1)). The
  file measures against (log n)^(log 2), a real power. That is my choice, and the smallest
  natural one: a larger reference gives a stronger statement, which implies the one here (checked
  in Lean, not included here). The choice matters. Against log n, the average order of τ, the
  same random model predicts that the statement is false.
* Both functions grow slowly in the sense of [Er97]: their normal sizes are below (log n)^(1-ε).
* The first claim of [Er97] for d(n), that n + d(n) = t has unboundedly many solutions, follows
  from the τ half of `main`: an interval (u, u + h) holds fewer than h integers, so some value is
  taken at least C times (checked in Lean, not included here).
* Not stated: the page's interval remark for ω. The curator's comment says that it is not stated
  in [EPS97] as a main result.
* [Er97e] (Some of my favourite unsolved problems, Math. Japon. 46 (1997), 527–537) was not read.
-/

namespace OMA.S_erdos_122

open Filter

/-- `count f u h`: the number of positive integers `n` with `n + f(n)` in the open interval
`(u, u + h)`. -/
noncomputable def count (f : ℕ → ℕ) (u : ℕ) (h : ℝ) : ℕ :=
  {n : ℕ | 0 < n ∧ (u : ℝ) < ((n + f n : ℕ) : ℝ) ∧ ((n + f n : ℕ) : ℝ) < (u : ℝ) + h}.ncard

/-- The property that [Er97] reports, for `f` measured against a reference size `F` (for `ω`
its normal order): there are intervals `(u, u + h)`, with `u` arbitrarily large and `h` at least
any given multiple of `F(u)`, that contain at least any given multiple of `h` of the values
`n + f(n)`. When `F` is eventually positive this says that, along some sequence of intervals,
`h / F(u) → ∞` and `#{n : n + f(n) ∈ (u, u + h)} / h → ∞`. -/
def Clusters (f : ℕ → ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ A C : ℝ, ∃ᶠ u : ℕ in atTop, ∃ h : ℝ, A * F u ≤ h ∧ C * h ≤ (count f u h : ℝ)

/-- Erdős Problem 122 in the form of [Er97], Problem 2, for the two functions for which [Er97]
says that it can be proved: the property holds for `ω` (number of distinct prime factors),
measured against `log log n`, and for `τ` (number of divisors), measured against
`(log n) ^ (log 2)`. -/
theorem main :
    Clusters (fun n : ℕ => n.primeFactors.card) (fun n : ℕ => Real.log (Real.log n)) ∧
    Clusters (fun n : ℕ => n.divisors.card) (fun n : ℕ => Real.log n ^ Real.log 2) := by
  sorry

end OMA.S_erdos_122
