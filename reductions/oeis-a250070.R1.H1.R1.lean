import OMAReductions.R_oeis_a250070_R1

-- Reduction oeis-a250070.R1.H1.R1 of step oeis-a250070.R1.H1
-- Credit: @MBimrose

/-!
# Split reduction of `H1` for A250070: the `p^m * q` family versus everything else

`OMA.R_oeis_a250070_R1.H1` says: a least term `2^a * u` with `u` odd and `2^(a+1) < u` is
single-part (`SinglePart` = no interior leg of the width sequence vanishes).  This reduction
splits that statement by the *shape of the odd part*:

* `H1` — the case `u = p^m * q` with `p < q` primes and `m ≥ 1` (a prime power times a larger
  prime);
* `H2` — every other odd `u` (prime powers, three or more distinct prime factors, ...).

The split is exhaustive by classical logic (`main` case-splits on whether `u` has the `p^m * q`
shape), so `H1` follows from `H1 ∧ H2`.  Nothing analytic is hidden here: this file is pure
plumbing, one case split, and both sides are *isolated* open statements that can be attacked
separately.

Why this split: `H1a` is already proved sorry-free as
`prime_power_times_prime_h1` in the machine-checked draft `NL4_all.lean` (1354 lines, no
`sorry`, axioms `[propext, Classical.choice, Quot.sound]`), whose statement is `H1` below verbatim,
so `H1` only needs an independently written, appropriately attributed formalization.  `H2` is
the honest residual: by the divisor-count ladder (`H1` holds whenever `τ(u) ≤ 8`, and with widths
`9..11` swept, whenever `τ(u) ≤ 11`) a counterexample to `H2` must have `τ(u) ≥ 12`; the
`p^m * q` shape is excluded by definition.
-/

open OMA.S_oeis_a250070

namespace OMA.R_oeis_a250070_R1_H1_R1

open OMA.R_oeis_a250070_R1

/-- **The `p^m * q` side of `H1`.**  Verbatim the statement of
`prime_power_times_prime_h1` of the machine-checked draft `NL4_all.lean`, which proves it
sorry-free. -/
def H1 : Prop :=
  ∀ n a m p q : ℕ, 1 ≤ n → 1 ≤ m → p.Prime → q.Prime → p < q →
    Odd (p ^ m * q) → 2 ^ (a + 1) < p ^ m * q → IsTerm n (2 ^ a * (p ^ m * q)) →
      SinglePart (2 ^ a * (p ^ m * q))

/-- **Everything else**: odd parts that are not `p^m * q` for primes `p < q` and `m ≥ 1`
(this includes all prime powers `p^m`, and all `u` with at least three distinct prime factors). -/
def H2 : Prop :=
  ∀ n a u : ℕ, 1 ≤ n → Odd u → 2 ^ (a + 1) < u →
    (∀ m p q : ℕ, 1 ≤ m → p.Prime → q.Prime → p < q → u ≠ p ^ m * q) →
      IsTerm n (2 ^ a * u) → SinglePart (2 ^ a * u)

theorem main : H1 → H2 → OMA.R_oeis_a250070_R1.H1 := by
  intro ha hb n a u hn huo hbig ht
  by_cases hshape : ∃ m p q : ℕ, 1 ≤ m ∧ p.Prime ∧ q.Prime ∧ p < q ∧ u = p ^ m * q
  · obtain ⟨m, p, q, hm, hp, hq, hpq, rfl⟩ := hshape
    exact ha n a m p q hn hm hp hq hpq huo hbig ht
  · refine hb n a u hn huo hbig
      (fun m p q hm hp hq hpq he => hshape ⟨m, p, q, hm, hp, hq, hpq, he⟩) ht

end OMA.R_oeis_a250070_R1_H1_R1
