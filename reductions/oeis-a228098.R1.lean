import OMAStatements.S_oeis_a228098

-- Reduction oeis-a228098.R1 of A228098: primes r > prime(n) with prime(n) * r < prime(n+1)^2.
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A228098 from a bound on prime gaps

Write `p = prime n`, `q = prime (n + 1)` and `g = q - p`. Both parts of the statement follow from
the single inequality `g ^ 2 < 2 * p` for consecutive primes `p < q` with `p ≠ 7`.

* The second part is that inequality.
* For the first part let `r > p` be prime. There is no prime strictly between `p` and `q`, so
  `r ≥ q`. If `r ≤ q + g = p + 2 g` then `p r ≤ p ^ 2 + 2 p g < q ^ 2`. Conversely, for odd `p` the
  number `p + 2 g + 1` is even, so a prime `r > q + g` is at least `p + 2 g + 2`, and then
  `p r ≥ p ^ 2 + 2 p g + 2 p > q ^ 2` because `g ^ 2 < 2 p`. Hence the primes counted by `a n` are
  exactly the primes in `[q, q + g]`. The case `p = 2` is checked directly.

The gap bound is split at `10 ^ 6` exactly as in the reductions `oeis-a063535.R1` and
`oeis-a362527.R1`: `H2` is a finite verification, `H1` is the open tail (it would follow from
Cramér's conjecture). The primes `2, 3, 5` are checked directly.
-/

namespace OMA.R_oeis_a228098_R1

open OMA.S_oeis_a228098

/-- Open tail: the gap after a prime `p ≥ 10 ^ 6` is less than `sqrt (2 p)`. -/
def H1 : Prop := ∀ k : ℕ, 10 ^ 6 ≤ Nat.nth Nat.Prime k →
  (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) ^ 2 < 2 * Nat.nth Nat.Prime k

/-- Finite range: the gap after a prime `11 ≤ p < 10 ^ 6` is less than `sqrt (2 p)`. -/
def H2 : Prop := ∀ k : ℕ, 11 ≤ Nat.nth Nat.Prime k → Nat.nth Nat.Prime k < 10 ^ 6 →
  (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) ^ 2 < 2 * Nat.nth Nat.Prime k

lemma key (p q r : ℕ) (hpq : p < q) (hp : Odd p) (hg : (q - p) ^ 2 < 2 * p) (hr : r.Prime)
    (hnext : p < r → q ≤ r) :
    (p < r ∧ r < q ^ 2) ∧ p * r < q ^ 2 ↔ q ≤ r ∧ r ≤ q + (q - p) := by
  obtain ⟨g, rfl⟩ : ∃ g, q = p + g := ⟨q - p, by omega⟩
  have e : p + g - p = g := by omega
  rw [e] at hg ⊢
  have hg0 : 0 < g := by omega
  have hp1 : 1 ≤ p := hp.pos
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    refine ⟨hnext h1, ?_⟩
    by_contra hc
    rw [not_le] at hc
    have hne : r ≠ p + 2 * g + 1 := by
      rintro rfl
      obtain ⟨m, rfl⟩ := hp
      have h2 : (2 : ℕ) ∣ 2 * m + 1 + 2 * g + 1 := ⟨m + g + 1, by ring⟩
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h2
      omega
    have hr2 : p + 2 * g + 2 ≤ r := by omega
    nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by omega, by nlinarith⟩, by nlinarith⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228098.main := by
  intro h1 h2
  have inf := Nat.infinite_setOfPred_prime
  have gapb : ∀ k : ℕ, Nat.nth Nat.Prime k ≠ 7 →
      (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) ^ 2 < 2 * Nat.nth Nat.Prime k := by
    intro k h7
    rcases Nat.lt_or_ge (Nat.nth Nat.Prime k) 11 with h | h
    · have hk : k < 4 := by
        by_contra hc
        have : Nat.nth Nat.Prime 4 ≤ Nat.nth Nat.Prime k := Nat.nth_monotone inf (not_lt.mp hc)
        rw [Nat.nth_prime_four_eq_eleven] at this
        omega
      interval_cases k <;>
        simp [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
          Nat.nth_prime_three_eq_seven] at h7 ⊢
    · rcases Nat.lt_or_ge (Nat.nth Nat.Prime k) (10 ^ 6) with hl | hl
      · exact h2 k h hl
      · exact h1 k hl
  refine ⟨fun n hn hn4 => ?_, fun n hn h7 => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h7 : Nat.nth Nat.Prime k ≠ 7 := by
      intro h
      have : k = 3 := Nat.nth_injective inf (h.trans Nat.nth_prime_three_eq_seven.symm)
      omega
    have hg := gapb k h7
    unfold a a' gap prime
    simp only [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.nth_prime_zero_eq_two, zero_add, Nat.nth_prime_one_eq_three]
      decide
    · have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
        Nat.nth_strictMono inf (Nat.lt_succ_self k)
      have hpp : (Nat.nth Nat.Prime k).Prime := Nat.prime_nth_prime k
      have hodd : Odd (Nat.nth Nat.Prime k) := by
        refine hpp.odd_of_ne_two fun h => ?_
        have : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime k := Nat.nth_strictMono inf hk
        rw [Nat.nth_prime_zero_eq_two] at this
        omega
      have hnext : ∀ r : ℕ, r.Prime → Nat.nth Nat.Prime k < r → Nat.nth Nat.Prime (k + 1) ≤ r := by
        intro r hr hlt'
        rw [← Nat.nth_count hr] at hlt' ⊢
        exact Nat.nth_monotone inf ((Nat.nth_strictMono inf).lt_iff_lt.mp hlt')
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc]
      constructor
      · rintro ⟨hA, hr, hB⟩
        exact ⟨(key _ _ r hlt hodd hg hr (hnext r hr)).mp ⟨hA, hB⟩, hr⟩
      · rintro ⟨hA, hr⟩
        have := (key _ _ r hlt hodd hg hr (hnext r hr)).mpr hA
        exact ⟨this.1, hr, this.2⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    unfold gap prime at *
    simp only [Nat.add_sub_cancel] at h7 ⊢
    exact gapb k h7

end OMA.R_oeis_a228098_R1
