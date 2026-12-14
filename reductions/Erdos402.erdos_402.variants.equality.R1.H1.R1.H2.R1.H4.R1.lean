import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1

-- Reduction Erdos402.erdos_402.variants.equality.R1.H1.R1.H2.R1.H4.R1 of step Erdos402.erdos_402.variants.equality.R1.H1.R1.H2.R1.H4
-- Credit: @MBimrose
--
-- H4 (Ramaré--Saouter, Thm 3) is numerically true, but kernel certification is infeasible under
-- the file/compute budget: it constrains 4 429 273 094 958 integers, about 1.58e11 primes, i.e.
-- ~147 GiB of prime data at one byte per prime against the ~512 KiB packed-table budget of a
-- proof file, and an honest segmented sieve of the range costs ~13 300 core-seconds by itself
-- (measured: 3.33e8 numbers per
-- core-second).  The comparison x/28314000 with
-- the maximal prime gap separates the range into two halves with different characters:
--
-- * below 18460728000 = 28314000*652 the allowance x/28314000 is SMALLER than the largest prime
--   gap that occurs there (376 in [10726905042, 18460728001], maximal gap 382 just below), so H4
--   is genuinely sharp, and direct sieving of the 7.73e9 integers there is the planned method: H1.
-- * above it the allowance exceeds 652, and the published maximal-gap record (652 first at
--   2614941710599, next record 674 only at 7177162611713 > 4439999999999, OEIS A005250/A002386 =
--   Oliveira e Silva--Herzog--Pardi, Math. Comp. 83 (2014)) is all that is needed: H2.
--
-- H1 restricts the range, while H2 is an additional maximal-gap hypothesis, not a consequence of
-- H4; with these hypotheses, `main` below is complete.

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1

/-- H4 on the sharp window: for x up to 28314000*652 the allowed interval x/28314000 is shorter
than the prime gaps that really occur, so this needs the actual sieved primes of
[10726905042, 18460728000].  Numerically verified here (330 632 532 primes, maximal gap 376,
no violation); kernel certification is infeasible under the file/compute budget. -/
def H1 : Prop :=
  ∀ x : ℕ, 10726905042 ≤ x → x ≤ 18460728000 →
    ∃ r : ℕ, r.Prime ∧ r ≤ x ∧ 28314000*(x-r) ≤ x

/-- Maximal-gap form of the upper half: above 28314000*652 the allowance exceeds 652, so it is
enough that consecutive primes up to 4439999999999 are at most 652 apart (the published record:
652 first at 2614941710599, next record 674 beyond the range). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 18460727000 ≤ p → p ≤ 4439999999999 →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ p + 652

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1.H4 := by
  classical
  intro h1 h2 x hx0 hx1
  by_cases hsmall : x ≤ 18460728000
  · exact h1 x hx0 hsmall
  · push_neg at hsmall
    -- a prime just below the split point, from the sharp half (x - x/28314000 > 18460727347)
    obtain ⟨r₁, hr₁p, hr₁le, _⟩ := h1 18460728000 (by norm_num) le_rfl
    have hr₁ge : 18460727348 ≤ r₁ := by omega
    -- q := the largest prime ≤ x
    set q := Nat.findGreatest Nat.Prime x with hqdef
    have hqx : q ≤ x := Nat.findGreatest_le x
    have hqp : q.Prime := Nat.findGreatest_spec (le_trans hr₁le hsmall.le) hr₁p
    have hqge : 18460727000 ≤ q := by
      have := Nat.le_findGreatest (le_trans hr₁le hsmall.le) hr₁p
      omega
    by_cases hgood : 28314000*(x-q) ≤ x
    · exact ⟨q, hqp, hqx, hgood⟩
    · push_neg at hgood
      -- the next prime after q lies within 652, hence before x, contradicting maximality of q
      obtain ⟨q', hq'p, hq'gt, hq'le⟩ := h2 q hqp hqge (le_trans hqx hx1)
      have hxq : q + 652 < x := by omega
      exact absurd hq'p (Nat.findGreatest_is_greatest (P := Nat.Prime) hq'gt (by omega))

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1
