import OMAStatements.S_oeis_a248516

-- Reduction oeis-a248516.R1 of A248516: n^2+1 divided by its largest prime factor.
-- Credit: @hafidh561
-- The target: every odd-indexed Fibonacci number `Nat.fib (2 * k + 1)` occurs as `a n` for some `n ≥ 1`.
-- This file proves the base cases `k ≤ 25` by explicit witnesses and reduces the rest to two tails
-- (even and odd `k`).  A witness is a pair `(n, q)` with `n ^ 2 + 1 = Nat.fib (2 * k + 1) * q`, `q` prime
-- and `Nat.fib (2 * k + 1) ≤ q`, so `q` is the largest prime factor of `n ^ 2 + 1` and `a n` is the
-- Fibonacci number.
--
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a248516_R1

open OMA.S_oeis_a248516

/-- The even-`k` tail beyond the computed range. -/
def H1 : Prop := ∀ k : ℕ, 25 < k → k % 2 = 0 → ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * k + 1)

/-- The odd-`k` tail beyond the computed range. -/
def H2 : Prop := ∀ k : ℕ, 25 < k → k % 2 = 1 → ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * k + 1)

/-- If `q` is prime and at least `F`, then `q` is the largest prime factor of `F * q`. -/
lemma sup_primeFactors_mul_prime {F q : ℕ} (hF : F ≠ 0) (hFq : F ≤ q) (hq : q.Prime) :
    (F * q).primeFactors.sup id = q := by
  refine le_antisymm ?_ ?_
  · rw [Finset.sup_le_iff]
    intro p hp
    rw [Nat.primeFactors_mul hF hq.ne_zero] at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact le_trans (Nat.le_of_mem_primeFactors hp) hFq
    · rw [hq.primeFactors] at hp
      simp only [Finset.mem_singleton] at hp
      exact le_of_eq hp
  · exact Finset.le_sup (f := id)
      (Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q F, mul_ne_zero hF hq.ne_zero⟩)

/-- The witness bridge: `n ^ 2 + 1 = F * q` with `q` prime and `F ≤ q` gives `a n = F`. -/
lemma a_of {n F q : ℕ} (hn : n ^ 2 + 1 = F * q) (hF : F ≠ 0) (hFq : F ≤ q)
    (hq : q.Prime) : a n = F := by
  unfold OMA.S_oeis_a248516.a
  rw [hn, sup_primeFactors_mul_prime hF hFq hq, Nat.mul_div_cancel F hq.pos]

set_option maxRecDepth 1000000 in
lemma w0 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 0 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have h := a_of (n := 1) (F := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w1 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 1 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have h := a_of (n := 3) (F := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w2 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 2 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  have h := a_of (n := 8) (F := 5) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w3 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 3 + 1) := by
  refine ⟨34, by norm_num, ?_⟩
  have h := a_of (n := 34) (F := 13) (q := 89) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w4 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 4 + 1) := by
  refine ⟨55, by norm_num, ?_⟩
  have h := a_of (n := 55) (F := 34) (q := 89) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w5 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 5 + 1) := by
  refine ⟨144, by norm_num, ?_⟩
  have h := a_of (n := 144) (F := 89) (q := 233) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w6 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 6 + 1) := by
  refine ⟨610, by norm_num, ?_⟩
  have h := a_of (n := 610) (F := 233) (q := 1597) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w7 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 7 + 1) := by
  refine ⟨987, by norm_num, ?_⟩
  have h := a_of (n := 987) (F := 610) (q := 1597) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w8 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 8 + 1) := by
  refine ⟨12166, by norm_num, ?_⟩
  have h := a_of (n := 12166) (F := 1597) (q := 92681) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w9 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 9 + 1) := by
  refine ⟨10946, by norm_num, ?_⟩
  have h := a_of (n := 10946) (F := 4181) (q := 28657) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w10 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 10 + 1) := by
  refine ⟨17711, by norm_num, ?_⟩
  have h := a_of (n := 17711) (F := 10946) (q := 28657) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w11 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 11 + 1) := by
  refine ⟨275624, by norm_num, ?_⟩
  have h := a_of (n := 275624) (F := 28657) (q := 2650961) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w12 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 12 + 1) := by
  refine ⟨196418, by norm_num, ?_⟩
  have h := a_of (n := 196418) (F := 75025) (q := 514229) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w13 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 13 + 1) := by
  refine ⟨317811, by norm_num, ?_⟩
  have h := a_of (n := 317811) (F := 196418) (q := 514229) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w14 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 14 + 1) := by
  refine ⟨3917414, by norm_num, ?_⟩
  have h := a_of (n := 3917414) (F := 514229) (q := 29842993) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w15 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 15 + 1) := by
  refine ⟨19679806, by norm_num, ?_⟩
  have h := a_of (n := 19679806) (F := 1346269) (q := 287680073) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w16 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 16 + 1) := by
  refine ⟨33899511, by norm_num, ?_⟩
  have h := a_of (n := 33899511) (F := 3524578) (q := 326046649) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w17 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 17 + 1) := by
  refine ⟨107205002, by norm_num, ?_⟩
  have h := a_of (n := 107205002) (F := 9227465) (q := 1245511357) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w18 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 18 + 1) := by
  refine ⟨1319452470, by norm_num, ?_⟩
  have h := a_of (n := 1319452470) (F := 24157817) (q := 72065899853) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w19 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 19 + 1) := by
  refine ⟨165580141, by norm_num, ?_⟩
  have h := a_of (n := 165580141) (F := 63245986) (q := 433494437) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w20 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 20 + 1) := by
  refine ⟨267914296, by norm_num, ?_⟩
  have h := a_of (n := 267914296) (F := 165580141) (q := 433494437) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w21 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 21 + 1) := by
  refine ⟨1134903170, by norm_num, ?_⟩
  have h := a_of (n := 1134903170) (F := 433494437) (q := 2971215073) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w22 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 22 + 1) := by
  refine ⟨1836311903, by norm_num, ?_⟩
  have h := a_of (n := 1836311903) (F := 1134903170) (q := 2971215073) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w23 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 23 + 1) := by
  refine ⟨64231828436, by norm_num, ?_⟩
  have h := a_of (n := 64231828436) (F := 2971215073) (q := 1388565850289) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w24 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 24 + 1) := by
  refine ⟨51479979270, by norm_num, ?_⟩
  have h := a_of (n := 51479979270) (F := 7778742049) (q := 340696252549) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

set_option maxRecDepth 1000000 in
lemma w25 : ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * 25 + 1) := by
  refine ⟨134776335469, by norm_num, ?_⟩
  have h := a_of (n := 134776335469) (F := 20365011074) (q := 891954369013) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [Nat.fib]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248516.main := by
  intro h1 h2 k
  by_cases hk : k ≤ 25
  · interval_cases k
    · exact w0
    · exact w1
    · exact w2
    · exact w3
    · exact w4
    · exact w5
    · exact w6
    · exact w7
    · exact w8
    · exact w9
    · exact w10
    · exact w11
    · exact w12
    · exact w13
    · exact w14
    · exact w15
    · exact w16
    · exact w17
    · exact w18
    · exact w19
    · exact w20
    · exact w21
    · exact w22
    · exact w23
    · exact w24
    · exact w25
  · simp only [not_le] at hk
    by_cases he : k % 2 = 0
    · exact h1 k hk he
    · have hk1 : k % 2 = 1 := by
        have h := Nat.mod_two_eq_zero_or_one k
        omega
      exact h2 k hk hk1

end OMA.R_oeis_a248516_R1
