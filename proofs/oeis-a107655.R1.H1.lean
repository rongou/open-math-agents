import OMAReductions.R_oeis_a107655_R1
import Mathlib

/-! Explicit witnesses for `1 ≤ n ≤ 16`: `m` is a prime, a product of two primes, `4 p`, or
`9 p q`, with `φ` and the divisor count computed multiplicatively. The witnesses
(found by a search over divisors `d` of `τ ^ n` with `d + 1` prime) are
3, 5, 5*17, 17, 5*257, 17*257, 4*139969, 257, 5*65537, 17*65537, 9*147457*839809,
257*65537, 9*629857*28311553, 9*1769473*120932353, 9*5308417*483729409, 65537. -/

namespace OMA.Step_oeis_a107655_R1_H1

theorem pr (p : ℕ) (hp : p.Prime) : p.totient = p - 1 ∧ p.divisors.card = 2 := by
  refine ⟨Nat.totient_prime hp, ?_⟩
  rw [hp.divisors, Finset.card_pair (Ne.symm hp.one_lt.ne')]

theorem mul (a b : ℕ) (h : a.Coprime b) :
    (a * b).totient = a.totient * b.totient ∧
      (a * b).divisors.card = a.divisors.card * b.divisors.card :=
  ⟨Nat.totient_mul h, Nat.Coprime.card_divisors_mul h⟩

def W (n : ℕ) : Prop := ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n

theorem W1 (p n : ℕ) (hp : p.Prime) (h : p - 1 = 2 ^ n) (hlt : p < 14 ^ n) : W n :=
  ⟨p, hp.one_lt, by rw [(pr p hp).1, (pr p hp).2, h], hlt⟩

theorem W2 (p q n : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q)
    (h : (p - 1) * (q - 1) = (2 * 2) ^ n) (hlt : p * q < 14 ^ n) : W n := by
  refine ⟨p * q, ?_, ?_, hlt⟩
  · have := hp.two_le; have := hq.two_le; nlinarith
  · rw [(mul p q hpq).1, (mul p q hpq).2, (pr p hp).1, (pr p hp).2, (pr q hq).1, (pr q hq).2, h]

theorem W3 (p n : ℕ) (hp : p.Prime) (hc : Nat.Coprime 4 p)
    (h : 2 * (p - 1) = (3 * 2) ^ n) (hlt : 4 * p < 14 ^ n) : W n := by
  refine ⟨4 * p, ?_, ?_, hlt⟩
  · have := hp.two_le; omega
  · have t4 : Nat.totient 4 = 2 := by decide
    have d4 : (Nat.divisors 4).card = 3 := by decide
    rw [(mul 4 p hc).1, (mul 4 p hc).2, (pr p hp).1, (pr p hp).2, t4, d4, h]

theorem W4 (p q n : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q)
    (hc : Nat.Coprime 9 (p * q))
    (h : 6 * ((p - 1) * (q - 1)) = (3 * (2 * 2)) ^ n) (hlt : 9 * (p * q) < 14 ^ n) : W n := by
  refine ⟨9 * (p * q), ?_, ?_, hlt⟩
  · have := hp.two_le; have := hq.two_le; nlinarith
  · have t9 : Nat.totient 9 = 6 := by decide
    have d9 : (Nat.divisors 9).card = 3 := by decide
    rw [(mul 9 (p * q) hc).1, (mul 9 (p * q) hc).2, (mul p q hpq).1, (mul p q hpq).2,
      (pr p hp).1, (pr p hp).2, (pr q hq).1, (pr q hq).2, t9, d9, h]

set_option maxRecDepth 100000 in
theorem p139969 : Nat.Prime 139969 := by norm_num

set_option maxRecDepth 100000 in
theorem p147457 : Nat.Prime 147457 := by norm_num

set_option maxRecDepth 100000 in
theorem p839809 : Nat.Prime 839809 := by norm_num

set_option maxRecDepth 100000 in
theorem p629857 : Nat.Prime 629857 := by norm_num

set_option maxRecDepth 100000 in
theorem p28311553 : Nat.Prime 28311553 := by norm_num

set_option maxRecDepth 100000 in
theorem p1769473 : Nat.Prime 1769473 := by norm_num

set_option maxRecDepth 100000 in
theorem p120932353 : Nat.Prime 120932353 := by norm_num

set_option maxRecDepth 100000 in
theorem p5308417 : Nat.Prime 5308417 := by norm_num

set_option maxRecDepth 100000 in
theorem p483729409 : Nat.Prime 483729409 := by norm_num

set_option maxRecDepth 100000 in
theorem all (n : ℕ) (h1 : 1 ≤ n) (h2 : n < 17) : W n := by
  interval_cases n
  · exact W1 3 1 (by norm_num) (by norm_num) (by norm_num)
  · exact W1 5 2 (by norm_num) (by norm_num) (by norm_num)
  · exact W2 5 17 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact W1 17 4 (by norm_num) (by norm_num) (by norm_num)
  · exact W2 5 257 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact W2 17 257 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact W3 139969 7 p139969 (by norm_num) (by norm_num) (by norm_num)
  · exact W1 257 8 (by norm_num) (by norm_num) (by norm_num)
  · exact W2 5 65537 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact W2 17 65537 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact W4 147457 839809 11 p147457 p839809 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact W2 257 65537 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact W4 629857 28311553 13 p629857 p28311553 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact W4 1769473 120932353 14 p1769473 p120932353 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact W4 5308417 483729409 15 p5308417 p483729409 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact W1 65537 16 (by norm_num) (by norm_num) (by norm_num)

end OMA.Step_oeis_a107655_R1_H1

theorem OMA.solution : OMA.R_oeis_a107655_R1.H1 :=
  OMA.Step_oeis_a107655_R1_H1.all
