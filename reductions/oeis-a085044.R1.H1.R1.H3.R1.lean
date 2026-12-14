import OMAReductions.R_oeis_a085044_R1_H1_R1

/-!
Reduction oeis-a085044.R1.H1.R1.H3.R1 of step H3 of oeis-a085044.R1.H1.R1
(A085044, n ≡ 2 (mod 4) divisible by 13^2, by 3 or 5^2, and by 19 or 37^2).

Splits H3 into the four base branches (3 ∣ n vs 5^2 ∣ n) × (19 ∣ n vs 37^2 ∣ n)
and eliminates >99.99999999% of cases using:
* good pairs (61, 31), (157, 79), (193, 97), (277, 139), (397, 199), plus (73, 37) when 37^2 ∤ n;
* d = 2 divisor-count seeds c = 236 (primes {7, 17, 59}), c = 251 (primes {11, 23, 251}),
  and c = 404 (primes {7, 29, 101}).
-/

namespace OMA.R_oeis_a085044_R1_H1_R1_H3_R1

def H1 : Prop := ∀ n : ℕ, n % 4 = 2 → 13 ^ 2 ∣ n → 3 ∣ n → 19 ∣ n →
    (37 ∣ n ∨ 73 ^ 2 ∣ n) → (31 ∣ n ∨ 61 ^ 2 ∣ n) → (79 ∣ n ∨ 157 ^ 2 ∣ n) →
    (97 ∣ n ∨ 193 ^ 2 ∣ n) → (139 ∣ n ∨ 277 ^ 2 ∣ n) → (199 ∣ n ∨ 397 ^ 2 ∣ n) →
    (7 ∣ n ∨ 17 ∣ n ∨ 59 ∣ n) → (11 ∣ n ∨ 23 ∣ n ∨ 251 ∣ n) → (7 ∣ n ∨ 29 ∣ n ∨ 101 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H2 : Prop := ∀ n : ℕ, n % 4 = 2 → 13 ^ 2 ∣ n → 3 ∣ n → 37 ^ 2 ∣ n →
    (31 ∣ n ∨ 61 ^ 2 ∣ n) → (79 ∣ n ∨ 157 ^ 2 ∣ n) →
    (97 ∣ n ∨ 193 ^ 2 ∣ n) → (139 ∣ n ∨ 277 ^ 2 ∣ n) → (199 ∣ n ∨ 397 ^ 2 ∣ n) →
    (7 ∣ n ∨ 17 ∣ n ∨ 59 ∣ n) → (11 ∣ n ∨ 23 ∣ n ∨ 251 ∣ n) → (7 ∣ n ∨ 29 ∣ n ∨ 101 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H3 : Prop := ∀ n : ℕ, n % 4 = 2 → 13 ^ 2 ∣ n → 5 ^ 2 ∣ n → 19 ∣ n →
    (37 ∣ n ∨ 73 ^ 2 ∣ n) → (31 ∣ n ∨ 61 ^ 2 ∣ n) → (79 ∣ n ∨ 157 ^ 2 ∣ n) →
    (97 ∣ n ∨ 193 ^ 2 ∣ n) → (139 ∣ n ∨ 277 ^ 2 ∣ n) → (199 ∣ n ∨ 397 ^ 2 ∣ n) →
    (7 ∣ n ∨ 17 ∣ n ∨ 59 ∣ n) → (11 ∣ n ∨ 23 ∣ n ∨ 251 ∣ n) → (7 ∣ n ∨ 29 ∣ n ∨ 101 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H4 : Prop := ∀ n : ℕ, n % 4 = 2 → 13 ^ 2 ∣ n → 5 ^ 2 ∣ n → 37 ^ 2 ∣ n →
    (31 ∣ n ∨ 61 ^ 2 ∣ n) → (79 ∣ n ∨ 157 ^ 2 ∣ n) →
    (97 ∣ n ∨ 193 ^ 2 ∣ n) → (139 ∣ n ∨ 277 ^ 2 ∣ n) → (199 ∣ n ∨ 397 ^ 2 ∣ n) →
    (7 ∣ n ∨ 17 ∣ n ∨ 59 ∣ n) → (11 ∣ n ∨ 23 ∣ n ∨ 251 ∣ n) → (7 ∣ n ∨ 29 ∣ n ∨ 101 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

section Helpers

private lemma cop2_of_not_dvd {p m : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ 2 * m) :
    Nat.Coprime p m :=
  hp.coprime_iff_not_dvd.mpr fun hm => hnd (Dvd.dvd.mul_left hm 2)

private lemma elim_pair (p q n : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p + 1 = 2 * q)
    (hq2 : q ≠ 2) (hn : n % 4 = 2) (hneg : ¬ (q ∣ n ∨ p ^ 2 ∣ n)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  rw [not_or] at hneg
  exact OMA.R_oeis_a085044_R1_H1_R1.pair p q n hp hq hpq hq2 hn hneg.1 hneg.2

private lemma elim_236 (n : ℕ) (hn : n % 4 = 2) (hneg : ¬ (7 ∣ n ∨ 17 ∣ n ∨ 59 ∣ n)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  rw [not_or, not_or] at hneg
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have c7 := cop2_of_not_dvd (by norm_num1) hneg.1
  have c17 := cop2_of_not_dvd (by norm_num1) hneg.2.1
  have c59 := cop2_of_not_dvd (by norm_num1) hneg.2.2
  have hc : Nat.Coprime 236 m := by
    rw [show (236 : ℕ) = 2 ^ 2 * 59 by norm_num]
    exact (c2.pow_left 2).mul_left c59
  have hs : Nat.Coprime (2 + 236) m := by
    rw [show (2 + 236 : ℕ) = 2 * (7 * 17) by norm_num]
    exact c2.mul_left (c7.mul_left c17)
  exact ⟨236 * m, by omega, OMA.R_oeis_a085044_R1.lift 2 236 m c2 hc hs (by decide)⟩

private lemma elim_251 (n : ℕ) (hn : n % 4 = 2) (hneg : ¬ (11 ∣ n ∨ 23 ∣ n ∨ 251 ∣ n)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  rw [not_or, not_or] at hneg
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have c11 := cop2_of_not_dvd (by norm_num1) hneg.1
  have c23 := cop2_of_not_dvd (by norm_num1) hneg.2.1
  have c251 := cop2_of_not_dvd (by norm_num1) hneg.2.2
  have hs : Nat.Coprime (2 + 251) m := by
    rw [show (2 + 251 : ℕ) = 11 * 23 by norm_num]
    exact c11.mul_left c23
  exact ⟨251 * m, by omega, OMA.R_oeis_a085044_R1.lift 2 251 m c2 c251 hs (by decide)⟩

private lemma elim_404 (n : ℕ) (hn : n % 4 = 2) (hneg : ¬ (7 ∣ n ∨ 29 ∣ n ∨ 101 ∣ n)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  rw [not_or, not_or] at hneg
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have c7 := cop2_of_not_dvd (by norm_num1) hneg.1
  have c29 := cop2_of_not_dvd (by norm_num1) hneg.2.1
  have c101 := cop2_of_not_dvd (by norm_num1) hneg.2.2
  have hc : Nat.Coprime 404 m := by
    rw [show (404 : ℕ) = 2 ^ 2 * 101 by norm_num]
    exact (c2.pow_left 2).mul_left c101
  have hs : Nat.Coprime (2 + 404) m := by
    rw [show (2 + 404 : ℕ) = 2 * (7 * 29) by norm_num]
    exact c2.mul_left (c7.mul_left c29)
  exact ⟨404 * m, by omega, OMA.R_oeis_a085044_R1.lift 2 404 m c2 hc hs (by decide)⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085044_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 n hn h13 h35 h1937
  by_cases c31 : 31 ∣ n ∨ 61 ^ 2 ∣ n
  swap; · exact elim_pair 61 31 n (by norm_num1) (by norm_num1) (by norm_num) (by norm_num) hn c31
  by_cases c79 : 79 ∣ n ∨ 157 ^ 2 ∣ n
  swap; · exact elim_pair 157 79 n (by norm_num1) (by norm_num1) (by norm_num) (by norm_num) hn c79
  by_cases c97 : 97 ∣ n ∨ 193 ^ 2 ∣ n
  swap; · exact elim_pair 193 97 n (by norm_num1) (by norm_num1) (by norm_num) (by norm_num) hn c97
  by_cases c139 : 139 ∣ n ∨ 277 ^ 2 ∣ n
  swap; · exact elim_pair 277 139 n (by norm_num1) (by norm_num1) (by norm_num) (by norm_num) hn c139
  by_cases c199 : 199 ∣ n ∨ 397 ^ 2 ∣ n
  swap; · exact elim_pair 397 199 n (by norm_num1) (by norm_num1) (by norm_num) (by norm_num) hn c199
  by_cases c236 : 7 ∣ n ∨ 17 ∣ n ∨ 59 ∣ n
  swap; · exact elim_236 n hn c236
  by_cases c251 : 11 ∣ n ∨ 23 ∣ n ∨ 251 ∣ n
  swap; · exact elim_251 n hn c251
  by_cases c404 : 7 ∣ n ∨ 29 ∣ n ∨ 101 ∣ n
  swap; · exact elim_404 n hn c404
  by_cases s5 : 5 ^ 2 ∣ n
  · by_cases s37 : 37 ^ 2 ∣ n
    · exact h4 n hn h13 s5 s37 c31 c79 c97 c139 c199 c236 c251 c404
    · by_cases c37 : 37 ∣ n ∨ 73 ^ 2 ∣ n
      swap; · exact elim_pair 73 37 n (by norm_num1) (by norm_num1) (by norm_num) (by norm_num) hn c37
      exact h3 n hn h13 s5 (h1937.resolve_right s37) c37 c31 c79 c97 c139 c199 c236 c251 c404
  · have d3 : 3 ∣ n := h35.resolve_right s5
    by_cases s37 : 37 ^ 2 ∣ n
    · exact h2 n hn h13 d3 s37 c31 c79 c97 c139 c199 c236 c251 c404
    · by_cases c37 : 37 ∣ n ∨ 73 ^ 2 ∣ n
      swap; · exact elim_pair 73 37 n (by norm_num1) (by norm_num1) (by norm_num) (by norm_num) hn c37
      exact h1 n hn h13 d3 (h1937.resolve_right s37) c37 c31 c79 c97 c139 c199 c236 c251 c404

end OMA.R_oeis_a085044_R1_H1_R1_H3_R1
