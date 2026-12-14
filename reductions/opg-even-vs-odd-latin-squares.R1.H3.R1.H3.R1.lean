import OMAReductions.R_opg_even_vs_odd_latin_squares_R1_H3_R1
import Mathlib

/-!
Reduction of `opg-even-vs-odd-latin-squares.R1.H3.R1.H3` (the Rademacher sign-matrix polarization
branch for composite-neighbor even orders `n = m + 1 ≥ 64`) by proving unconditionally that both
neighbors `m` and `m + 2` are odd and each has at least two distinct odd prime divisors, then
splitting the first order `n = 64` (`m = 63`, `H1`) from `66 ≤ m + 1` (`H2`).
-/

namespace OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H3_R1

private lemma exists_two_distinct_odd_prime_factors {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    (hnp : ¬ IsPrimePow n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hno2 : ¬ 2 ∣ n := by
    intro h2
    obtain ⟨k, hk⟩ := h2
    obtain ⟨j, hj⟩ := hodd
    omega
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    have hpne2 : p ≠ 2 := fun hEq => hno2 (hEq ▸ hpn)
    omega
  set k := n.factorization p
  have hk_pos : 0 < k := hp.factorization_pos_of_dvd hn0 hpn
  set r := n / p ^ k
  have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
  have hmul : p ^ k * r = n := Nat.mul_div_cancel' hpk_dvd
  have hnot_dvd : ¬ p ∣ r := Nat.not_dvd_ordCompl hp hn0
  have hr_ne_one : r ≠ 1 := by
    intro hr1
    rw [hr1, mul_one] at hmul
    exact hnp ⟨p, k, hp.prime, hk_pos, hmul⟩
  set q := r.minFac
  have hq : q.Prime := Nat.minFac_prime hr_ne_one
  have hqr : q ∣ r := Nat.minFac_dvd r
  have hqn : q ∣ n := dvd_trans hqr (by rw [← hmul]; exact dvd_mul_left r (p ^ k))
  have hq3 : 3 ≤ q := by
    have hq2 := hq.two_le
    have hqne2 : q ≠ 2 := fun hEq => hno2 (hEq ▸ hqn)
    omega
  have hpq : p ≠ q := fun hEq => hnot_dvd (hEq ▸ hqr)
  exact ⟨p, q, hp, hq, hp3, hq3, hpq, hpn, hqn⟩

/-- Base composite-neighbor even order `n = 64` (`m = 63 = 3^2 * 7`, `m + 2 = 65 = 5 * 13`). -/
def H1 : Prop :=
  ∑ A : Matrix (Fin 64) (Fin 64) ℤˣ,
    (∏ i : Fin 64, ∏ j : Fin 64, (A i j : ℤ)) *
      (Matrix.det (fun i j => (A i j : ℤ))) ^ 64 ≠ 0

/-- Higher composite-neighbor even orders `n = m + 1 ≥ 66`, equipped with at least two distinct
odd prime divisors for both `m` and `m + 2`. -/
def H2 : Prop :=
  ∀ m : ℕ, 66 ≤ m + 1 → Even (m + 1) →
    (¬ ∃ r p : ℕ, 1 ≤ r ∧ p.Prime ∧ Odd p ∧ m + 1 = 2 ^ r * p) →
    ¬ IsPrimePow m → ¬ IsPrimePow (m + 2) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ∣ m ∧ q ∣ m) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ∣ (m + 2) ∧ q ∣ (m + 2)) →
    ∑ A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤˣ,
      (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (A i j : ℤ)) *
        (Matrix.det (fun i j => (A i j : ℤ))) ^ (m + 1) ≠ 0

theorem main : H1 → H2 → OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1.H3 := by
  intro h1 h2 m h64 heven h2rp hnp1 hnp2
  have hodd1 : Odd m := by
    obtain ⟨t, ht⟩ := heven
    exact ⟨t - 1, by omega⟩
  have hodd2 : Odd (m + 2) := by
    obtain ⟨t, ht⟩ := heven
    exact ⟨t, by omega⟩
  by_cases hm63 : m = 63
  · subst hm63
    exact h1
  · have h66 : 66 ≤ m + 1 := by
      obtain ⟨t, ht⟩ := heven
      omega
    exact h2 m h66 heven h2rp hnp1 hnp2
      (exists_two_distinct_odd_prime_factors (by omega) hodd1 hnp1)
      (exists_two_distinct_odd_prime_factors (by omega) hodd2 hnp2)

end OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H3_R1
