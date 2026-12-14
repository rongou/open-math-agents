import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum

-- Source: reductions/PerfectNumbers.odd_perfect_number.lower_bound.R1.H1.R1.H1.R1.lean
/-! Prime-power divisor-sum constraints for odd perfect numbers divisible by 3, 5, or 7. -/

namespace OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H1_R1

private theorem geom_split (q e : ℕ) :
    ∑ i ∈ Finset.range (e + 1), q ^ i = q * (∑ i ∈ Finset.range e, q ^ i) + 1 := by
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => pow_succ' q i)

private theorem bridge (q : ℕ) (hq : q.Prime) (n : ℕ) (hperf : n.Perfect) (hdvd : q ∣ n) :
    ∃ e m : ℕ, n = q ^ e * m ∧ 1 ≤ e ∧ ¬ q ∣ m ∧
      (∑ i ∈ Finset.range (e + 1), q ^ i) * (∑ d ∈ m.divisors, d) = 2 * n ∧
      q ^ e ∣ ∑ d ∈ m.divisors, d := by
  have hpos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hpos.ne'
  obtain ⟨e, m, hnm, he, hnd⟩ : ∃ e m : ℕ, q ^ e * m = n ∧ 1 ≤ e ∧ ¬ q ∣ m :=
    ⟨n.factorization q, n / q ^ n.factorization q,
      Nat.ordProj_mul_ordCompl_eq_self n q,
      hq.factorization_pos_of_dvd hn0 hdvd,
      Nat.not_dvd_ordCompl hq hn0⟩
  have hcop : Nat.Coprime (q ^ e) m :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq).2 hnd)
  have hsum : ∑ d ∈ n.divisors, d = 2 * n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).1 hperf
  have hmul := hcop.sum_divisors_mul
  have hpp : ∑ d ∈ (q ^ e).divisors, d = ∑ i ∈ Finset.range (e + 1), q ^ i :=
    Nat.sum_divisors_prime_pow (f := fun x => x) hq
  have hST : (∑ i ∈ Finset.range (e + 1), q ^ i) * (∑ d ∈ m.divisors, d) = 2 * n := by
    rw [← hpp, ← hmul, hnm, hsum]
  have hqS : ¬ q ∣ ∑ i ∈ Finset.range (e + 1), q ^ i := by
    rw [geom_split]
    intro h
    have h1 : q ∣ 1 := (Nat.dvd_add_right (dvd_mul_right q _)).mp h
    exact hq.not_dvd_one h1
  have hcS : Nat.Coprime (q ^ e) (∑ i ∈ Finset.range (e + 1), q ^ i) :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq).2 hqS)
  have hdiv : q ^ e ∣ (∑ i ∈ Finset.range (e + 1), q ^ i) * (∑ d ∈ m.divisors, d) := by
    rw [hST, ← hnm]
    exact dvd_mul_of_dvd_right (dvd_mul_right (q ^ e) m) 2
  have hT : q ^ e ∣ ∑ d ∈ m.divisors, d := Nat.Coprime.dvd_of_dvd_mul_left hcS hdiv
  exact ⟨e, m, hnm.symm, he, hnd, hST, hT⟩

private theorem excl (q : ℕ) (hq : q.Prime) (n : ℕ) (hperf : n.Perfect)
    (H : ∀ e m : ℕ, n = q ^ e * m → 1 ≤ e → ¬ q ∣ m →
      (∑ i ∈ Finset.range (e + 1), q ^ i) * (∑ d ∈ m.divisors, d) = 2 * n →
      q ^ e ∣ ∑ d ∈ m.divisors, d → False) :
    n.Coprime q := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
  intro hd
  obtain ⟨e, m, h1, h2, h3, h4, h5⟩ := bridge q hq n hperf hd
  exact H e m h1 h2 h3 h4 h5

/-- Factor-chain obstruction at the prime 3. -/
def H1 : Prop :=
  ∀ n e m : ℕ, Odd n → n.Perfect → n ≤ 10 ^ 1500 → n = 3 ^ e * m → 1 ≤ e → ¬ 3 ∣ m →
    (∑ i ∈ Finset.range (e + 1), 3 ^ i) * (∑ d ∈ m.divisors, d) = 2 * n →
    3 ^ e ∣ ∑ d ∈ m.divisors, d → False

/-- Factor-chain obstruction at the prime 5. -/
def H2 : Prop :=
  ∀ n e m : ℕ, Odd n → n.Perfect → n ≤ 10 ^ 1500 → n = 5 ^ e * m → 1 ≤ e → ¬ 5 ∣ m →
    (∑ i ∈ Finset.range (e + 1), 5 ^ i) * (∑ d ∈ m.divisors, d) = 2 * n →
    5 ^ e ∣ ∑ d ∈ m.divisors, d → False

/-- Factor-chain obstruction at the prime 7. -/
def H3 : Prop :=
  ∀ n e m : ℕ, Odd n → n.Perfect → n ≤ 10 ^ 1500 → n = 7 ^ e * m → 1 ≤ e → ¬ 7 ∣ m →
    (∑ i ∈ Finset.range (e + 1), 7 ^ i) * (∑ d ∈ m.divisors, d) = 2 * n →
    7 ^ e ∣ ∑ d ∈ m.divisors, d → False

theorem main : H1 → H2 → H3 →
    OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1.H1 := by
  intro h3 h5 h7
  unfold H1 at h3
  unfold H2 at h5
  unfold H3 at h7
  unfold OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1.H1
  intro n ho hn hs
  have h105 : (105 : ℕ) = 3 * 5 * 7 := by norm_num
  rw [h105]
  refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
  · exact excl 3 Nat.prime_three n hn (fun e m => h3 n e m ho hn hs)
  · exact excl 5 Nat.prime_five n hn (fun e m => h5 n e m ho hn hs)
  · exact excl 7 (by norm_num) n hn (fun e m => h7 n e m ho hn hs)

end OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H1_R1
