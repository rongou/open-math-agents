import OMAStatements.S_oeis_a087200

/-!
Reduction for A087200.

Write P(n) for the primorial of the first n primes and a(n) for the second admissible
m > firstM(n) with P(n) + m prime. main proves that a(n) is prime under two hypotheses:
H1 says the least admissible m exists and lies above 1, and that a second admissible m
exists above it; H2 is the Jacobsthal-type small-gap bound a(n) < p_n^2.

The proof shows that no prime q <= p_{n-1} can divide an admissible m > 1 (such a q
divides the primorial hence the sum, which exceeds q). Hence every prime factor of a(n)
exceeds p_{n-1}. If a(n) were composite, minFac (a n)^2 <= a(n) < p_n^2 would give a
prime factor at most p_{n-1}, a contradiction.
-/

namespace OMA.R_oeis_a087200_R2

/-- The least admissible m is above 1 and a second admissible m exists. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 < OMA.S_oeis_a087200.firstM n ∧ ∃ m : ℕ, OMA.S_oeis_a087200.firstM n < m ∧ (OMA.S_oeis_a087200.primorial n + m).Prime

/-- Small-gap bound: the second admissible m is below the square of the next prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a087200.a n < (Nat.nth Nat.Prime n) ^ 2

lemma two_le_primorial {n : ℕ} (hn : 1 ≤ n) : 2 ≤ OMA.S_oeis_a087200.primorial n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h1 : OMA.S_oeis_a087200.primorial 1 = 2 := by
        simp [OMA.S_oeis_a087200.primorial, Nat.nth_prime_zero_eq_two]
      exact le_of_eq h1.symm
    · have h1 : OMA.S_oeis_a087200.primorial (k + 1) = OMA.S_oeis_a087200.primorial k * Nat.nth Nat.Prime k := by
        simp [OMA.S_oeis_a087200.primorial, Finset.prod_range_succ]
      have h2 : 2 ≤ Nat.nth Nat.Prime k := (Nat.prime_nth_prime k).two_le
      have h3 : 2 ≤ OMA.S_oeis_a087200.primorial k := ih (by omega)
      nlinarith [h1, h2, h3]

lemma dvd_primorial_of_lt {q n : ℕ} (hq : q.Prime) (h : q < Nat.nth Nat.Prime n) :
    q ∣ OMA.S_oeis_a087200.primorial n := by
  induction n with
  | zero =>
    rw [Nat.nth_prime_zero_eq_two] at h
    exact absurd h (by have h2 := hq.two_le; omega)
  | succ k ih =>
    rw [OMA.S_oeis_a087200.primorial, Finset.prod_range_succ]
    have hle : q ≤ Nat.nth Nat.Prime k :=
      Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) h hq
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
      exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (ih hlt) _

lemma factor_le {n q m : ℕ} (hn : 1 ≤ n) (hm : 1 < m) (hset : (OMA.S_oeis_a087200.primorial n + m).Prime)
    (hq : q.Prime) (hqm : q ∣ m) (hqle : q ≤ Nat.nth Nat.Prime (n - 1)) : False := by
  have hqn : q < Nat.nth Nat.Prime n := by
    have hstep : Nat.nth Nat.Prime (n - 1) < Nat.nth Nat.Prime n := by
      have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime)
      exact this (by omega : n - 1 < n)
    omega
  have hdvd1 : q ∣ OMA.S_oeis_a087200.primorial n := dvd_primorial_of_lt hq hqn
  have hdvd : q ∣ OMA.S_oeis_a087200.primorial n + m := dvd_add hdvd1 hqm
  have hq2 : 2 ≤ q := hq.two_le
  have hmpos : 0 < m := by omega
  have hqmle : q ≤ m := Nat.le_of_dvd hmpos hqm
  have hp2 : 2 ≤ OMA.S_oeis_a087200.primorial n := two_le_primorial hn
  have hgt : q < OMA.S_oeis_a087200.primorial n + m := by omega
  rcases hset.eq_one_or_self_of_dvd q hdvd with h1 | h1
  · omega
  · omega

theorem main_aux (h1 : H1) (h2 : H2) :
    ∀ n : ℕ, 1 ≤ n → (OMA.S_oeis_a087200.a n).Prime := by
  intro n hn
  obtain ⟨hfirst, hex⟩ := h1 n hn
  have hne : ({m : ℕ | OMA.S_oeis_a087200.firstM n < m ∧ (OMA.S_oeis_a087200.primorial n + m).Prime}).Nonempty := hex
  have hmem := Nat.sInf_mem hne
  have hlt : OMA.S_oeis_a087200.firstM n < OMA.S_oeis_a087200.a n := hmem.1
  have hprime : (OMA.S_oeis_a087200.primorial n + OMA.S_oeis_a087200.a n).Prime := hmem.2
  have ha1 : 1 < OMA.S_oeis_a087200.a n := lt_trans hfirst hlt
  have hbound := h2 n hn
  by_contra hnp
  have hqprime : (Nat.minFac (OMA.S_oeis_a087200.a n)).Prime := Nat.minFac_prime (by omega)
  have hqdiv : Nat.minFac (OMA.S_oeis_a087200.a n) ∣ OMA.S_oeis_a087200.a n := Nat.minFac_dvd _
  have hsq : (Nat.minFac (OMA.S_oeis_a087200.a n)) ^ 2 ≤ OMA.S_oeis_a087200.a n := Nat.minFac_sq_le_self (by omega) hnp
  have hqlt : Nat.minFac (OMA.S_oeis_a087200.a n) < Nat.nth Nat.Prime n := by
    by_contra hcon
    have hcon' : Nat.nth Nat.Prime n ≤ Nat.minFac (OMA.S_oeis_a087200.a n) := le_of_not_gt hcon
    have hle : (Nat.nth Nat.Prime n) ^ 2 ≤ (Nat.minFac (OMA.S_oeis_a087200.a n)) ^ 2 :=
      pow_le_pow_left' hcon' 2
    omega
  have hqle : Nat.minFac (OMA.S_oeis_a087200.a n) ≤ Nat.nth Nat.Prime (n - 1) := by
    have h' : Nat.minFac (OMA.S_oeis_a087200.a n) < Nat.nth Nat.Prime ((n - 1) + 1) := by
      rwa [show (n - 1) + 1 = n by omega]
    exact Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) h' hqprime
  exact factor_le hn ha1 hprime hqprime hqdiv hqle

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087200.main := main_aux

end OMA.R_oeis_a087200_R2
