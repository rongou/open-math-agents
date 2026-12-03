import OMAReductions.R_TwinPrimes_twin_primes_R2_H3_R1

-- Credit: @Oceanswave

/-!
# Proof of `TwinPrimes.twin_primes.R2.H3.R1.H1`

We prove the exact algebraic collapse of the nested divisor-quotient sum in
`TwinPrimes.twin_primes.R2.H3` to the single-layer Liouville-weighted sum:
for every prime factor `q` of `p + 2`, `((p + 2) / q).primeFactorsList.length + 1 =
(p + 2).primeFactorsList.length`, so `(-1)^Ω((p+2)/q) = -λ(p+2)` identically across the
filtered prime-factor list.
-/

private lemma list_map_sum_const (l : List ℕ) (f : ℕ → ℝ) (c : ℝ)
    (h : ∀ q ∈ l, f q = c) : (l.map f).sum = (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [h a List.mem_cons_self, ih (fun q hq => h q (List.mem_cons_of_mem a hq))]
    ring

private lemma neg_one_pow_div_prime_factor (n q : ℕ) (hn : n ≠ 0) (hq : q ∈ n.primeFactorsList) :
    (-1 : ℝ) ^ (n / q).primeFactorsList.length = -((-1 : ℝ) ^ n.primeFactorsList.length) := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
  have hdvd : q ∣ n := Nat.dvd_of_mem_primeFactorsList hq
  have hq0 : q ≠ 0 := hqp.ne_zero
  have hquo0 : n / q ≠ 0 := by
    intro h0
    have hmul : q * (n / q) = n := Nat.mul_div_cancel' hdvd
    rw [h0, mul_zero] at hmul
    exact hn hmul.symm
  have hperm := Nat.perm_primeFactorsList_mul hq0 hquo0
  rw [Nat.mul_div_cancel' hdvd] at hperm
  have hlen : n.primeFactorsList.length = 1 + (n / q).primeFactorsList.length := by
    have h1 := hperm.length_eq
    rw [List.length_append, Nat.primeFactorsList_prime hqp, List.length_singleton] at h1
    exact h1
  rw [hlen, pow_add, pow_one]
  ring

private lemma liouville_cast_eq_neg_one_pow (n : ℕ) (hn : n ≠ 0) :
    ((ArithmeticFunction.liouville n : ℤ) : ℝ) = (-1 : ℝ) ^ n.primeFactorsList.length := by
  rw [ArithmeticFunction.liouville_apply hn, ArithmeticFunction.cardFactors_apply]
  push_cast
  rfl

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H3_R1.H1 := by
  intro X
  dsimp only
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  have hinner :
      (((p + 2).primeFactorsList.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).map
        (fun q => (-1 : ℝ) ^ ((p + 2) / q).primeFactorsList.length)).sum =
      (((p + 2).primeFactorsList.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).length : ℝ) *
        (-((-1 : ℝ) ^ (p + 2).primeFactorsList.length)) := by
    apply list_map_sum_const
    intro q hq
    exact neg_one_pow_div_prime_factor (p + 2) q (Nat.succ_ne_zero (p + 1)) (List.mem_of_mem_filter hq)
  rw [hinner, liouville_cast_eq_neg_one_pow (p + 2) (Nat.succ_ne_zero (p + 1))]
  ring
