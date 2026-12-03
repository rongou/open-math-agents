import OMAStatements.S_oeis_a087201

/- Reduction oeis-a087201.R2 of A087201.
Credit: @hafidh561
The open content of the conjecture is isolated into two statements:

  H1: `OMA.S_oeis_a087201.a n` always lies below the square of the next prime `p_{n+1}`
      (the Cramer-strength window bound behind every Fortune-type conjecture);
  H2: `OMA.S_oeis_a087201.a n` is a genuine element of the defining set (`1 < OMA.S_oeis_a087201.a n`, `OMA.S_oeis_a087201.firstM n < OMA.S_oeis_a087201.a n`,
      `OMA.S_oeis_a087201.a n < p_n#`, `p_n# - OMA.S_oeis_a087201.a n` prime) and `p_n# - OMA.S_oeis_a087201.a n > p_n`.

`main` proves that these two facts force `(OMA.S_oeis_a087201.a n).Prime`: if `OMA.S_oeis_a087201.a n` were composite,
its least prime factor `q` would satisfy `q ^ 2 ≤ OMA.S_oeis_a087201.a n < p_{n+1} ^ 2`, so `q ≤ p_n`
and `q` is one of the first `n` primes. Then `q` divides the primorial, hence also
`p_n# - OMA.S_oeis_a087201.a n`, which is prime, so `p_n# - OMA.S_oeis_a087201.a n = q ≤ p_n`, contradicting H2. -/

namespace OMA.R_oeis_a087201_R2

lemma prime_of_lt_sq {n m : ℕ} (hn : 3 ≤ n) (hm1 : 1 < m) (hmP : m < OMA.S_oeis_a087201.primorial n)
    (hpm : (OMA.S_oeis_a087201.primorial n - m).Prime) (hbig : Nat.nth Nat.Prime (n - 1) < OMA.S_oeis_a087201.primorial n - m)
    (hlt : m < (Nat.nth Nat.Prime n) ^ 2) : m.Prime := by
  by_contra hcomp
  have hm0 : 0 < m := by omega
  have hqprime : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
  have hq_dvd : Nat.minFac m ∣ m := Nat.minFac_dvd m
  have hq_sq : Nat.minFac m ^ 2 ≤ m := Nat.minFac_sq_le_self hm0 hcomp
  have hq_pos : 0 < Nat.minFac m := Nat.minFac_pos m
  have hq_lt : Nat.minFac m < Nat.nth Nat.Prime n := by
    nlinarith [hq_sq, hlt, hq_pos]
  have hi : Nat.count Nat.Prime (Nat.minFac m) < n :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp <| by
      rw [Nat.nth_count hqprime]
      exact hq_lt
  have hqP : Nat.minFac m ∣ OMA.S_oeis_a087201.primorial n := by
    have h := Finset.dvd_prod_of_mem (fun i => Nat.nth Nat.Prime i)
      (Finset.mem_range.mpr hi)
    rw [Nat.nth_count hqprime] at h
    simpa [OMA.S_oeis_a087201.primorial] using h
  have hqsub : Nat.minFac m ∣ OMA.S_oeis_a087201.primorial n - m := Nat.dvd_sub hqP hq_dvd
  have hqeq : OMA.S_oeis_a087201.primorial n - m = Nat.minFac m :=
    (hpm.dvd_iff_eq hqprime.ne_one).mp hqsub
  have hle : Nat.minFac m ≤ Nat.nth Nat.Prime (n - 1) := by
    have h1' : Nat.minFac m < Nat.nth Nat.Prime ((n - 1) + 1) := by
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact Nat.le_nth_of_lt_nth_succ h1' hqprime
  omega

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → OMA.S_oeis_a087201.a n < (Nat.nth Nat.Prime n) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → 1 < OMA.S_oeis_a087201.a n ∧ OMA.S_oeis_a087201.firstM n < OMA.S_oeis_a087201.a n ∧ OMA.S_oeis_a087201.a n < OMA.S_oeis_a087201.primorial n ∧
    (OMA.S_oeis_a087201.primorial n - OMA.S_oeis_a087201.a n).Prime ∧ Nat.nth Nat.Prime (n - 1) < OMA.S_oeis_a087201.primorial n - OMA.S_oeis_a087201.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087201.main := by
  intro h1 h2 n hn
  obtain ⟨ha1, _hfirst, hmP, hpm, hbig⟩ := h2 n hn
  exact prime_of_lt_sq hn ha1 hmP hpm hbig (h1 n hn)

end OMA.R_oeis_a087201_R2
