import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H2_R2

-- Copied from the merged proofs/Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H1.R2.H1.lean, which proves the identical step statement there.
-- Only the reduction module name changed. All credit stays with the authors credited below.

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H1.R2
-- Credit: @azmiozgen
-- Proof: compare the 2-adic valuations of both sides of the equation: u = (1 + 2^a) * prod over the
-- primes of c, the primes in S are odd, and b = 2^a * c with c odd.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H2_R2.H1 := by
  intro c a S hc ha b u hS h
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hc2 : ¬ 2 ∣ c := by rw [Nat.two_dvd_ne_zero]; exact Nat.odd_iff.1 hc
  have hb0 : b ≠ 0 := mul_ne_zero (by positivity) hc0
  have hbdef : b = 2 ^ a * c := rfl
  have hfac : b.factorization 2 = a := by
    rw [hbdef, Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hc2]
    simp
  have h2c : 2 ∉ c.primeFactors := fun hm => hc2 (Nat.dvd_of_mem_primeFactors hm)
  have hpf : b.primeFactors = insert 2 c.primeFactors := by
    rw [hbdef, Nat.primeFactors_mul (by positivity) hc0,
      Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
    rfl
  have hq : ∀ q ∈ c.primeFactors, b.factorization q = c.factorization q := by
    intro q hqm
    have hq2 : q ≠ 2 := fun e => h2c (e ▸ hqm)
    rw [hbdef, Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply,
      if_neg (Ne.symm hq2)]
    simp
  have hu : u = (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    show ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p) = _
    rw [hpf, Finset.prod_insert h2c, hfac]
    congr 1
    exact Finset.prod_congr rfl fun q hqm => by rw [hq q hqm]
  have h2b : 2 ∣ b := ⟨2 ^ (a - 1) * c, by
    rw [hbdef, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]⟩
  have hSp : ∀ p ∈ S, p.factorization 2 = 0 := by
    intro p hp
    obtain ⟨hpp, hpb⟩ := hS p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h2p
    have : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).1 h2p
    exact hpb (this ▸ h2b)
  have h1a : (1 + 2 ^ a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2 : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  have hL : (u * ∏ p ∈ S, (1 + p)).factorization 2 =
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        ∑ p ∈ S, (1 + p).factorization 2 := by
    have hP1 : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun q _ => by positivity
    have hP2 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ => by positivity
    rw [hu, Nat.factorization_mul (mul_ne_zero (by positivity) hP1) hP2,
      Nat.factorization_mul (by positivity) hP1, Finsupp.add_apply, Finsupp.add_apply, h1a,
      Nat.factorization_prod (fun q _ => by positivity),
      Nat.factorization_prod (fun q _ => by positivity), Finset.sum_apply', Finset.sum_apply']
    simp
  have hR : (2 * b * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    have hP3 : (∏ p ∈ S, p) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => (hS p hp).1.ne_zero
    rw [Nat.factorization_mul (mul_ne_zero (by norm_num) hb0) hP3,
      Nat.factorization_mul (by norm_num) hb0, Finsupp.add_apply, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, hfac,
      Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finset.sum_apply',
      Finset.sum_eq_zero hSp]
    omega
  rw [← hL, h, hR]
