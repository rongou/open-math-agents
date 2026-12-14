import OMAReductions.R_oeis_a107360_R1

/-!
# Small prime factors in the New Mersenne Conjecture

For an odd prime exponent p > 5 outside the four special forms, H3 requires
that at least one of the Mersenne and Wagstaff numbers be composite.
A least prime factor of the composite number gives a bounded q with
multiplicative order p for 4 modulo q. Conversely such a q divides one of
the two numbers and is too small to be either of them. The special choice
q = 2p+1 is automatic whenever it is prime, by Fermat's little theorem.
The two hypotheses cover the remaining exponent classes modulo 3.
-/

-- Credit: @William7743

namespace OMA.R_oeis_a107360_R1_H3_R1

private theorem linear_le_two_pow_add_six (n : ℕ) :
    6 * (6 + n) + 5 ≤ 2 ^ (6 + n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.add_succ 6 n, Nat.pow_succ]
    omega

private theorem linear_le_two_pow (p : ℕ) (hp : 6 ≤ p) :
    6 * p + 5 ≤ 2 ^ p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
  exact linear_le_two_pow_add_six n

theorem safePrime_lt_wagstaff (p : ℕ) (hp : 6 ≤ p) :
    2 * p + 1 < (2 ^ p + 1) / 3 := by
  have h := linear_le_two_pow p hp
  omega

theorem safePrime_lt_mersenne (p : ℕ) (hp : 6 ≤ p) :
    2 * p + 1 < 2 ^ p - 1 := by
  have h := linear_le_two_pow p hp
  omega

/-- A proper prime divisor of 4^p-1 greater than 3 obstructs simultaneous
primality, provided it lies below both candidate primes. -/
theorem factor_obstruction {p q : ℕ} (ho : Odd p) (hq : q.Prime) (hq3 : 3 < q)
    (hm : q < 2^p-1) (hw : q < (2^p+1)/3)
    (h4 : 4^p ≡ 1 [MOD q]) :
    ¬ ((2^p-1).Prime ∧ ((2^p+1)/3).Prime) := by
  let : Fact q.Prime := ⟨hq⟩
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h4
  have heq : ((2 : ZMod q)^p)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num at hmod ⊢
    exact hmod
  have hsplit : ((2 : ZMod q)^p - 1) * ((2 : ZMod q)^p + 1) = 0 := by
    calc
      _ = ((2 : ZMod q)^p)^2 - 1 := by ring
      _ = 0 := by rw [heq, sub_self]
  intro pair
  rcases mul_eq_zero.mp hsplit with minus | plus
  · have dvd : q ∣ 2^p-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (show 1 ≤ (2:ℕ)^p from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))]
      simpa using minus
    exact (Nat.not_prime_of_dvd_of_lt dvd hq.two_le hm) pair.1
  · have dvd : q ∣ 2^p+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa using plus
    have three : 3 ∣ 2^p+1 := by
      simpa using (ho.nat_add_dvd_pow_add_pow (x := 2) (y := 1))
    rw [← Nat.div_mul_cancel three] at dvd
    rcases hq.dvd_mul.mp dvd with d | d
    · exact (Nat.not_prime_of_dvd_of_lt d hq.two_le hw) pair.2
    · exact (not_le_of_gt hq3) (Nat.le_of_dvd (by decide) d)

theorem fermat_safe {p : ℕ} (hp : 0 < p) (hq : (2*p+1).Prime) :
    4^p ≡ 1 [MOD 2*p+1] := by
  let q := 2*p+1
  let : Fact q.Prime := ⟨hq⟩
  have pos : 2 < q := by dsimp [q]; omega
  have nz : (2 : ZMod q) ≠ 0 := by
    change ((2 : ℕ) : ZMod q) ≠ 0
    intro hz
    exact (not_le_of_gt pos) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
  have h := ZMod.pow_card_sub_one_eq_one nz
  have hi : q-1=2*p := by simp [q]
  rw [hi,pow_mul] at h
  apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
  push_cast
  convert h using 1
  norm_num

theorem no_safe_prime_pair {p : ℕ} (hp : 6 ≤ p) (ho : Odd p) (hs : (2*p+1).Prime) :
    ¬ ((2^p-1).Prime ∧ ((2^p+1)/3).Prime) :=
  factor_obstruction ho hs (by omega) (safePrime_lt_mersenne p hp)
    (safePrime_lt_wagstaff p hp) (fermat_safe (by omega) hs)

theorem bounded_factor_obstruction {p q : ℕ} (hp : 6 ≤ p) (ho : Odd p) (hq : q.Prime)
    (hq3 : 3 < q) (hs : q*q ≤ 2^p-1) (h4 : 4^p ≡ 1 [MOD q]) :
    ¬ ((2^p-1).Prime ∧ ((2^p+1)/3).Prime) := by
  have hw := safePrime_lt_wagstaff p hp
  have qm : q < 2^p-1 := by nlinarith
  apply factor_obstruction ho hq hq3 qm _ h4
  by_contra! bad
  have big : 5 ≤ q := by omega
  have h := Nat.mul_le_mul_right q big
  omega

/-- A prime exponent in a base-four congruence gives the exact multiplicative order
    at any modulus greater than three. -/
theorem orderOf_four_eq_of_modEq {p q : ℕ}
    (hp : p.Prime) (hq : 3 < q) (h : 4 ^ p ≡ 1 [MOD q]) :
    orderOf (4 : ZMod q) = p := by
  have hpow : (4 : ZMod q) ^ p = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (4 ^ p) 1 q).mpr h
  refine ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow)).resolve_left ?_
  intro horder
  have heq := orderOf_eq_one_iff.mp horder
  have hmod : 1 ≡ 4 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff 1 4 q).mp
    simpa only [Nat.cast_one, Nat.cast_ofNat] using heq.symm
  have hd : q ∣ 3 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 4)).mp hmod
  exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) hd)

theorem modEq_of_orderOf_four_eq {p q : ℕ} (h : orderOf (4 : ZMod q) = p) :
    4 ^ p ≡ 1 [MOD q] := by
  apply (ZMod.natCast_eq_natCast_iff (4 ^ p) 1 q).mp
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h] using
    pow_orderOf_eq_one (4 : ZMod q)

/-- A prime modulus admitting the base-four congruence has residue one modulo twice
    the odd prime exponent. -/
theorem orderOf_four_eq_and_two_mul_dvd {p q : ℕ}
    (hp : p.Prime) (hpOdd : Odd p) (hq : q.Prime) (hqLarge : 3 < q)
    (h : 4 ^ p ≡ 1 [MOD q]) : orderOf (4 : ZMod q) = p ∧ 2 * p ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have horder := orderOf_four_eq_of_modEq hp hqLarge h
  have hfour : (4 : ZMod q) ≠ 0 := by
    intro hzero
    have hpow := pow_orderOf_eq_one (4 : ZMod q)
    rw [horder, hzero, zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  have hpDvd : p ∣ q - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hfour
  have htwoDvd : 2 ∣ q - 1 := even_iff_two_dvd.mp (hq.even_sub_one (by omega))
  have hpNeTwo : p ≠ 2 := by
    obtain ⟨k, hk⟩ := hpOdd
    omega
  have hcop := (Nat.coprime_primes Nat.prime_two hp).mpr hpNeTwo.symm
  exact ⟨horder, hcop.mul_dvd_of_dvd_of_dvd htwoDvd hpDvd⟩

theorem exists_factor_index_of_modEq {p q : ℕ}
    (hp : p.Prime) (hpOdd : Odd p) (hq : q.Prime) (hqLarge : 3 < q)
    (h : 4 ^ p ≡ 1 [MOD q]) : ∃ k : ℕ, q = 2 * k * p + 1 := by
  obtain ⟨k, hk⟩ := (orderOf_four_eq_and_two_mul_dvd hp hpOdd hq hqLarge h).2
  refine ⟨k, ?_⟩
  calc
    q = (q - 1) + 1 := by omega
    _ = 2 * k * p + 1 := by rw [hk, mul_right_comm]

private theorem nine_not_dvd_pow_add_one {p : ℕ} (hp : 6 ≤ p)
    (hprime : p.Prime) (ho : Odd p) : ¬ 9 ∣ 2^p+1 := by
  have hthree : ¬ 3 ∣ p := by
    intro h
    rcases hprime.eq_one_or_self_of_dvd 3 h with e | e <;> omega
  have hresidue : p % 6 = 1 ∨ p % 6 = 5 := by
    obtain ⟨k, hk⟩ := ho
    rw [Nat.dvd_iff_mod_eq_zero] at hthree
    omega
  have hperiod : 2^6 ≡ 1 [MOD 9] := by decide
  have hreduce : 2^p ≡ 2^(p%6) [MOD 9] := by
    calc
      2^p = 2^(6 * (p / 6) + p % 6) := by rw [Nat.div_add_mod]
      _ = (2^6)^(p/6) * 2^(p%6) := by rw [pow_add, pow_mul]
      _ ≡ 2^(p%6) [MOD 9] := by
        simpa using (hperiod.pow (p/6)).mul_right (2^(p%6))
  intro h
  have hz := Nat.modEq_zero_iff_dvd.mpr h
  have hbad := (hreduce.add_right 1).symm.trans hz
  rcases hresidue with hr | hr <;> rw [hr] at hbad <;> norm_num [Nat.ModEq] at hbad

/-- A composite candidate supplies a prime factor of the square difference. -/
theorem small_witness {p : ℕ} (hp : 6 ≤ p) (hprime : p.Prime) (ho : Odd p)
    (hbad : ¬ (2^p-1).Prime ∨ ¬ ((2^p+1)/3).Prime) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q*q ≤ 2^p-1 ∧ 4^p ≡ 1 [MOD q] := by
  have hlarge : 2^6 ≤ 2^p := Nat.pow_le_pow_right (by decide) hp
  norm_num at hlarge
  have hthree : 3 ∣ 2^p+1 := by
    simpa using (ho.nat_add_dvd_pow_add_pow (x := 2) (y := 1))
  have hdiv : ((2^p+1)/3)*3 = 2^p+1 := Nat.div_mul_cancel hthree
  have htwo : 2 ∣ 2^p := dvd_pow_self 2 (by omega)
  have hprod : (2^p-1)*(2^p+1) = 4^p-1 := by
    have hx : 2^p-1+1 = 2^p := by omega
    have hx2 : (2^p)^2 = 4^p := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      rfl
    have hpos : 1 ≤ 4^p := Nat.one_le_pow p 4 (by decide)
    have hx4 : 4^p-1+1 = 4^p := by omega
    nlinarith only [congrArg (fun x : ℕ => x*(2^p+1)) hx, hx2, hx4]
  have witness (n : ℕ) (hn : 2 ≤ n) (hle : n ≤ 2^p-1)
      (hnp : ¬ n.Prime) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
      (hd : n ∣ (2^p-1)*(2^p+1)) :
      ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q*q ≤ 2^p-1 ∧ 4^p ≡ 1 [MOD q] := by
    have hq := Nat.minFac_prime (n := n) (by omega)
    have hq2 := hq.two_le
    have hqd := Nat.minFac_dvd n
    have hq3 : 3 < n.minFac := by
      by_contra! ht
      have he : n.minFac = 2 ∨ n.minFac = 3 := by omega
      rcases he with e | e
      · exact h2 (e ▸ hqd)
      · exact h3 (e ▸ hqd)
    refine ⟨n.minFac, hq, hq3, ?_, ?_⟩
    · simpa [pow_two] using (Nat.minFac_sq_le_self (by omega : 0 < n) hnp).trans hle
    · apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' (Nat.one_le_pow p 4 (by decide))).mpr
      rw [← hprod]
      exact hqd.trans hd
  rcases hbad with hm | hw
  · refine witness (2^p-1) (by omega) le_rfl hm (by omega) (by omega) ?_
    exact dvd_mul_right _ _
  · refine witness ((2^p+1)/3) (by omega) (by omega) hw (by omega) ?_ ?_
    · intro h
      apply nine_not_dvd_pow_add_one hp hprime ho
      omega
    · exact (show (2^p+1)/3 ∣ 2^p+1 from ⟨3, hdiv.symm⟩).trans (dvd_mul_left _ _)

open OMA.S_oeis_a107360

/-- For p = 1 modulo 3, the first trial divisor 2p+1 is itself divisible by 3.
Look farther along the progression of possible prime factors. -/
def H1 : Prop :=
  ∀ p : ℕ, 6 ≤ p → p.Prime → p % 3 = 1 → ¬ NA p →
    ∃ q : ℕ, q.Prime ∧ 2*p+1 < q ∧ 2*p ∣ q-1 ∧
      q*q ≤ 2^p-1 ∧ orderOf (4 : ZMod q) = p

/-- For p = 2 modulo 3, Fermat settles the case of prime 2p+1.
Only composite 2p+1 needs a further trial divisor. -/
def H2 : Prop :=
  ∀ p : ℕ, 6 ≤ p → p.Prime → p % 3 = 2 → ¬ (2*p+1).Prime → ¬ NA p →
    ∃ q : ℕ, q.Prime ∧ 2*p+1 < q ∧ 2*p ∣ q-1 ∧
      q*q ≤ 2^p-1 ∧ orderOf (4 : ZMod q) = p

theorem main : H1 → H2 → OMA.R_oeis_a107360_R1.H3 := by
  intro h1 h2 p ho pair
  have prime : p.Prime := Nat.Prime.of_mersenne pair.1
  by_contra hna
  have hp : 6 ≤ p := by
    by_contra! h
    have hcases : p = 3 ∨ p = 5 := by
      have hmin := prime.two_le
      obtain ⟨i,hi⟩ := ho
      omega
    rcases hcases with rfl | rfl
    · exact hna ⟨1, Or.inl (by decide)⟩
    · exact hna ⟨2, Or.inl (by decide)⟩
  have hcomp : ¬ (2*p+1).Prime := fun hs => no_safe_prime_pair hp ho hs pair
  have hthree : ¬ 3 ∣ p := by
    intro hd
    rcases prime.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  rw [Nat.dvd_iff_mod_eq_zero] at hthree
  obtain ⟨q, hq, hgt, _, hsq, hord⟩ :=
    (show ∃ q : ℕ, q.Prime ∧ 2*p+1 < q ∧ 2*p ∣ q-1 ∧
      q*q ≤ 2^p-1 ∧ orderOf (4 : ZMod q) = p from by
        by_cases h : p % 3 = 1
        · exact h1 p hp prime h hna
        · exact h2 p hp prime (by omega) hcomp hna)
  exact bounded_factor_obstruction hp ho hq (by omega) hsq (modEq_of_orderOf_four_eq hord) pair

/-- The bounded-order conditions are necessary as well as sufficient. -/
theorem certificate_iff : OMA.R_oeis_a107360_R1.H3 ↔ H1 ∧ H2 := by
  refine ⟨fun orig => ?_, fun h => main h.1 h.2⟩
  have recover (p : ℕ) (hp : 6 ≤ p) (prime : p.Prime)
      (hcomp : ¬ (2*p+1).Prime) (hna : ¬ NA p) :
      ∃ q : ℕ, q.Prime ∧ 2*p+1 < q ∧ 2*p ∣ q-1 ∧
        q*q ≤ 2^p-1 ∧ orderOf (4 : ZMod q) = p := by
    have ho := prime.odd_of_ne_two (by omega)
    have hbad : ¬ (2^p-1).Prime ∨ ¬ ((2^p+1)/3).Prime := by
      by_contra! both
      exact hna (orig p ho both)
    obtain ⟨q,hq,hq3,hsq,h4⟩ := small_witness hp prime ho hbad
    obtain ⟨hord, hdvd⟩ := orderOf_four_eq_and_two_mul_dvd prime ho hq hq3 h4
    have hpos := Nat.le_of_dvd (by omega : 0 < q-1) hdvd
    have hne : q ≠ 2*p+1 := fun h => hcomp (h ▸ hq)
    exact ⟨q,hq,by omega,hdvd,hsq,hord⟩
  constructor
  · intro p hp prime hres hna
    apply recover p hp prime _ hna
    exact Nat.not_prime_of_dvd_of_lt (m := 3) (by omega) (by decide) (by omega)
  · intro p hp prime _ hcomp hna
    exact recover p hp prime hcomp hna

end OMA.R_oeis_a107360_R1_H3_R1
