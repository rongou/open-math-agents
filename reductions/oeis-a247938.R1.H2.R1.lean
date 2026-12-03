import OMAReductions.R_oeis_a247938_R1

open scoped BigOperators
namespace OMA.R_oeis_a247938_R1_H2_R1
open OMA.S_oeis_a247938

/-- A prime divisor of a Mersenne number of odd prime exponent is 1 modulo twice the exponent. -/
private theorem factor_bound {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q.Prime)
    (hd : q ∣ 2^p-1) : 2*p+1 ≤ q := by
  have h2p : 1 ≤ (2 : ℕ)^p := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    obtain ⟨k, hk⟩ := hd
    have heven : 2 ∣ (2 : ℕ)^p := dvd_pow_self 2 hp.ne_zero
    obtain ⟨l, hl⟩ := heven
    omega
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  let : Fact q.Prime := ⟨hq⟩
  have hz : (2 : ZMod q)^p = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (2^p-1) q).2 hd
    rw [Nat.cast_sub h2p, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at h
    exact h
  have hk : orderOf (2 : ZMod q) = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hz) with he | he
    · have htwo : (2 : ZMod q) = 1 := orderOf_eq_one_iff.mp he
      have h1 : (1 : ZMod q) = 0 := by linear_combination htwo
      exact (one_ne_zero h1).elim
    · exact he
  have hne : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hz
    exact zero_ne_one hz
  have hx := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)
  rw [hk] at hx
  obtain ⟨k,hk⟩ := hx
  have hqpos := hq.two_le
  have hk2 : 2 ≤ k := by
    by_contra hh
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl <;> simp at hk <;> omega
  have hmul : p*2 ≤ p*k := Nat.mul_le_mul_left p hk2
  omega

private theorem geometric (q : ℚ) (hq : 1 < q) (e : ℕ) :
    (∑ j ∈ Finset.range (e+1), q^j) ≤ q^e * (1 + 1/(q-1)) := by
  have hpos : 0 < q - 1 := by linarith
  have heq : (∑ j ∈ Finset.range (e+1), q^j) * (q-1) = q^(e+1)-1 :=
    geom_sum_mul q (e+1)
  calc
    _ ≤ q^(e+1)/(q-1) := by
      apply (le_div_iff₀ hpos).2
      linarith
    _ = q^e * (1 + 1/(q-1)) := by
      rw [pow_succ]
      field_simp
      ring

private theorem pow_bound (x : ℚ) (hx : 0 ≤ x) (c : ℕ) :
    (1+x)^c * (1-(c:ℚ)*x) ≤ 1 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    have hc : (1+x)*(1-((c:ℚ)+1)*x) ≤ 1-(c:ℚ)*x := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ (c:ℚ)+1) (sq_nonneg x)]
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans ih

private theorem tail {p : ℕ} (hp : p.Prime) (hbig : 512 ≤ p) :
    (ArithmeticFunction.sigma 1 (2^p-1) : ℚ) / 2^p ≤ 135/128 := by
  let m : ℕ := 2^p-1
  have hpow : 1 < (2 : ℕ)^p := one_lt_pow₀ (by norm_num) (by omega)
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hf : ∀ q ∈ m.primeFactors, 2*p+1 ≤ q := fun q hq =>
    factor_bound hp (by omega) (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  have hcard : 10*m.primeFactors.card ≤ p := by
    have hprod : (1024:ℕ)^m.primeFactors.card ≤ ∏ q ∈ m.primeFactors, q := by
      simpa using (Finset.prod_le_prod' (s := m.primeFactors)
        (f := fun _ => (1024:ℕ)) (g := id) fun q hq => by have := hf q hq; dsimp; omega)
    have hle := hprod.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m))
    have hlt : (2:ℕ)^(10*m.primeFactors.card) < (2:ℕ)^p := by
      rw [pow_mul]
      change (1024:ℕ)^m.primeFactors.card < 2^p
      have h := Nat.sub_lt (by positivity : 0 < (2:ℕ)^p) (by decide : 0 < (1:ℕ))
      exact hle.trans_lt h
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hlt |>.le
  let x : ℚ := 1/(2*(p:ℚ))
  have hx : 0 ≤ x := by positivity
  have hpq : 0 < (p:ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hcx : (m.primeFactors.card:ℚ)*x ≤ 1/20 := by
    dsimp [x]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (p:ℚ))).2
    have h : 10*(m.primeFactors.card:ℚ) ≤ (p:ℚ) := by exact_mod_cast hcard
    linarith
  have hbound : (1+x)^m.primeFactors.card ≤ 20/19 := by
    have h := pow_bound x hx m.primeFactors.card
    have hmul := mul_le_mul_of_nonneg_left
      (show (19/20:ℚ) ≤ 1-(m.primeFactors.card:ℚ)*x by linarith)
      (show 0 ≤ (1+x)^m.primeFactors.card by positivity)
    linarith
  have hsig : (ArithmeticFunction.sigma 1 m : ℚ) ≤ (m:ℚ)*(1+x)^m.primeFactors.card := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
    push_cast
    simp only [mul_one]
    calc
      _ ≤ ∏ q ∈ m.primeFactors, (q:ℚ)^(m.factorization q)*(1+x) := by
        apply Finset.prod_le_prod
        · intro q _
          positivity
        intro q hq
        have hq2 : 2*(p:ℚ)+1 ≤ (q:ℚ) := by exact_mod_cast hf q hq
        have hhq : 1 < (q:ℚ) := by linarith
        refine (geometric (q:ℚ) hhq _).trans ?_
        gcongr
        dsimp [x]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = _ := by
        have hprod : (∏ q ∈ m.primeFactors, (q:ℚ)^(m.factorization q)) = (m:ℚ) := by
          exact_mod_cast (Nat.prod_primeFactors_pow_factorization hm).symm
        rw [Finset.prod_mul_distrib, Finset.prod_const, hprod]
  have hle : (m:ℚ) ≤ (2:ℚ)^p := by
    exact_mod_cast (Nat.sub_le (2^p) 1)
  have hs := hsig.trans (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (m:ℚ)))
  apply (div_le_iff₀ (by positivity : 0 < (2:ℚ)^p)).2
  change (ArithmeticFunction.sigma 1 m : ℚ) ≤ _
  have h := mul_le_mul_of_nonneg_right hle (by norm_num : 0 ≤ (20/19:ℚ))
  rw [mul_comm (135/128 : ℚ)]
  exact (hs.trans h).trans (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))

/-- Prime exponents below 32. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → prime n < 32 → ratio n ≤ 135/128

/-- The remaining bounded range of prime exponents. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → 32 ≤ prime n → prime n < 512 →
    ratio n ≤ 135/128

theorem main : H1 → H2 → OMA.R_oeis_a247938_R1.H2 := by
  intro h1 h2 x hx
  obtain ⟨n, hn, rfl⟩ := hx
  by_cases hsmall : prime n < 32
  · exact h1 n hn hsmall
  by_cases hmid : prime n < 512
  · exact h2 n hn (by omega) hmid
  have hp : (prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  exact tail hp (by omega)

end OMA.R_oeis_a247938_R1_H2_R1

