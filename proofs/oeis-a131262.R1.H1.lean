import OMAReductions.R_oeis_a131262_R1

-- Credit: @y9295915-pixel

namespace A131262Proof

open OMA.S_oeis_a131262


private theorem numeratorVal (q : ℚ) :
    padicValRat 2 (q.num : ℚ) = max (padicValRat 2 q) 0 := by
  rw [padicValRat.of_int, padicValRat_def]
  by_cases hd : 2 ∣ q.den
  · have hn : ¬ 2 ∣ q.num.natAbs := fun h =>
      Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) h hd q.reduced
    have hz : padicValInt 2 q.num = 0 := padicValNat.eq_zero_of_not_dvd hn
    rw [hz]
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hd]
    omega

private theorem ratioVal (q d : ℚ) (hq : q ≠ 0) (hd : d ≠ 0)
    (h : 0 ≤ padicValRat 2 q) (hle : padicValRat 2 q ≤ padicValRat 2 d) :
    padicValRat 2 ((q.num : ℚ) / ((q / d).num : ℚ)) = padicValRat 2 q := by
  have hn : (q.num : ℚ) ≠ 0 := by exact_mod_cast (Rat.num_ne_zero.mpr hq)
  have hm : ((q / d).num : ℚ) ≠ 0 := by exact_mod_cast (Rat.num_ne_zero.mpr (div_ne_zero hq hd))
  rw [padicValRat.div hn hm, numeratorVal, numeratorVal, padicValRat.div hq hd,
    max_eq_left h, max_eq_right (by omega)]
  omega

private theorem candidate_succ (m : ℕ) :
    2 ^ (2 * (m+1)) - 2 ^ (m+1) / 2 = 2^m * (2^(m+2)-1) := by
  rw [show 2*(m+1) = m+(m+2) by omega, pow_add, pow_succ 2 m,
    Nat.mul_div_cancel _ (by decide : 0 < 2), Nat.mul_sub, Nat.mul_one]

private theorem candidate_bound (n : ℕ) :
    let k : ℕ := 2^(2*n) - 2^n / 2
    0 < k ∧ (n : ℤ) ≤ padicValRat 2 (2 * (k : ℚ)) := by
  cases n with
  | zero => norm_num [padicValRat_def, padicValInt, padicValNat]
  | succ m =>
    dsimp only
    rw [candidate_succ]
    have hpos : 1 < (2 : ℕ)^(m+2) := Nat.one_lt_pow (by omega) (by decide)
    have hu : 0 < (2 : ℕ)^(m+2)-1 := by omega
    constructor
    · exact Nat.mul_pos (by positivity) hu
    · have hz : ((((2 : ℕ)^(m+2)-1 : ℕ) : ℚ)) ≠ 0 := by exact_mod_cast hu.ne'
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_assoc, ← pow_succ', padicValRat.mul (by positivity) hz,
        padicValRat.pow, show padicValRat 2 (2 : ℚ) = 1 from padicValRat.self (p := 2) (by decide)]
      have ht := zero_le_padicValRat_of_nat (p := 2) (2^(m+2)-1)
      omega

open Finset in
private theorem bernoulliVal {k : ℕ} (hk : 0 < k) :
    padicValRat 2 (bernoulli (2*k)) = -1 := by
  let S := (range (2*k+2)).filter (fun p => p.Prime ∧ (p-1) ∣ 2*k)
  let r : ℚ := ∑ p ∈ S.erase 2, (1 : ℚ) / p
  have hmem : 2 ∈ S := by simp [S, Nat.prime_two]; omega
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  change (z : ℚ) = bernoulli (2*k) + ∑ p ∈ S, (1 : ℚ) / p at hz
  rw [← Finset.add_sum_erase S (fun p : ℕ => (1 : ℚ)/p) hmem] at hz
  change (z : ℚ) = bernoulli (2*k) + (1/2 + r) at hz
  have hc : r.den.Coprime 2 := by
    apply Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den _ _)
    apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨hne, hS⟩ := Finset.mem_erase.mp hp
    have hprime := (Finset.mem_filter.mp hS).2.1
    rw [show ((1 : ℚ) / p).den = p by simp [hprime.ne_zero]]
    exact (Nat.coprime_primes hprime Nat.prime_two).mpr hne
  let t : ℚ := z-r
  have ht : 0 ≤ padicValRat 2 t := by
    have hu := (Rat.padicValuation 2).map_sub_le (Int.padicValuation_le_one 2 z)
      (Rat.padicValuation_le_one_iff.mpr (Nat.prime_two.coprime_iff_not_dvd.mp hc.symm))
    have hd : ¬ 2 ∣ t.den := Rat.padicValuation_le_one_iff.mp hu
    rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd hd]
    omega
  have half : padicValRat 2 (1/2 : ℚ) = -1 := by decide +kernel
  have hB : bernoulli (2*k) = -(1/2) + t := by dsimp [t]; linarith
  rw [hB]
  by_cases ht0 : t = 0
  · rw [ht0, add_zero, padicValRat.neg, half]
  have hne : -(1/2 : ℚ) + t ≠ 0 := by
    intro he
    have hh : t = 1/2 := by linarith
    rw [hh, half] at ht
    omega
  rw [padicValRat.add_eq_of_lt hne (by norm_num) ht0 (by rw [padicValRat.neg, half]; omega),
    padicValRat.neg, half]

private theorem mersenneDigits (a : ℕ) : ((2 : ℕ).digits (2^a-1)).sum = a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := Nat.two_pow_pos a
    rw [show 2^(a+1)-1 = 1 + 2*(2^a-1) by rw [pow_succ]; omega,
      Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide))]
    simp [ih, Nat.add_comm]

private theorem candidateDigits (n : ℕ) :
    ((2 : ℕ).digits (2^(2*n)-2^n/2)).sum = n+1 := by
  cases n with
  | zero => decide
  | succ m =>
    rw [candidate_succ, Nat.digits_base_pow_mul (by decide : 1 < 2)
      (by have := Nat.one_lt_pow (n := m+2) (by omega) (by decide : 1 < 2); omega)]
    rw [List.sum_append, mersenneDigits]; simp

private theorem tangentVal (k : ℕ) (hk : 0 < k) :
    tanCoeff k ≠ 0 ∧ padicValRat 2 (tanCoeff k) = ((2 : ℕ).digits k).sum - (1 : ℤ) := by
  have hB := bernoulliVal hk
  have hb : bernoulli (2*k) ≠ 0 := by intro h; simp [h] at hB
  have hp : 1 < (2 : ℕ)^(2*k) := Nat.one_lt_pow (by omega) (by decide)
  have hq : (2 : ℚ)^(2*k)-1 ≠ 0 := by
    have : (1 : ℚ) < 2^(2*k) := by exact_mod_cast hp
    linarith
  have ho : padicValRat 2 ((2 : ℚ)^(2*k)-1) = 0 := by
    have ht : ¬ 2 ∣ 2^(2*k)-1 := by
      have hx : 2 ∣ (2 : ℕ)^(2*k) := dvd_pow_self 2 (by omega)
      omega
    have hc : ((2^(2*k)-1 : ℕ) : ℚ) = (2 : ℚ)^(2*k)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ (2 : ℕ)^(2*k))]; push_cast; rfl
    rw [← hc, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd ht]
    rfl
  have hf := sub_one_mul_padicValNat_factorial (p := 2) (2*k)
  have hd := Nat.digit_sum_le 2 (2*k)
  simp [Nat.digits_base_mul (by decide : 1 < 2) hk] at hf hd
  have hf0 : (((2*k).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hs : (-1 : ℚ)^(k-1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht : (2 : ℚ)^(2*k) ≠ 0 := by positivity
  unfold tanCoeff
  constructor
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs ht) hq) hb) hf0
  · rw [padicValRat.div (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs ht) hq) hb) hf0,
      padicValRat.mul (by exact mul_ne_zero (mul_ne_zero hs ht) hq) hb,
      padicValRat.mul (by exact mul_ne_zero hs ht) hq,
      padicValRat.mul hs ht, padicValRat.pow, padicValRat.pow,
      padicValRat.neg, padicValRat.one, ho, hB, padicValRat.of_nat,
      show padicValRat 2 (2 : ℚ) = 1 from padicValRat.self (p := 2) (by decide)]
    omega

end A131262Proof

open A131262Proof OMA.S_oeis_a131262

theorem OMA.solution : OMA.R_oeis_a131262_R1.H1 := by
  intro n
  let k : ℕ := 2^(2*n)-2^n/2
  obtain ⟨hk, hd⟩ := candidate_bound n
  change (n : ℤ) ≤ padicValRat 2 (2*(k : ℚ)) at hd
  obtain ⟨hq, hv⟩ := tangentVal k hk
  have he : padicValRat 2 (tanCoeff k) = n := by rw [hv]; dsimp [k]; rw [candidateDigits]; omega
  refine ⟨hk, ?_⟩
  change padicValRat 2 (((tanCoeff k).num : ℚ) / (((tanCoeff k)/(2*(k : ℚ))).num : ℚ)) = n
  rw [ratioVal _ _ hq (by positivity) (by omega) (by omega), he]

