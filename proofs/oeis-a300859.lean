import OMAStatements.S_oeis_a300859

namespace OMA.A300859Aux
open ArithmeticFunction

lemma card_div_pp {p : ℕ} (hp : p.Prime) (i : ℕ) : (p ^ i).divisors.card = i + 1 := by
  rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hp]

lemma tot_pp {p : ℕ} (hp : p.Prime) (i : ℕ) : (p ^ (i + 1)).totient + p ^ i = p ^ (i + 1) := by
  rw [Nat.totient_prime_pow_succ hp, pow_succ]
  have := hp.one_lt
  rcases p with _ | p
  · omega
  · simp [mul_comm]; ring

lemma le_pow {p : ℕ} (hp : 2 ≤ p) (m : ℕ) : m + 1 ≤ p ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; nlinarith

end OMA.A300859Aux

open OMA.A300859Aux in
open OMA.S_oeis_a300859 in
theorem OMA.solution : type_of% @OMA.S_oeis_a300859.main := by
  rintro k ⟨p, e, hp, he, rfl⟩ hrec
  have hp2 := hp.two_le
  -- f (p^e) value
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  have fk : f (p ^ (m + 1)) = p ^ m + 1 - (m + 2) := by
    unfold f
    have h1 := tot_pp hp m
    have h2 := card_div_pp hp (m + 1)
    rw [h2]
    omega
  rcases Nat.lt_or_ge m 1 with hm | hm
  · -- e = 1, use j = 1
    have : m = 0 := by omega
    subst this
    have h := hrec 1 (by simpa using hp.one_lt)
    have : f 1 = 0 := by decide
    rw [pow_zero] at fk
    omega
  rcases Nat.eq_or_lt_of_le hp2 with h2 | hp3
  · subst h2
    -- p = 2
    rcases Nat.lt_or_ge m 3 with hm3 | hm3
    · interval_cases m
      · have h := hrec 1 (by norm_num)
        have : f 1 = 0 := by decide
        have : f 4 = 0 := by decide
        simp at h; omega
      · have h := hrec 6 (by norm_num)
        have : f 6 = 1 := by decide
        have : f 8 = 1 := by decide
        simp at h; omega
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + 3 := ⟨m - 3, by omega⟩
      -- j = 15 * 2^t
      have h16 : (2:ℕ) ^ (t + 3 + 1) = 16 * 2 ^ t := by ring
      have hpos : 0 < 2 ^ t := by positivity
      have hj : 15 * 2 ^ t < 2 ^ (t + 3 + 1) := by rw [h16]; omega
      have h := hrec _ hj
      have cop : Nat.Coprime 15 (2 ^ t) := by
        apply Nat.Coprime.pow_right; norm_num
      have ht : (15 * 2 ^ t).totient = 8 * (2 ^ t).totient := by
        rw [Nat.totient_mul cop]; rfl
      have hd : (15 * 2 ^ t).divisors.card = 4 * (t + 1) := by
        rw [Nat.Coprime.card_divisors_mul cop, card_div_pp Nat.prime_two]; rfl
      have htot : 2 * (2 ^ t).totient ≤ 2 ^ t + 1 := by
        rcases t with _ | t
        · simp
        · have := tot_pp Nat.prime_two t; rw [pow_succ] at *; omega
      have hle := le_pow (le_refl 2) t
      have e1 : (2:ℕ) ^ (t + 3) = 8 * 2 ^ t := by rw [pow_add]; ring
      have fj : f (15 * 2 ^ t) = 1 + 15 * 2 ^ t - 8 * (2 ^ t).totient - 4 * (t + 1) := by
        unfold f; rw [ht, hd]
      rw [e1] at fk
      rw [fj, fk] at h
      omega
  · -- odd p ≥ 3, j = 2 * p^m
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    have hpow : 0 < p ^ (t + 1) := by positivity
    have hj : 2 * p ^ (t + 1) < p ^ (t + 1 + 1) := by
      rw [pow_succ p (t + 1)]; nlinarith
    have h := hrec _ hj
    have cop : Nat.Coprime 2 (p ^ (t + 1)) := by
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
    have ht : (2 * p ^ (t + 1)).totient + p ^ t = p ^ (t + 1) := by
      rw [Nat.totient_mul cop, Nat.totient_two, one_mul]; exact tot_pp hp t
    have hd : (2 * p ^ (t + 1)).divisors.card = 2 * (t + 2) := by
      rw [Nat.Coprime.card_divisors_mul cop, card_div_pp hp, Nat.Prime.divisors Nat.prime_two]; rfl
    have hle := le_pow hp2 t
    have fj : f (2 * p ^ (t + 1)) = 1 + 2 * p ^ (t + 1) - (2 * p ^ (t + 1)).totient - 2 * (t + 2) := by
      unfold f; rw [hd]
    rw [fj, fk] at h
    omega

-- The statement statements/oeis-a300859.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
