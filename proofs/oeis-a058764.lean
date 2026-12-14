import OMAStatements.S_oeis_a058764

namespace OMA.S_oeis_a058764

private theorem odd_bound (x : ℕ) (hx : 3 ≤ x) (ho : Odd x)
    (h4 : ¬ 4 ∣ x.totient) : 2 * x ≤ 3 * x.totient := by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e hp he =>
    have hpo := Odd.of_dvd_nat ho (dvd_pow_self p he.ne')
    have hpl := hp.two_le
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp, pow_succ]
    have h : 2 * p ≤ 3 * (p - 1) := by obtain ⟨t, ht⟩ := hpo; omega
    simpa only [mul_left_comm] using Nat.mul_le_mul_left (p ^ k) h
  | coprime a b ha hb hab _ _ =>
    have hao := Odd.of_dvd_nat ho (dvd_mul_right a b)
    have hbo := Odd.of_dvd_nat ho (dvd_mul_left b a)
    obtain ⟨u, hu⟩ := Nat.totient_even (show 2 < a by obtain ⟨t, ht⟩ := hao; omega)
    obtain ⟨v, hv⟩ := Nat.totient_even (show 2 < b by obtain ⟨t, ht⟩ := hbo; omega)
    exact (h4 ⟨u * v, by rw [Nat.totient_mul hab, hu, hv]; ring⟩).elim

private theorem lower (n : ℕ) : 1 < n → ∀ x, cototient x = 2 ^ n → 3 * 2 ^ (n - 1) ≤ x := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn x hx
    have hx6 : 6 ≤ x := by
      by_contra! h
      have hs : cototient x < 4 := by interval_cases x <;> decide
      exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) hn)) (hx ▸ hs)
    have he : Even x := by
      obtain ⟨a, ha⟩ := Nat.totient_even (show 2 < x by omega)
      have hle := Nat.totient_le x
      unfold cototient at hx
      rw [pow_succ] at hx
      exact ⟨a + 2 ^ n, by omega⟩
    obtain ⟨y, rfl⟩ := even_iff_two_dvd.mp he
    change 3 * 2 ^ n ≤ 2 * y
    rw [cototient, pow_succ] at hx
    rcases Nat.even_or_odd y with hy | hy
    · rw [Nat.totient_two_mul_of_even hy, ← Nat.mul_sub] at hx
      by_cases h : 1 < n
      · have hi := ih h y (show cototient y = 2 ^ n by unfold cototient; omega)
        have hn' : n = n - 1 + 1 := by omega
        conv_lhs => rw [show 2 ^ n = 2 ^ (n - 1) * 2 from hn' ▸ pow_succ 2 (n - 1)]
        omega
      · have : n = 1 := by omega
        subst n
        simpa using hx6
    · rw [Nat.totient_two_mul_of_odd hy] at hx
      have h4 : ¬ 4 ∣ y.totient := by
        intro h4
        have hpow : 4 ∣ (2 : ℕ) ^ n.succ := pow_dvd_pow 2 hn
        rw [pow_succ] at hpow
        obtain ⟨a, ha⟩ := h4
        obtain ⟨b, hb⟩ := hpow
        obtain ⟨c, hc⟩ := hy
        have hle := Nat.totient_le y
        omega
      have hb := odd_bound y (by omega) hy h4
      have hle := Nat.totient_le y
      omega

end OMA.S_oeis_a058764

open OMA.S_oeis_a058764 in
theorem OMA.solution : type_of% @OMA.S_oeis_a058764.main := by
  intro n hn
  have hw : cototient (3 * 2 ^ (n - 1)) = 2 ^ n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hc : Nat.Coprime 3 (2 ^ (k + 1)) := Nat.Coprime.pow_right _ (by decide)
    rw [cototient, show k + 2 - 1 = k + 1 by omega, Nat.totient_mul hc,
      Nat.totient_prime Nat.prime_three, Nat.totient_prime_pow_succ Nat.prime_two]
    simp only [pow_succ]
    omega
  exact le_antisymm (Nat.sInf_le hw) (le_csInf ⟨_, hw⟩ (lower n hn))
