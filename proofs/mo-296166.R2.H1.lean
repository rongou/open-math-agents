import OMAReductions.R_mo_296166_R2

/-!
# mo-296166, step R2.H1 (Petrov's case)

Credit: @bigdegenenergy.

If `n = 2m + 1` is odd, a strong probable prime, and `m` is prime, then `n` is prime.
Sketch: for `m` odd prime, strong probable primality forces `2^(2m) ≡ 1 (mod n)`.  For a prime
`p ∣ n`, the order of `2` mod `p` divides `2m`; if `m` divides it then `p > m`, so `p = n`;
otherwise it divides `2`, so `p = 3`.  If `n` were composite, all its prime factors would be `3`,
so `9 ∣ n`; but then `2^(2m) ≡ 1 (mod 9)` forces `3 ∣ m`, i.e. `m = 3`, `n = 7`, absurd.
-/

lemma mo296166_core (m : ℕ) (hm : m.Prime) (hm2 : m ≠ 2)
    (h : (2 : ℤ) ^ (2 * m) ≡ 1 [ZMOD ((2 * m + 1 : ℕ) : ℤ)]) : (2 * m + 1).Prime := by
  by_contra hn
  have hm1 := hm.one_lt
  have key : ∀ p : ℕ, p.Prime → p ∣ 2 * m + 1 → p = 3 := by
    intro p hp hpn
    haveI := Fact.mk hp
    have h1 : (2 : ZMod p) ^ (2 * m) = 1 := by
      have hd : ((2 * m + 1 : ℕ) : ℤ) ∣ 1 - 2 ^ (2 * m) := Int.modEq_iff_dvd.1 h
      have hd2 : (p : ℤ) ∣ 1 - 2 ^ (2 * m) := dvd_trans (Int.natCast_dvd_natCast.2 hpn) hd
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (1 - 2 ^ (2 * m)) p).2 hd2
      push_cast at this
      exact (sub_eq_zero.1 this).symm
    have ha : (2 : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at h1
      exact zero_ne_one h1
    have hord : orderOf (2 : ZMod p) ∣ 2 * m := orderOf_dvd_of_pow_eq_one h1
    by_cases hmd : m ∣ orderOf (2 : ZMod p)
    · exfalso
      apply hn
      have h3 : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one ha
      have h4 : m ∣ p - 1 := dvd_trans hmd h3
      have hp2 := hp.two_le
      have h5 : m ≤ p - 1 := Nat.le_of_dvd (by omega) h4
      obtain ⟨k, hk⟩ := hpn
      have hk0 : k ≠ 0 := by
        rintro rfl
        omega
      have hk1 : k < 2 := by
        by_contra hc
        have h7 := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
        omega
      have hk2 : k = 1 := by omega
      subst hk2
      have : 2 * m + 1 = p := by omega
      rw [this]
      exact hp
    · have hcop : Nat.Coprime (orderOf (2 : ZMod p)) m :=
        Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hm).2 hmd)
      have h2 : orderOf (2 : ZMod p) ∣ 2 := hcop.dvd_of_dvd_mul_right hord
      have h22 : (2 : ZMod p) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 h2
      have h30 : ((3 : ℕ) : ZMod p) = 0 := by
        push_cast
        linear_combination h22
      have : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).1 h30
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 this
  have h3 : 3 ∣ 2 * m + 1 := by
    have hd := Nat.minFac_dvd (2 * m + 1)
    rw [key _ (Nat.minFac_prime (by omega)) hd] at hd
    exact hd
  obtain ⟨k, hk⟩ := h3
  have hk1 : k ≠ 1 := by
    rintro rfl
    omega
  have hkd : k ∣ 2 * m + 1 := Dvd.intro_left 3 hk.symm
  have h3k : 3 ∣ k := by
    have hd := Nat.minFac_dvd k
    have := key _ (Nat.minFac_prime hk1) (dvd_trans hd hkd)
    rw [this] at hd
    exact hd
  have h9 : 9 ∣ 2 * m + 1 := by
    obtain ⟨j, hj⟩ := h3k
    exact ⟨j, by omega⟩
  have h9' : (2 : ℤ) ^ (2 * m) % 9 = 1 := by
    have := Int.ModEq.of_dvd (show (9 : ℤ) ∣ ((2 * m + 1 : ℕ) : ℤ) by exact_mod_cast h9) h
    simpa [Int.ModEq] using this
  have hm3 : ¬ 3 ∣ m := by
    intro h3m
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hm).1 h3m
    subst this
    omega
  have e : (2 : ℤ) ^ (2 * m) = 64 ^ (m / 3) * 2 ^ (2 * (m % 3)) := by
    rw [show (64 : ℤ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_add]
    congr 1
    omega
  have h64 : (64 : ℤ) ^ (m / 3) % 9 = 1 := by
    have : (64 : ℤ) ^ (m / 3) ≡ 1 ^ (m / 3) [ZMOD 9] :=
      Int.ModEq.pow _ (by unfold Int.ModEq; norm_num)
    unfold Int.ModEq at this
    simpa using this
  have ht : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rw [e] at h9'
  rcases ht with ht | ht
  · rw [ht, Int.mul_emod, h64] at h9'
    norm_num at h9'
  · rw [ht, Int.mul_emod, h64] at h9'
    norm_num at h9'

theorem OMA.solution : OMA.R_mo_296166_R2.H1 := by
  intro n hn hspn hp
  obtain ⟨k, rfl⟩ := hn
  have hk : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hk] at hp
  rcases hspn with h2 | ⟨hpos, d, s, hd, hds, hcase⟩
  · omega
  · by_cases hk2 : k = 2
    · subst hk2
      norm_num
    · have hkodd := hp.odd_of_ne_two hk2
      have hds' : d * 2 ^ s = 2 * k := by omega
      have hs : s = 1 := by
        rcases s with _ | _ | s
        · exfalso
          simp at hds'
          obtain ⟨e, he⟩ := hd
          omega
        · rfl
        · exfalso
          have h4 : d * 2 ^ (s + 2) = 4 * (d * 2 ^ s) := by ring
          obtain ⟨X, hX⟩ : ∃ X, X = d * 2 ^ s := ⟨_, rfl⟩
          rw [h4, ← hX] at hds'
          obtain ⟨e, he⟩ := hkodd
          omega
      subst hs
      have hdk : d = k := by omega
      subst hdk
      apply mo296166_core d hp hk2
      rcases hcase with h | ⟨r, hr, h⟩
      · have h' : (2 : ℤ) ^ d ≡ 1 [ZMOD ((2 * d + 1 : ℕ) : ℤ)] := by exact_mod_cast h
        have e : (2 : ℤ) ^ (2 * d) = ((2 : ℤ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
        rw [e]
        have h2 := h'.pow 2
        rwa [one_pow] at h2
      · have hr0 : r = 0 := by omega
        subst hr0
        simp only [pow_zero, mul_one] at h
        have e : (2 : ℤ) ^ (2 * d) = ((2 : ℤ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
        rw [e]
        have h2 := h.pow 2
        rwa [neg_one_sq] at h2
