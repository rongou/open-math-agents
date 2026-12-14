import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R6.H3.R1.H3.R1.H2.R2.H2.R1.H1: with x = 2^(2^t q^(j-1)), the cofactor (x^q+1)/(x+1) exceeds q and contains q at most once, so it has a prime p other than q; p does not divide x+1, which forces the order of 2 mod p to be all of 2^(t+1) q^j
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H2_R1.H1 := by
  intro t q j hq hq2 hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hi : 1 ≤ i := by omega
  haveI hFq : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by
    have h := hq.two_le
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ t * q ^ i := ⟨_, rfl⟩
  have hn3 : 3 ≤ n := by
    have h1 : q ^ 1 ≤ q ^ i := Nat.pow_le_pow_right hq.pos hi
    rw [pow_one] at h1
    have h2 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 1 * q ^ i ≤ 2 ^ t * q ^ i := Nat.mul_le_mul_right _ h2
    rw [one_mul] at h3
    rw [hn]
    exact le_trans (le_trans hq3 h1) h3
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = 2 ^ n := ⟨_, rfl⟩
  have hexp : 2 ^ (2 ^ t * q ^ (i + 1)) + 1 = x ^ q + 1 := by
    have e : 2 ^ t * q ^ (i + 1) = 2 ^ t * q ^ i * q := by ring
    rw [e, hx, ← pow_mul, hn]
  have hx8 : 8 ≤ x := by
    rw [hx]
    have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) hn3
    have e : (2:ℕ) ^ 3 = 8 := by norm_num
    rw [e] at h
    exact h
  have hxeven : 2 ∣ x := by
    rw [hx]
    exact dvd_pow_self 2 (by omega)
  have hdvd : x + 1 ∣ x ^ q + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow x 1 hqodd
    rwa [one_pow] at h
  obtain ⟨Φ, hΦ⟩ := hdvd
  have hΦ0 : Φ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hΦ
    omega
  have hbig : q * (x + 1) < x ^ q + 1 := by
    have h1 : q < 2 ^ q := by
      first
        | exact Nat.lt_two_pow_self
        | exact Nat.lt_two_pow_self _
    have h2 : 2 ^ (q + 1) ≤ x ^ (q - 1) := by
      rw [hx, ← pow_mul]
      apply Nat.pow_le_pow_right (by norm_num)
      have h3 : 3 * (q - 1) ≤ n * (q - 1) := Nat.mul_le_mul_right _ hn3
      omega
    have h4 : x ^ q = x ^ (q - 1) * x := by
      rw [← pow_succ]
      congr 1
      omega
    have h5 : 2 ^ (q + 1) = 2 * 2 ^ q := by
      rw [pow_succ]
      ring
    have h6 : 2 ^ (q + 1) * x ≤ x ^ (q - 1) * x := Nat.mul_le_mul_right _ h2
    have h7 : q * x < 2 ^ q * x := mul_lt_mul_of_pos_right h1 (by omega)
    have h8 : q * 1 ≤ q * x := Nat.mul_le_mul_left _ (by omega)
    rw [h4]
    rw [h5] at h6
    first
      | linarith
      | nlinarith [h6, h7, h8]
  have hΦ1 : Φ ≠ 1 := by
    intro h
    rw [h, mul_one] at hΦ
    have h1 : 1 * (x + 1) ≤ q * (x + 1) := Nat.mul_le_mul_right _ hq.pos
    omega
  have hΦq : Φ ≠ q := by
    intro h
    rw [h, mul_comm] at hΦ
    omega
  obtain ⟨M, hMΦ, hM1, hqM⟩ : ∃ M : ℕ, M ∣ Φ ∧ M ≠ 1 ∧ ¬ q ∣ M := by
    by_cases hqΦ : q ∣ Φ
    · obtain ⟨M, hM⟩ := hqΦ
      refine ⟨M, ⟨q, by rw [hM, mul_comm]⟩, ?_, ?_⟩
      · rintro rfl
        exact hΦq (by rw [hM, mul_one])
      · intro hqM
        have hq_x1 : q ∣ x + 1 := by
          have h0 : q ∣ x ^ q + 1 := by
            rw [hΦ, hM]
            exact Dvd.dvd.mul_left (Dvd.intro _ rfl) _
          have h1 : ((x ^ q + 1 : ℕ) : ZMod q) = 0 := (CharP.cast_eq_zero_iff (ZMod q) q _).mpr h0
          push_cast at h1
          rw [ZMod.pow_card] at h1
          have h2 : ((x + 1 : ℕ) : ZMod q) = 0 := by
            push_cast
            exact h1
          exact (CharP.cast_eq_zero_iff (ZMod q) q _).mp h2
        have hqx : ¬ q ∣ x := by
          intro h
          have h1 : q ∣ 1 := (Nat.dvd_add_right h).mp hq_x1
          exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
        have hlte := padicValNat.pow_add_pow hqodd hq_x1 hqx hqodd
        rw [one_pow, padicValNat.self hq.one_lt] at hlte
        have hM0 : M ≠ 0 := by
          rintro rfl
          rw [mul_zero] at hM
          exact hΦ0 hM
        have hvM : 1 ≤ padicValNat q M := by
          first
            | exact one_le_padicValNat_of_dvd hM0 hqM
            | exact one_le_padicValNat_of_dvd (Nat.pos_of_ne_zero hM0) hqM
            | (have h := Nat.Prime.factorization_pos_of_dvd hq hM0 hqM
               rw [Nat.factorization_def _ hq] at h
               exact h)
        have hvΦ : padicValNat q Φ = 1 + padicValNat q M := by
          rw [hM, padicValNat.mul hq.pos.ne' hM0, padicValNat.self hq.one_lt]
        rw [hΦ, padicValNat.mul (by omega) hΦ0] at hlte
        omega
    · exact ⟨Φ, dvd_rfl, hΦ1, hqΦ⟩
  have hp : (M.minFac).Prime := Nat.minFac_prime hM1
  have hpM : M.minFac ∣ M := Nat.minFac_dvd M
  generalize M.minFac = p at hp hpM
  have hpΦ : p ∣ Φ := hpM.trans hMΦ
  have hpq : p ≠ q := by
    intro h
    rw [h] at hpM
    exact hqM hpM
  have hpd : p ∣ x ^ q + 1 := by
    rw [hΦ]
    exact Dvd.dvd.mul_left hpΦ _
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hpd
    have h1 : 2 ∣ x ^ q := Dvd.dvd.pow hxeven hq.pos.ne'
    have h2 : 2 ∣ 1 := (Nat.dvd_add_right h1).mp hpd
    omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  haveI hFp : Fact p.Prime := ⟨hp⟩
  have hpx : ¬ p ∣ x := by
    intro h
    rw [hx] at h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have hpx1 : ¬ p ∣ x + 1 := by
    intro h
    have hlte := padicValNat.pow_add_pow hpodd h hpx hqodd
    rw [one_pow] at hlte
    have hpq0 : padicValNat p q = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
    rw [hΦ, padicValNat.mul (by omega) hΦ0, hpq0] at hlte
    have hv : 1 ≤ padicValNat p Φ := by
      first
        | exact one_le_padicValNat_of_dvd hΦ0 hpΦ
        | exact one_le_padicValNat_of_dvd (Nat.pos_of_ne_zero hΦ0) hpΦ
        | (have h := Nat.Prime.factorization_pos_of_dvd hp hΦ0 hpΦ
           rw [Nat.factorization_def _ hp] at h
           exact h)
    omega
  have hX : ((2 : ZMod p) ^ n) ^ q = -1 := by
    have h := (CharP.cast_eq_zero_iff (ZMod p) p (x ^ q + 1)).mpr hpd
    rw [hx] at h
    push_cast at h
    linear_combination h
  have hX1 : (2 : ZMod p) ^ n + 1 ≠ 0 := by
    intro h
    apply hpx1
    rw [hx]
    apply (CharP.cast_eq_zero_iff (ZMod p) p (2 ^ n + 1)).mp
    push_cast
    exact h
  have hne1 : (1 : ZMod p) ≠ -1 := by
    intro h
    have h3 : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination h
    have h4 : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h3
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h4)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = orderOf (2 : ZMod p) := ⟨_, rfl⟩
  have hpow : (2 : ZMod p) ^ d = 1 := by
    rw [hd]
    exact pow_orderOf_eq_one 2
  have hD1 : 2 ^ (t + 1) * q ^ (i + 1) = (n * q) * 2 := by
    rw [hn]
    ring
  have hD2 : 2 ^ (t + 1) * q ^ (i + 1) = (n * 2) * q := by
    rw [hn]
    ring
  have hfull : (2 : ZMod p) ^ (2 ^ (t + 1) * q ^ (i + 1)) = 1 := by
    rw [hD1, pow_mul, pow_mul, hX]
    norm_num
  have hdD : d ∣ 2 ^ (t + 1) * q ^ (i + 1) := by
    rw [hd]
    exact orderOf_dvd_of_pow_eq_one hfull
  refine ⟨p, hp, hp2, by rw [hexp]; exact hpd, ?_⟩
  rw [← hd]
  obtain ⟨e, he⟩ := hdD
  by_contra hne
  have he1 : e ≠ 1 := by
    intro h
    rw [h, mul_one] at he
    exact hne he.symm
  have hl : (e.minFac).Prime := Nat.minFac_prime he1
  obtain ⟨e', he'⟩ := Nat.minFac_dvd e
  generalize e.minFac = l at hl he'
  have hlD : l ∣ 2 ^ (t + 1) * q ^ (i + 1) := by
    rw [he, he']
    exact Dvd.dvd.mul_left (Dvd.intro _ rfl) _
  have hl2q : l = 2 ∨ l = q := by
    rcases (Nat.Prime.dvd_mul hl).mp hlD with h | h
    · left
      exact (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h)
    · right
      exact (Nat.prime_dvd_prime_iff_eq hl hq).mp (hl.dvd_of_dvd_pow h)
  have hde : (2 : ZMod p) ^ (d * e') = 1 := by rw [pow_mul, hpow, one_pow]
  rcases hl2q with h | h
  · have h1 : d * e' * 2 = n * q * 2 := by
      rw [← hD1, he, he', h]
      ring
    have h2 : d * e' = n * q := Nat.eq_of_mul_eq_mul_right (by norm_num) h1
    rw [h2, pow_mul, hX] at hde
    exact hne1 hde.symm
  · have h1 : d * e' * q = n * 2 * q := by
      rw [← hD2, he, he', h]
      ring
    have h2 : d * e' = n * 2 := Nat.eq_of_mul_eq_mul_right hq.pos h1
    rw [h2, pow_mul] at hde
    have h3 : ((2 : ZMod p) ^ n - 1) * ((2 : ZMod p) ^ n + 1) = 0 := by linear_combination hde
    rcases mul_eq_zero.mp h3 with h4 | h4
    · have h5 : (2 : ZMod p) ^ n = 1 := by linear_combination h4
      rw [h5, one_pow] at hX
      exact hne1 hX
    · exact hX1 h4
