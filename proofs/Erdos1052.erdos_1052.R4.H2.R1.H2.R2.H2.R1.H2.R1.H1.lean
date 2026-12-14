import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R4.H2.R1.H2.R2.H2.R1.H2.R1.H1: with x = q^(e/p) the cofactor (x^p+1)/(x+1) is odd, exceeds p and has p-adic valuation at most one, so it has a prime r other than p; r does not divide x+1, hence x has order 2p modulo r
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro q p e hq hq2 hp hp2 he hpe
  obtain ⟨m, rfl⟩ := hpe
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hp3 : 3 ≤ p := by
    have h := hp.two_le
    omega
  have hq3 : 3 ≤ q := by
    have h := hq.two_le
    omega
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at he
    obtain ⟨c, hc⟩ := he
    omega
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = q ^ m := ⟨_, rfl⟩
  have hx3 : 3 ≤ x := by
    rw [hx]
    have h1 : q ^ 1 ≤ q ^ m := Nat.pow_le_pow_right hq.pos (Nat.one_le_iff_ne_zero.mpr hm0)
    rw [pow_one] at h1
    omega
  have hxodd : Odd x := by
    rw [hx]
    exact hqodd.pow
  have hexp : 1 + q ^ (p * m) = x ^ p + 1 := by
    rw [hx, ← pow_mul, mul_comm m p, add_comm]
  have hgeo : ∀ v k : ℕ, ∃ G : ℕ,
      (v + 1) ^ (2 * k + 1) + 1 = (v + 1 + 1) * ((v + 1) * v * G + 1) := by
    intro v k
    induction k with
    | zero => exact ⟨0, by ring⟩
    | succ k ih =>
      obtain ⟨G, hG⟩ := ih
      refine ⟨(v + 1) ^ 2 * G + 1, ?_⟩
      have key : (v + 1) ^ (2 * (k + 1) + 1) + 1 + (v + 1) ^ 2
          = (v + 1 + 1) * ((v + 1) * v * ((v + 1) ^ 2 * G + 1) + 1) + (v + 1) ^ 2 := by
        have e1 : (v + 1) ^ (2 * (k + 1) + 1) + 1 + (v + 1) ^ 2
            = (v + 1) ^ 2 * ((v + 1) ^ (2 * k + 1) + 1) + 1 := by ring
        rw [e1, hG]
        ring
      exact Nat.add_right_cancel key
  obtain ⟨v, hv⟩ : ∃ v, x = v + 1 := ⟨x - 1, by omega⟩
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  obtain ⟨G, hG⟩ := hgeo v k
  have hveven : 2 ∣ v := by
    obtain ⟨c, hc⟩ := hxodd
    exact ⟨c, by omega⟩
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℕ, Φ = (v + 1) * v * G + 1 := ⟨_, rfl⟩
  have hΦ : x ^ p + 1 = (x + 1) * Φ := by
    rw [hΦdef, hv, hk]
    exact hG
  have hΦodd : ¬ 2 ∣ Φ := by
    rw [hΦdef]
    obtain ⟨c, hc⟩ := hveven
    rw [hc]
    rintro ⟨d, hd⟩
    have e : (2 * c + 1) * (2 * c) * G = 2 * ((2 * c + 1) * c * G) := by ring
    omega
  have h3k : ∀ n : ℕ, 2 ≤ n → 2 * (n + 1) ≤ 3 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ]
      omega
  have hbig : p * (x + 1) < x ^ p + 1 := by
    have h1 : 2 * p ≤ 3 ^ (p - 1) := by
      have h := h3k (p - 1) (by omega)
      have e : p - 1 + 1 = p := by omega
      rw [e] at h
      exact h
    have h2 : 3 ^ (p - 1) ≤ x ^ (p - 1) := Nat.pow_le_pow_left hx3 _
    have h4 : x ^ p = x ^ (p - 1) * x := by
      rw [← pow_succ]
      congr 1
      omega
    have h6 : 2 * p * x ≤ x ^ (p - 1) * x := Nat.mul_le_mul_right _ (le_trans h1 h2)
    have h8 : p * 1 ≤ p * x := Nat.mul_le_mul_left _ (by omega)
    rw [h4]
    first
      | linarith
      | nlinarith [h6, h8]
  have hΦ0 : Φ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hΦ
    omega
  have hΦ1 : Φ ≠ 1 := by
    intro h
    rw [h, mul_one] at hΦ
    have h1 : 1 * (x + 1) ≤ p * (x + 1) := Nat.mul_le_mul_right _ hp.pos
    omega
  have hΦp : Φ ≠ p := by
    intro h
    rw [h, mul_comm] at hΦ
    omega
  haveI hFp : Fact p.Prime := ⟨hp⟩
  obtain ⟨M, hMΦ, hM1, hpM⟩ : ∃ M : ℕ, M ∣ Φ ∧ M ≠ 1 ∧ ¬ p ∣ M := by
    by_cases hpΦ : p ∣ Φ
    · obtain ⟨M, hM⟩ := hpΦ
      refine ⟨M, ⟨p, by rw [hM, mul_comm]⟩, ?_, ?_⟩
      · intro h1
        rw [h1, mul_one] at hM
        exact hΦp hM
      · intro hpM
        have hp_x1 : p ∣ x + 1 := by
          have h0 : p ∣ x ^ p + 1 := by
            rw [hΦ, hM]
            exact Dvd.dvd.mul_left (Dvd.intro _ rfl) _
          have h1 : ((x ^ p + 1 : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr h0
          push_cast at h1
          rw [ZMod.pow_card] at h1
          have h2 : ((x + 1 : ℕ) : ZMod p) = 0 := by
            push_cast
            exact h1
          exact (CharP.cast_eq_zero_iff (ZMod p) p _).mp h2
        have hpx : ¬ p ∣ x := by
          intro h
          have h1 : p ∣ 1 := (Nat.dvd_add_right h).mp hp_x1
          exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
        have hlte := padicValNat.pow_add_pow hpodd hp_x1 hpx hpodd
        rw [one_pow, padicValNat.self hp.one_lt] at hlte
        have hM0 : M ≠ 0 := by
          intro h
          rw [h, mul_zero] at hM
          exact hΦ0 hM
        have hvM : 1 ≤ padicValNat p M := by
          first
            | exact one_le_padicValNat_of_dvd hM0 hpM
            | exact one_le_padicValNat_of_dvd (Nat.pos_of_ne_zero hM0) hpM
        have hvΦ : padicValNat p Φ = 1 + padicValNat p M := by
          rw [hM, padicValNat.mul hp.pos.ne' hM0, padicValNat.self hp.one_lt]
        rw [hΦ, padicValNat.mul (by omega) hΦ0] at hlte
        omega
    · exact ⟨Φ, dvd_rfl, hΦ1, hpΦ⟩
  have hr : (M.minFac).Prime := Nat.minFac_prime hM1
  have hrM : M.minFac ∣ M := Nat.minFac_dvd M
  generalize M.minFac = r at hr hrM
  have hrΦ : r ∣ Φ := hrM.trans hMΦ
  have hrp : r ≠ p := by
    intro h
    rw [h] at hrM
    exact hpM hrM
  have hrd : r ∣ x ^ p + 1 := by
    rw [hΦ]
    exact Dvd.dvd.mul_left hrΦ _
  have hr2 : r ≠ 2 := by
    intro h
    rw [h] at hrΦ
    exact hΦodd hrΦ
  have hrodd : Odd r := hr.odd_of_ne_two hr2
  haveI hFr : Fact r.Prime := ⟨hr⟩
  have hrx : ¬ r ∣ x := by
    intro h
    have h1 : r ∣ x ^ p := Dvd.dvd.pow h hp.pos.ne'
    have h2 : r ∣ 1 := (Nat.dvd_add_right h1).mp hrd
    exact hr.one_lt.ne' (Nat.dvd_one.mp h2)
  have hrx1 : ¬ r ∣ x + 1 := by
    intro h
    have hlte := padicValNat.pow_add_pow hrodd h hrx hpodd
    rw [one_pow] at hlte
    have hrp0 : padicValNat r p = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd)
    rw [hΦ, padicValNat.mul (by omega) hΦ0, hrp0] at hlte
    have hv : 1 ≤ padicValNat r Φ := by
      first
        | exact one_le_padicValNat_of_dvd hΦ0 hrΦ
        | exact one_le_padicValNat_of_dvd (Nat.pos_of_ne_zero hΦ0) hrΦ
    omega
  have hX : ((x : ℕ) : ZMod r) ^ p = -1 := by
    have h := (CharP.cast_eq_zero_iff (ZMod r) r (x ^ p + 1)).mpr hrd
    push_cast at h
    linear_combination h
  have hX1 : ((x : ℕ) : ZMod r) + 1 ≠ 0 := by
    intro h
    apply hrx1
    apply (CharP.cast_eq_zero_iff (ZMod r) r (x + 1)).mp
    push_cast
    exact h
  have hne1 : (1 : ZMod r) ≠ -1 := by
    intro h
    have h3 : ((2 : ℕ) : ZMod r) = 0 := by
      push_cast
      linear_combination h
    have h4 : r ∣ 2 := (CharP.cast_eq_zero_iff (ZMod r) r 2).mp h3
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h4)
  have hx0 : ((x : ℕ) : ZMod r) ≠ 0 := by
    intro h
    exact hrx ((CharP.cast_eq_zero_iff (ZMod r) r x).mp h)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = orderOf ((x : ℕ) : ZMod r) := ⟨_, rfl⟩
  have hpow : ((x : ℕ) : ZMod r) ^ d = 1 := by
    rw [hd]
    exact pow_orderOf_eq_one _
  have hfull : ((x : ℕ) : ZMod r) ^ (p * 2) = 1 := by
    rw [pow_mul, hX]
    norm_num
  have hdD : d ∣ p * 2 := by
    rw [hd]
    exact orderOf_dvd_of_pow_eq_one hfull
  have hdr : d ∣ r - 1 := by
    rw [hd]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  have hd2p : d = p * 2 := by
    obtain ⟨c, hc⟩ := hdD
    by_contra hne
    have hc1 : c ≠ 1 := by
      intro h
      rw [h, mul_one] at hc
      exact hne hc.symm
    have hl : (c.minFac).Prime := Nat.minFac_prime hc1
    obtain ⟨c', hc'⟩ := Nat.minFac_dvd c
    generalize c.minFac = l at hl hc'
    have hlD : l ∣ p * 2 := by
      rw [hc, hc']
      exact Dvd.dvd.mul_left (Dvd.intro _ rfl) _
    have hl2p : l = p ∨ l = 2 := by
      rcases (Nat.Prime.dvd_mul hl).mp hlD with h | h
      · left
        exact (Nat.prime_dvd_prime_iff_eq hl hp).mp h
      · right
        exact (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h
    have hde : ((x : ℕ) : ZMod r) ^ (d * c') = 1 := by rw [pow_mul, hpow, one_pow]
    rcases hl2p with h | h
    · have h1 : d * c' * p = 2 * p := by
        rw [mul_comm 2 p, hc, hc', h]
        ring
      have h2 : d * c' = 2 := Nat.eq_of_mul_eq_mul_right hp.pos h1
      rw [h2] at hde
      have h3 : (((x : ℕ) : ZMod r) - 1) * (((x : ℕ) : ZMod r) + 1) = 0 := by linear_combination hde
      rcases mul_eq_zero.mp h3 with h4 | h4
      · have h5 : ((x : ℕ) : ZMod r) = 1 := by linear_combination h4
        rw [h5, one_pow] at hX
        exact hne1 hX
      · exact hX1 h4
    · have h1 : d * c' * 2 = p * 2 := by
        rw [hc, hc', h]
        ring
      have h2 : d * c' = p := Nat.eq_of_mul_eq_mul_right (by norm_num) h1
      rw [h2, hX] at hde
      exact hne1 hde.symm
  refine ⟨r, hr, ?_, by rw [hexp]; exact hrd⟩
  rw [mul_comm 2 p, ← hd2p]
  exact hdr
