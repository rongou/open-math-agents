import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R14.H2.R2.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R3.H2.R14.H2.R2.H2.R2
-- Credit: @YevhenDiachenko0
-- Own proof. For an odd prime p, each step z -> z ^ p (z an even power of two, z >= 4) adds a prime
-- factor to z + 1: otherwise lifting the exponent (padicValNat.pow_add_pow) gives
-- z ^ p + 1 | (z + 1) * p, which is too small. So v_p(a) <= k + 1 for every odd prime p | a, and
-- a divides 2 ^ t * (M !) ^ (k + 1).

namespace W10E1052

/-- For even `z ≥ 4` and an odd prime `p`, `z ^ p + 1` has a prime factor not dividing `z + 1`.
Otherwise lifting the exponent gives `z ^ p + 1 ∣ (z + 1) * p`, which is too small. -/
theorem new_prime {z p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hz : 4 ≤ z) (he : Even z) :
    ∃ r, r.Prime ∧ r ∣ z ^ p + 1 ∧ ¬ r ∣ z + 1 := by
  by_contra hcon
  push Not at hcon
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hN0 : z ^ p + 1 ≠ 0 := by positivity
  have hD0 : (z + 1) * p ≠ 0 := by have := hp.pos; positivity
  have hdvd : z ^ p + 1 ∣ (z + 1) * p := by
    rw [← Nat.factorization_le_iff_dvd hN0 hD0, Finsupp.le_def]
    intro r
    by_cases hr : r.Prime
    · by_cases hrN : r ∣ z ^ p + 1
      · have hrD := hcon r hr hrN
        have hr2 : r ≠ 2 := by
          rintro rfl
          obtain ⟨m, hm⟩ := he
          omega
        have hrodd : Odd r := hr.odd_of_ne_two hr2
        have hrz : ¬ r ∣ z := by
          intro h
          have h1 : r ∣ 1 := (Nat.dvd_add_right h).mp hrD
          exact hr.one_lt.ne' (Nat.dvd_one.mp h1)
        have : Fact r.Prime := ⟨hr⟩
        have lte := padicValNat.pow_add_pow (p := r) hrodd (x := z) (y := 1) hrD hrz hpodd
        rw [one_pow] at lte
        rw [Nat.factorization_def _ hr, Nat.factorization_def _ hr, lte,
          padicValNat.mul (by omega) hp.ne_zero]
      · rw [Nat.factorization_eq_zero_of_not_dvd hrN]
        exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
  have hle := Nat.le_of_dvd (by have := hp.pos; positivity) hdvd
  have hq : p - 1 < 2 ^ (p - 1) := Nat.lt_pow_self (by norm_num)
  have h4 : 4 ^ (p - 1) = 2 ^ (p - 1) * 2 ^ (p - 1) := by
    rw [← mul_pow]
    norm_num
  have hzp : z ^ p = z ^ (p - 1) * z := by
    rw [← pow_succ]
    congr 1
    omega
  have hzq : 4 ^ (p - 1) ≤ z ^ (p - 1) := Nat.pow_le_pow_left hz _
  have hpq : p ≤ 2 ^ (p - 1) := by omega
  have hpp : p * p ≤ z ^ (p - 1) := by
    calc p * p ≤ 2 ^ (p - 1) * 2 ^ (p - 1) := Nat.mul_le_mul hpq hpq
      _ = 4 ^ (p - 1) := h4.symm
      _ ≤ z ^ (p - 1) := hzq
  have hbig : p * p * z ≤ z ^ p := by
    rw [hzp]
    exact Nat.mul_le_mul_right z hpp
  have e1 : (z + 1) * p = p * z + p := by ring
  have e2 : 3 * (p * z) ≤ p * p * z := by
    have := Nat.mul_le_mul_right (p * z) hp3
    nlinarith
  have e3 : p ≤ p * z := Nat.le_mul_of_pos_right p (by omega)
  linarith

/-- Along `z_n = 2 ^ (s * p ^ (n + 1))` every step adds a new prime factor. -/
theorem chain {s p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s) :
    ∀ n : ℕ, n ≤ (2 ^ (s * p ^ (n + 1)) + 1).primeFactors.card := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hexp : 2 ≤ s * p ^ (n + 1) := by
      have h3 : 3 ≤ p ^ (n + 1) := le_trans hp3 (Nat.le_self_pow (by omega) p)
      nlinarith
    have hz4 : 4 ≤ 2 ^ (s * p ^ (n + 1)) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (s * p ^ (n + 1)) := Nat.pow_le_pow_right (by norm_num) hexp
    have hze : Even (2 ^ (s * p ^ (n + 1))) :=
      (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    obtain ⟨r, hr, hrN, hrD⟩ := new_prime hp hp2 hz4 hze
    have heq : 2 ^ (s * p ^ (n + 1 + 1)) = (2 ^ (s * p ^ (n + 1))) ^ p := by
      rw [← pow_mul, pow_succ p (n + 1), mul_assoc]
    rw [heq]
    have hd : 2 ^ (s * p ^ (n + 1)) + 1 ∣ (2 ^ (s * p ^ (n + 1))) ^ p + 1 := by
      have := Odd.nat_add_dvd_pow_add_pow (2 ^ (s * p ^ (n + 1))) 1 hpodd
      simpa using this
    have hsub : (2 ^ (s * p ^ (n + 1)) + 1).primeFactors ⊆
        ((2 ^ (s * p ^ (n + 1))) ^ p + 1).primeFactors :=
      Nat.primeFactors_mono hd (by positivity)
    have hin : r ∈ ((2 ^ (s * p ^ (n + 1))) ^ p + 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, hrN, by positivity⟩
    have hnot : r ∉ (2 ^ (s * p ^ (n + 1)) + 1).primeFactors :=
      fun h => hrD (Nat.dvd_of_mem_primeFactors h)
    have hss : (2 ^ (s * p ^ (n + 1)) + 1).primeFactors ⊂
        ((2 ^ (s * p ^ (n + 1))) ^ p + 1).primeFactors :=
      (Finset.ssubset_iff_of_subset hsub).mpr ⟨r, hin, hnot⟩
    have := Finset.card_lt_card hss
    omega

/-- The odd part of the exponent has bounded valuations. -/
theorem val_le {a p k : ℕ} (ha : a ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : (2 ^ a + 1).primeFactors.card ≤ k) : a.factorization p ≤ k + 1 := by
  set e := a.factorization p with he
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · omega
  have hs : 1 ≤ a / p ^ e := Nat.ordCompl_pos p ha
  have hc := chain hp hp2 hs (e - 1)
  have hae : a / p ^ e * p ^ (e - 1 + 1) = a := by
    rw [show e - 1 + 1 = e by omega, mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self a p
  rw [hae] at hc
  omega

theorem bound (k t M : ℕ) : ∃ A : ℕ, ∀ a : ℕ, (2 ^ a + 1).primeFactors.card ≤ k →
    padicValNat 2 a ≤ t → (∀ r ∈ a.primeFactors, r ≠ 2 → r ≤ M) → a ≤ A := by
  refine ⟨2 ^ t * M.factorial ^ (k + 1), ?_⟩
  intro a hk ht hM
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact Nat.zero_le _
  have hF0 : M.factorial ≠ 0 := (Nat.factorial_pos M).ne'
  have hA0 : 2 ^ t * M.factorial ^ (k + 1) ≠ 0 := by positivity
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero hA0)
  rw [← Nat.factorization_le_iff_dvd ha.ne' hA0, Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul]
  by_cases hp2 : p = 2
  · subst hp2
    rw [Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_def _ Nat.prime_two]
    have := Nat.zero_le ((k + 1) * M.factorial.factorization 2)
    omega
  · by_cases hpa : p ∣ a
    · have hpM : p ≤ M := hM p (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha.ne'⟩) hp2
      have hfac : 1 ≤ M.factorial.factorization p :=
        (Nat.Prime.dvd_iff_one_le_factorization hp hF0).mp (Nat.dvd_factorial hp.pos hpM)
      have he := val_le ha.ne' hp hp2 hk
      have := Nat.zero_le (t * (2 : ℕ).factorization p)
      nlinarith
    · rw [Nat.factorization_eq_zero_of_not_dvd hpa]
      exact Nat.zero_le _

end W10E1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H2_R2.H3 :=
  fun k t M => W10E1052.bound k t M
