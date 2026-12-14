import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1

open scoped ArithmeticFunction.sigma

private lemma two_prime_impossible {m p q : ℕ}
    (hm_odd : Odd m) (hm1 : 1 < m) (hsq : IsSquare m)
    (hlt : p < q) (hpf : m.primeFactors = {p, q})
    (heq : 1 + (2 ^ 2 - 1) * σ 1 m = 2 * (2 ^ 1 * m)) : False := by
  have hp_mem : p ∈ m.primeFactors := by rw [hpf]; simp
  have hq_mem : q ∈ m.primeFactors := by rw [hpf]; simp
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
  have h3_eq : 2 ^ 2 - 1 = 3 := by decide
  have h4_eq : 2 * (2 ^ 1 * m) = 4 * m := by ring
  have heqNat : 1 + 3 * σ 1 m = 4 * m := by rwa [h3_eq, h4_eq] at heq
  have hp2_ne : p ≠ 2 := by
    intro h
    have h2m : 2 ∣ m := h ▸ hp_dvd
    exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr h2m)
  have hp3_ne : p ≠ 3 := by
    intro h
    have h3m : 3 ∣ m := h ▸ hp_dvd
    obtain ⟨k, hk⟩ := h3m
    omega
  have hp5 : 5 ≤ p := by
    have hge2 := hp.two_le
    have h4np : ¬ Nat.Prime 4 := by decide
    have hp4_ne : p ≠ 4 := fun h => h4np (h ▸ hp)
    omega
  have hq7 : 7 ≤ q := by
    have h6np : ¬ Nat.Prime 6 := by decide
    have hq6_ne : q ≠ 6 := fun h => h6np (h ▸ hq)
    omega
  let a : ℕ := m.factorization p
  let b : ℕ := m.factorization q
  have hm_eq : p ^ a * q ^ b = m := by
    have h := Nat.factorization_prod_pow_eq_self (by omega : m ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hlt.ne] at h
    exact h
  have ha_ne : a ≠ 0 :=
    Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp_mem)
  have hb_ne : b ≠ 0 :=
    Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hq_mem)
  obtain ⟨r, hr⟩ := hsq
  have hr_ne : r ≠ 0 := by
    intro h
    rw [h, mul_zero] at hr
    omega
  have ha2 : 2 ≤ a := by
    have ha_even : a = 2 * r.factorization p := by
      dsimp [a]
      rw [hr, Nat.factorization_mul hr_ne hr_ne, Finsupp.add_apply]
      omega
    omega
  have hb2 : 2 ≤ b := by
    have hb_even : b = 2 * r.factorization q := by
      dsimp [b]
      rw [hr, Nat.factorization_mul hr_ne hr_ne, Finsupp.add_apply]
      omega
    omega
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow a b
  have hsig : σ 1 m = σ 1 (p ^ a) * σ 1 (q ^ b) := by
    rw [← hm_eq]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  let X : ℤ := (p : ℤ) ^ a
  let Y : ℤ := (q : ℤ) ^ b
  have hsp : ((p : ℤ) - 1) * (σ 1 (p ^ a) : ℤ) = (p : ℤ) * X - 1 := by
    have h := OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1.sigma_prime_pow_int (k := a) hp
    dsimp [X]
    rw [h, pow_succ]
    ring
  have hsq_int : ((q : ℤ) - 1) * (σ 1 (q ^ b) : ℤ) = (q : ℤ) * Y - 1 := by
    have h := OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1.sigma_prime_pow_int (k := b) hq
    dsimp [Y]
    rw [h, pow_succ]
    ring
  have heqZ : (3 : ℤ) * (σ 1 (p ^ a) : ℤ) * (σ 1 (q ^ b) : ℤ) = 4 * X * Y - 1 := by
    have hz := congrArg (fun n : ℕ => (n : ℤ)) heqNat
    rw [hsig, ← hm_eq] at hz
    push_cast at hz
    dsimp [X, Y]
    linarith
  have hid : 3 * ((p : ℤ) * X - 1) * ((q : ℤ) * Y - 1) =
      ((p : ℤ) - 1) * ((q : ℤ) - 1) * (4 * X * Y - 1) := by
    calc
      3 * ((p : ℤ) * X - 1) * ((q : ℤ) * Y - 1)
          = 3 * (((p : ℤ) - 1) * (σ 1 (p ^ a) : ℤ)) *
              (((q : ℤ) - 1) * (σ 1 (q ^ b) : ℤ)) := by rw [hsp, hsq_int]
      _ = ((p : ℤ) - 1) * ((q : ℤ) - 1) *
              (3 * (σ 1 (p ^ a) : ℤ) * (σ 1 (q ^ b) : ℤ)) := by ring
      _ = ((p : ℤ) - 1) * ((q : ℤ) - 1) * (4 * X * Y - 1) := by rw [heqZ]
  have hX_ge_sq : (p : ℤ) ^ 2 ≤ X := by
    dsimp only [X]
    exact_mod_cast Nat.pow_le_pow_right hp.pos ha2
  have hY_ge_sq : (q : ℤ) ^ 2 ≤ Y := by
    dsimp only [Y]
    exact_mod_cast Nat.pow_le_pow_right hq.pos hb2
  by_cases hsmall : p = 5 ∧ q ≤ 13
  · rcases hsmall with ⟨rfl, hq13⟩
    have hX25 : (25 : ℤ) ≤ X := by
      norm_num at hX_ge_sq
      exact hX_ge_sq
    have hqZ7 : (7 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq7
    have hqZ13 : (q : ℤ) ≤ 13 := by exact_mod_cast hq13
    have hY49 : (49 : ℤ) ≤ Y := by
      have hq2 : (7 : ℤ) * 7 ≤ (q : ℤ) * (q : ℤ) :=
        mul_le_mul hqZ7 hqZ7 (by norm_num) (by linarith)
      rw [sq] at hY_ge_sq
      linarith
    have hzero : 3 * (5 * X - 1) * ((q : ℤ) * Y - 1) -
        (5 - 1) * ((q : ℤ) - 1) * (4 * X * Y - 1) = 0 := by
      push_cast at hid
      linarith
    have hfact : ((16 - (q : ℤ)) * X - 3 * (q : ℤ)) * ((16 - (q : ℤ)) * Y - 15) =
        45 * (q : ℤ) - (16 - (q : ℤ)) * (4 * (q : ℤ) - 1) := by
      have hring :
          ((16 - (q : ℤ)) * X - 3 * (q : ℤ)) * ((16 - (q : ℤ)) * Y - 15) -
            (45 * (q : ℤ) - (16 - (q : ℤ)) * (4 * (q : ℤ) - 1)) =
          (16 - (q : ℤ)) * (3 * (5 * X - 1) * ((q : ℤ) * Y - 1) -
            (5 - 1) * ((q : ℤ) - 1) * (4 * X * Y - 1)) := by ring
      rw [hzero, mul_zero] at hring
      linarith
    have h3_le : (3 : ℤ) ≤ 16 - (q : ℤ) := by linarith
    have hA : (36 : ℤ) ≤ (16 - (q : ℤ)) * X - 3 * (q : ℤ) := by
      have hmul : (3 : ℤ) * 25 ≤ (16 - (q : ℤ)) * X :=
        mul_le_mul h3_le hX25 (by norm_num) (by linarith)
      linarith
    have hB : (132 : ℤ) ≤ (16 - (q : ℤ)) * Y - 15 := by
      have hmul : (3 : ℤ) * 49 ≤ (16 - (q : ℤ)) * Y :=
        mul_le_mul h3_le hY49 (by norm_num) (by linarith)
      linarith
    have hRHS : 45 * (q : ℤ) - (16 - (q : ℤ)) * (4 * (q : ℤ) - 1) ≤ 585 := by
      have hnonneg : (0 : ℤ) ≤ (16 - (q : ℤ)) * (4 * (q : ℤ) - 1) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hLHS : (36 : ℤ) * 132 ≤
        ((16 - (q : ℤ)) * X - 3 * (q : ℤ)) * ((16 - (q : ℤ)) * Y - 15) :=
      mul_le_mul hA hB (by norm_num) (by linarith)
    linarith
  · have hprod13 : 13 ≤ (p - 4) * (q - 4) := by
      by_cases hp5_eq : p = 5
      · have hq14 : 14 ≤ q := by omega
        have h14np : ¬ Nat.Prime 14 := by decide
        have h15np : ¬ Nat.Prime 15 := by decide
        have h16np : ¬ Nat.Prime 16 := by decide
        have hq14_ne : q ≠ 14 := fun h => h14np (h ▸ hq)
        have hq15_ne : q ≠ 15 := fun h => h15np (h ▸ hq)
        have hq16_ne : q ≠ 16 := fun h => h16np (h ▸ hq)
        have hq17 : 17 ≤ q := by omega
        rw [hp5_eq]
        omega
      · have h6np : ¬ Nat.Prime 6 := by decide
        have hp6_ne : p ≠ 6 := fun h => h6np (h ▸ hp)
        have hp7 : 7 ≤ p := by omega
        have h8np : ¬ Nat.Prime 8 := by decide
        have h9np : ¬ Nat.Prime 9 := by decide
        have h10np : ¬ Nat.Prime 10 := by decide
        have hq8_ne : q ≠ 8 := fun h => h8np (h ▸ hq)
        have hq9_ne : q ≠ 9 := fun h => h9np (h ▸ hq)
        have hq10_ne : q ≠ 10 := fun h => h10np (h ▸ hq)
        have hq11 : 11 ≤ q := by omega
        have h1 : 3 ≤ p - 4 := by omega
        have h2 : 7 ≤ q - 4 := by omega
        have h3 : 3 * 7 ≤ (p - 4) * (q - 4) := Nat.mul_le_mul h1 h2
        omega
    have hprod13Z : (13 : ℤ) ≤ ((p : ℤ) - 4) * ((q : ℤ) - 4) := by
      have hp4 : 4 ≤ p := by omega
      have hq4 : 4 ≤ q := by omega
      zify [hp4, hq4] at hprod13
      exact hprod13
    have hcomb : (((p : ℤ) - 4) * ((q : ℤ) - 4) - 12) * X * Y +
        3 * (p : ℤ) * X + 3 * (q : ℤ) * Y = ((p : ℤ) - 1) * ((q : ℤ) - 1) + 3 := by
      have hring :
          (((p : ℤ) - 4) * ((q : ℤ) - 4) - 12) * X * Y +
            3 * (p : ℤ) * X + 3 * (q : ℤ) * Y - (((p : ℤ) - 1) * ((q : ℤ) - 1) + 3) =
          ((p : ℤ) - 1) * ((q : ℤ) - 1) * (4 * X * Y - 1) -
            3 * ((p : ℤ) * X - 1) * ((q : ℤ) * Y - 1) := by ring
      linarith
    have hpZ : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
    have hqZ : (7 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq7
    have hX_ge_p : (p : ℤ) ≤ X := by
      have hp2 : (p : ℤ) * 1 ≤ (p : ℤ) * (p : ℤ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [sq] at hX_ge_sq
      linarith
    have hY_ge_q : (q : ℤ) ≤ Y := by
      have hq2 : (q : ℤ) * 1 ≤ (q : ℤ) * (q : ℤ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [sq] at hY_ge_sq
      linarith
    have hXY : (p : ℤ) * (q : ℤ) ≤ X * Y :=
      mul_le_mul hX_ge_p hY_ge_q (by linarith) (by linarith)
    have hterm : (p : ℤ) * (q : ℤ) ≤ (((p : ℤ) - 4) * ((q : ℤ) - 4) - 12) * X * Y := by
      have h1 : (1 : ℤ) ≤ ((p : ℤ) - 4) * ((q : ℤ) - 4) - 12 := by linarith
      have h2 : (1 : ℤ) * (X * Y) ≤ (((p : ℤ) - 4) * ((q : ℤ) - 4) - 12) * (X * Y) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) (by linarith))
      rw [one_mul, ← mul_assoc] at h2
      exact hXY.trans h2
    have hpx_nonneg : (0 : ℤ) ≤ 3 * (p : ℤ) * X := mul_nonneg (by linarith) (by linarith)
    have hqy_nonneg : (0 : ℤ) ≤ 3 * (q : ℤ) * Y := mul_nonneg (by linarith) (by linarith)
    have hrhs_eq : ((p : ℤ) - 1) * ((q : ℤ) - 1) + 3 =
        (p : ℤ) * (q : ℤ) - (p : ℤ) - (q : ℤ) + 4 := by ring
    linarith

theorem OMA.solution :
    OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1.H1 := by
  intro m hm_odd hm1 hsq hcard heq
  obtain ⟨p, q, hpq, hpf⟩ := Finset.card_eq_two.mp hcard
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · exact two_prime_impossible hm_odd hm1 hsq hlt hpf heq
  · rw [Finset.pair_comm] at hpf
    exact two_prime_impossible hm_odd hm1 hsq hlt hpf heq
