import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R3.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R3.H1.R2
-- Credit: @benjorgensen02-glitch
-- The steps writing u as (1 + 2 ^ a) times the core product are reused from the theorem
-- balance_le of the proposed split Erdos1052.erdos_1052.R2.H2.R19 by the same author.
--
-- Idea: compare powers of 2 on both sides. The right side has exactly a + 1 of them. The factor
-- 1 + 2 ^ a is odd, every core factor 1 + q ^ e and every factor 1 + s with s in S is even.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2.H1 := by
  intro c a hc ha S
  dsimp only
  intro hS4 hS heq p r hp hr hpr
  have hc0 : c ≠ 0 := by
    intro h
    rw [h] at hc
    simp at hc
  have ha0 : a ≠ 0 := by omega
  have h2a : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2c : ¬ 2 ∣ c := hc.not_two_dvd_nat
  have h2mem : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2a hc0, Nat.primeFactors_prime_pow ha0 Nat.prime_two,
      Finset.insert_eq]
  have hfac : ∀ q, (2 ^ a * c).factorization q =
      (2 ^ a).factorization q + c.factorization q := by
    intro q
    rw [Nat.factorization_mul h2a hc0, Finsupp.add_apply]
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [hfac, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, add_zero]
  have hfacq : ∀ q ∈ c.primeFactors, (2 ^ a * c).factorization q = c.factorization q := by
    intro q hq
    have hq2 : q ≠ 2 := fun h => h2mem (h ▸ hq)
    rw [hfac, Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, zero_add]
  have hu : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    rw [hpf, Finset.prod_insert h2mem, hfac2]
    congr 1
    exact Finset.prod_congr rfl fun q hq => by rw [hfacq q hq]
  rw [hu] at heq
  have hcore0 : ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => by omega
  have hS1 : ∏ s ∈ S, (1 + s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => by omega
  have hS2 : ∏ s ∈ S, s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s hs => (hS s hs).1.ne_zero
  have hseed0 : 1 + 2 ^ a ≠ 0 := by
    rw [add_comm]
    exact Nat.succ_ne_zero _
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero h2a hc0
  have hseed2 : (1 + 2 ^ a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have h' : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
    have : 2 ∣ 1 := (Nat.dvd_add_left h').mp h
    omega
  have hodd : ∀ s ∈ S, ¬ 2 ∣ s := by
    intro s hs h
    have h2s : 2 = s := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS s hs).1).mp h
    apply (hS s hs).2
    rw [← h2s]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 ha0) c
  have hw := congrArg (fun m : ℕ => m.factorization 2) heq
  rw [Nat.factorization_mul (mul_ne_zero hseed0 hcore0) hS1,
    Nat.factorization_mul hseed0 hcore0,
    Nat.factorization_mul (mul_ne_zero two_ne_zero hb0) hS2,
    Nat.factorization_mul two_ne_zero hb0] at hw
  simp only [Finsupp.add_apply] at hw
  rw [hseed2, hfac2, Nat.prime_two.factorization_self,
    Nat.factorization_prod_apply (fun q _ => by omega),
    Nat.factorization_prod_apply (fun s _ => by omega),
    Nat.factorization_prod_apply (fun s hs => (hS s hs).1.ne_zero)] at hw
  have hzero : ∑ s ∈ S, s.factorization 2 = 0 :=
    Finset.sum_eq_zero fun s hs => Nat.factorization_eq_zero_of_not_dvd (hodd s hs)
  rw [hzero] at hw
  have hcore : c.primeFactors.card ≤
      ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq2 : q ≠ 2 := fun h => h2mem (h ▸ hq)
    have hqo : Odd q := (Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2
    have hev : 2 ∣ 1 + q ^ c.factorization q := by
      rw [add_comm]
      exact (hqo.pow.add_one).two_dvd
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) hev
  have hrmem : r ∈ S.erase p := Finset.mem_erase.mpr ⟨hpr.symm, hr⟩
  have hsplit : (1 + p).factorization 2 + ((1 + r).factorization 2 +
      ∑ s ∈ (S.erase p).erase r, (1 + s).factorization 2) =
      ∑ s ∈ S, (1 + s).factorization 2 := by
    rw [Finset.add_sum_erase (S.erase p) (fun s => (1 + s).factorization 2) hrmem,
      Finset.add_sum_erase S (fun s => (1 + s).factorization 2) hp]
  have hrest : S.card - 2 ≤ ∑ s ∈ (S.erase p).erase r, (1 + s).factorization 2 := by
    have hcard : ((S.erase p).erase r).card = S.card - 2 := by
      rw [Finset.card_erase_of_mem hrmem, Finset.card_erase_of_mem hp]
      omega
    rw [← hcard, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun s hs => ?_
    have hsS : s ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
    have hso : Odd s := (hS s hsS).1.odd_of_ne_two fun h => hodd s hsS (by rw [h])
    have hev : 2 ∣ 1 + s := by
      rw [add_comm]
      exact (hso.add_one).two_dvd
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) hev
  have hmain : c.primeFactors.card + (1 + p).factorization 2 + (1 + r).factorization 2 +
      (S.card - 2) ≤ a + 1 := by omega
  refine ⟨hmain, ?_⟩
  show 2 ^ (1 + p).factorization 2 * 2 ^ (1 + r).factorization 2 ≤ 2 ^ (a - 1)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
