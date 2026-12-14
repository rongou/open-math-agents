import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1

/-! Shorter proof of the `c = 9` slice. -/

-- Shortens @bioshazard's merged #39594 by normalizing the transformed balance directly.
-- Step Erdos1052.erdos_1052.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1
-- Credit: @ivillar. Uses Graham1052.core (Graham 1989), the accepted proof by @adammcarter
-- (proofs/Erdos1052.erdos_1052.R1.H1.lean) as inlined in the reduction file.
-- Strategy. For c = 9, u = 10 (2^a + 1). Then 5 divides the left side, so 5 is in S; removing 5
-- (factor 6 / 5) and adding 3 (factor 4 / 3) turns the c = 9 equation into Graham's balance
-- equation (2^a + 1) prod (p + 1) = 2^(a+1) prod p for T = (S minus 5) plus 3, hence a is 1, 2 or 6.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1.H1 := by
  apply (Finset.range 10).finite_toSet.subset
  rintro a ⟨h5, S, -, -, hS, hE⟩
  have ha0 : a ≠ 0 := by omega
  have h2m : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have h9 : (9 : ℕ) = 3 ^ 2 := rfl
  have hpf : (2 ^ a * 9).primeFactors = {2, 3} := by
    rw [Nat.primeFactors_mul h2m (by norm_num), Nat.primeFactors_prime_pow ha0 Nat.prime_two, h9,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
    rfl
  have hf : (2 ^ a * 9).factorization = Finsupp.single 2 a + Finsupp.single 3 2 := by
    rw [Nat.factorization_mul h2m (by norm_num), h9,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
  rw [hpf, Finset.prod_pair (by norm_num), hf] at hE
  simp at hE
  -- hE : (1 + 2 ^ a) * (1 + 3 ^ 2) * ∏ (1 + p) = 2 * (2 ^ a * 9) * ∏ p
  have hb2 : 2 ∣ 2 ^ a * 9 := dvd_mul_of_dvd_left (dvd_pow_self 2 ha0) 9
  have hb3 : 3 ∣ 2 ^ a * 9 := dvd_mul_of_dvd_right (by norm_num) _
  -- 5 ∈ S
  have h5S : 5 ∈ S := by
    have hd : 5 ∣ 2 * (2 ^ a * 9) * ∏ p ∈ S, p := by
      rw [← hE]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by norm_num) _) _
    have h5p : Nat.Prime 5 := by decide
    norm_num [h5p.dvd_mul, h5p.prime.dvd_pow_iff_dvd ha0] at hd
    obtain ⟨p, hp, h5p'⟩ := (Prime.dvd_finsetProd_iff h5p.prime _).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq h5p (hS p hp).1).mp h5p') ▸ hp
  set T := S.erase 5 with hT
  have h3T : 3 ∉ T := fun h => (hS 3 (Finset.mem_of_mem_erase h)).2 hb3
  have hP : ∀ p ∈ insert 3 T, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨Nat.prime_three, by norm_num⟩
    · have := hS p (Finset.mem_of_mem_erase hp)
      exact ⟨this.1, fun h => this.2 (h ▸ hb2)⟩
  have e1 : ∏ p ∈ S, (1 + p) = 6 * ∏ p ∈ T, (p + 1) := by
    rw [← Finset.mul_prod_erase S _ h5S, hT]
    simp [add_comm]
  have e2 : ∏ p ∈ S, p = 5 * ∏ p ∈ T, p := by
    rw [← Finset.mul_prod_erase S _ h5S]
  rw [e1, e2] at hE
  have E : (2 ^ a + 1) * ∏ p ∈ insert 3 T, (p + 1) = 2 ^ (a + 1) * ∏ p ∈ insert 3 T, p := by
    rw [Finset.prod_insert h3T, Finset.prod_insert h3T, pow_succ]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 15)
    convert hE using 1 <;> ring
  rcases OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052.core hP E (by omega) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]


