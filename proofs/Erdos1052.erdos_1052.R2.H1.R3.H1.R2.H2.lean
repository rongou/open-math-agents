import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H2

For any unitary perfect number `n` with at least four simple odd prime factors (`4 ≤ S.card`),
we prove `3 ≤ n.factorization 2` (in fact `5 ≤ n.factorization 2` via `small_two_exponent`),
bound the repeated-prime rational unitary abundancy factor by `4 / 3` via `odd_square_tail`,
and deduce the lower bound `4 / 3 ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹)` from the exact abundancy equation.

Credit: @cole-dexter
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2.H2 := by
  intro n hn S R h4 hrat
  have ha5 : 5 ≤ n.factorization 2 := by
    by_contra! hlt
    have hsmall := OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn hlt
    have h180 : n ∣ 2 ^ 2 * (3 ^ 2 * 5) := by
      rcases hsmall with rfl | rfl | rfl <;> decide
    have hsub3 : S ⊆ {2, 3, 5} := by
      intro p hp
      have hp_mem := (Finset.mem_filter.mp hp).1
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpd : p ∣ 2 ^ 2 * (3 ^ 2 * 5) := (Nat.dvd_of_mem_primeFactors hp_mem).trans h180
      rcases hpp.dvd_mul.mp hpd with h2 | h35
      · have heq := (Nat.prime_two.dvd_iff_eq hpp.ne_one).mp (hpp.dvd_of_dvd_pow h2)
        simp [heq.symm]
      · rcases hpp.dvd_mul.mp h35 with h3 | h5
        · have heq := (Nat.prime_three.dvd_iff_eq hpp.ne_one).mp (hpp.dvd_of_dvd_pow h3)
          simp [heq.symm]
        · have heq := (Nat.prime_five.dvd_iff_eq hpp.ne_one).mp h5
          simp [heq.symm]
    have hle3 : S.card ≤ 3 := (Finset.card_le_card hsub3).trans (by decide)
    omega
  have ha3 : 3 ≤ n.factorization 2 := by omega
  have hR_le : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 := by
    have hpoint : ∀ q ∈ R, 1 + ((q : ℚ) ^ n.factorization q)⁻¹ ≤ 1 + ((q : ℚ) ^ 2)⁻¹ := by
      intro q hq
      obtain ⟨hq_mem, _, hq_ne1⟩ := Finset.mem_filter.mp hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_pos : 0 < n.factorization q :=
        hqp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq_mem)
      have hqe2 : 2 ≤ n.factorization q := by omega
      have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hqp.one_le
      have hq0 : (0 : ℚ) < q := by positivity
      have hinv : ((q : ℚ) ^ n.factorization q)⁻¹ ≤ ((q : ℚ) ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hq0) (pow_le_pow_right₀ hq1 hqe2)
      linarith
    have hprod_le :
        (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ 2)⁻¹) :=
      Finset.prod_le_prod (fun _ _ => by positivity) hpoint
    have htail := OMA.R_Erdos1052_erdos_1052_R2.odd_square_tail R 3 (le_refl 3) (fun q hq => by
      obtain ⟨hq_mem, hq2, _⟩ := Finset.mem_filter.mp hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have h2 := hqp.two_le
      exact ⟨by omega, hqp.odd_of_ne_two hq2⟩)
    norm_num at htail
    exact hprod_le.trans htail
  have hS_ge : (4 / 3 : ℚ) ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) := by
    have h2_inv : ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ ((2 : ℚ) ^ 3)⁻¹ :=
      inv_anti₀ (by norm_num) (pow_le_pow_right₀ (by norm_num) ha3)
    have h2_le : (1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 9 / 8 := by
      norm_num at h2_inv
      linarith
    have hR_nonneg : (0 : ℚ) ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hS_nonneg : (0 : ℚ) ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have h2R : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
        (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 3 / 2 := by
      calc ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
            (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹))
          ≤ (9 / 8 : ℚ) * (4 / 3) := mul_le_mul h2_le hR_le hR_nonneg (by norm_num)
        _ = 3 / 2 := by norm_num
    have hmul : (2 : ℚ) ≤ (3 / 2 : ℚ) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) :=
      calc (2 : ℚ) = ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
              (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
              (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) := hrat.symm
        _ ≤ (3 / 2 : ℚ) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) :=
            mul_le_mul_of_nonneg_right h2R hS_nonneg
    linarith
  exact ⟨ha3, hR_le, hS_ge⟩

-- Re-checked against the reduction and the proof now on main (tools/check.sh: accepted; tools/prooflen.py: shorter, 2714 against 11029).
