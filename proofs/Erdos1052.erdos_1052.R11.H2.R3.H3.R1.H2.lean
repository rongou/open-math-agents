import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1.H2 := by
  intro n hn hprod
  let s := n.primeFactors.erase 2
  let f := fun p : ℕ => p ^ n.factorization p + 1
  have hdiv : 2 ^ s.card ∣ ∏ p ∈ s, f p := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    have hodd := (Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hne
    obtain ⟨a, ha⟩ := (hodd.pow : Odd (p ^ n.factorization p))
    exact ⟨a + 1, by dsimp [f]; omega⟩
  have hfull := hdiv.trans
    (Finset.prod_dvd_prod_of_subset s n.primeFactors f (Finset.erase_subset _ _))
  change 2 ^ s.card ∣ ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) at hfull
  rw [hprod] at hfull
  have hcount := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1)
    (by omega : 2 * n ≠ 0)).mp hfull
  rw [padicValNat.mul (by decide) hn.ne', padicValNat_self] at hcount
  by_cases htwo : 2 ∈ n.primeFactors
  · have hc := Finset.card_erase_add_one htwo
    dsimp [s] at hcount
    omega
  · simpa [s, Finset.erase_eq_of_notMem htwo] using
      (show s.card ≤ padicValNat 2 n + 2 by omega)
