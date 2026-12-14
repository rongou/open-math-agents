import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R3_H2_R1

/-! Count odd prime divisors by their contributions to the exponent of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H2_R1.H2 := by
  intro n hn hprod
  let s := n.primeFactors.erase 2
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have heven (p : ℕ) (hp : p ∈ s) : 2 ∣ f p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hne).pow
      (n := n.factorization p)
    exact ⟨k + 1, by dsimp [f]; omega⟩
  have hd : 2 ^ s.card ∣ ∏ p ∈ s, f p := by
    simpa using Finset.prod_dvd_prod_of_dvd (fun _ => 2) f heven
  have hfull := hd.trans (Finset.prod_dvd_prod_of_subset s n.primeFactors f (Finset.erase_subset ..))
  change 2 ^ s.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) at hfull
  rw [hprod] at hfull
  have hc := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 2 * n ≠ 0)).mp hfull
  rw [Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at hc
  have hcard := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  dsimp [s] at hc
  omega
