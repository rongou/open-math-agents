import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H2_R2

/-! Each selected odd prime contributes an even factor to the unitary divisor sum. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H2_R2.H1 := by
  intro n hn S hS
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have evenFactors : ∀ p ∈ S, 2 ∣ f p := by
    intro p hp
    obtain ⟨hne, hmem⟩ := hS p hp
    have hodd := (Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hne
    obtain ⟨k, hk⟩ := hodd.pow (n := n.factorization p)
    exact ⟨k + 1, by dsimp [f]; omega⟩
  calc
    2 ^ S.card = ∏ _p ∈ S, (2 : ℕ) := by simp
    _ ∣ ∏ p ∈ S, f p := Finset.prod_dvd_prod_of_dvd _ f evenFactors
    _ ∣ ∏ p ∈ n.primeFactors, f p :=
      Finset.prod_dvd_prod_of_subset S n.primeFactors f (fun p hp => (hS p hp).2)
    _ = 2 * n := (OMA.R_Erdos1052_erdos_1052_R4.usig_eq_prod hn.2.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R4.usig_of_perfect hn)
