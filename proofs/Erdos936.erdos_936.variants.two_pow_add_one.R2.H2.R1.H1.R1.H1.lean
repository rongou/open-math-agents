import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H2_R1_H1_R1

-- Step Erdos936.erdos_936.variants.two_pow_add_one.R2.H2.R1.H1.R1.H1
-- Credit: @shingokmg
-- Method: rad(c)^2 = ∏ p^2 over the prime factors; each p^2 divides c (powerful) and the p^2 for
-- distinct primes are pairwise coprime, so their product divides c.

lemma OMA.P_Erdos936_aux (c : ℕ) : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ^ 2 ∣ c) →
    ∏ p ∈ s, p ^ 2 ∣ c := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro h
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ s, p ^ 2) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hqa : a ≠ q := fun e => ha (e ▸ hq)
      exact Nat.Coprime.pow 2 2 ((Nat.coprime_primes (h a (Finset.mem_insert_self _ _)).1
        (h q (Finset.mem_insert_of_mem hq)).1).mpr hqa)
    exact hcop.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self _ _)).2
      (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H2_R1_H1_R1.H1 := by
  intro c _ hc
  rw [← Finset.prod_pow]
  exact OMA.P_Erdos936_aux c _ (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hc p hp⟩)
