import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2

/-! Strip the prime factors of a coprime divisor from the balance equation. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2.H1 := by
  intro P Q x d S _ _ _ hQ hd primes balance
  have dvdProd : x ∣ ∏ p ∈ S, p := by
    apply (hQ.mul_right hd).dvd_of_dvd_mul_left
    rw [← balance]
    exact dvd_mul_of_dvd_left (dvd_mul_left x P) _
  have squareProd : Squarefree (∏ p ∈ S, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime (f := fun p : ℕ => p)
    · intro p hp q hq hne
      apply Nat.coprime_iff_isRelPrime.mp
      exact (primes p hp).1.coprime_iff_not_dvd.mpr fun h =>
        hne.symm (((primes q hq).1.dvd_iff_eq (primes p hp).1.ne_one).mp h)
    · exact fun p hp => (primes p hp).1.prime.squarefree
  have sx := squareProd.squarefree_of_dvd dvdProd
  have nz : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (primes p hp).1.ne_zero
  have sub := Nat.primeFactors_mono dvdProd nz
  rw [Nat.primeFactors_prod (fun p hp => (primes p hp).1)] at sub
  refine ⟨sx, S \ x.primeFactors, ?_, ?_⟩
  · intro p hp
    obtain ⟨hs, hx⟩ := Finset.mem_sdiff.mp hp
    exact ⟨(primes p hs).1, (primes p hs).2, fun h =>
      hx (Nat.mem_primeFactors.mpr ⟨(primes p hs).1, h, sx.ne_zero⟩)⟩
  · have split := Finset.prod_sdiff (f := fun p : ℕ => p) sub
    rw [Nat.prod_primeFactors_of_squarefree sx] at split
    rw [← split, ← Finset.prod_sdiff (f := fun p : ℕ => 1 + p) sub] at balance
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero sx.ne_zero)
    convert balance using 1 <;> ac_rfl
