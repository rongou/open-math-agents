import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.H2.R1.H2.R2.H1: count prime factors with multiplicity: the odd primes of r+1 and one odd prime of each other non-power-of-two p+1 all divide q^e times the product of S
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H2_R2.H1 := by
  intro S q e k hq hS hdiv r hr
  classical
  have hΩprod : ∀ (s : Finset ℕ) (f : ℕ → ℕ), (∀ i ∈ s, (f i).Prime) → ArithmeticFunction.cardFactors (∏ i ∈ s, f i) = s.card := by
    intro s f
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hf
      have hfa : (f a).Prime := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, (f i).Prime := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hne : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i hi => (hfs i hi).ne_zero)
      rw [Finset.prod_insert ha, ArithmeticFunction.cardFactors_mul hfa.ne_zero hne, ArithmeticFunction.cardFactors_apply_prime hfa, ih hfs, Finset.card_insert_of_notMem ha]
      omega
  have hΩdvd : ∀ x y : ℕ, x ∣ y → y ≠ 0 → ArithmeticFunction.cardFactors x ≤ ArithmeticFunction.cardFactors y := by
    intro x y hxy hy
    obtain ⟨c, rfl⟩ := hxy
    have hx0 : x ≠ 0 := fun h => hy (by rw [h, Nat.zero_mul])
    have hc0 : c ≠ 0 := fun h => hy (by rw [h, Nat.mul_zero])
    rw [ArithmeticFunction.cardFactors_mul hx0 hc0]
    omega
  have main : ∀ (inst : DecidablePred (fun p : ℕ => ∃ m : ℕ, p + 1 = 2 ^ m)), (r + 1).primeFactors.card ≤ (@Finset.filter ℕ (fun p => ∃ m : ℕ, p + 1 = 2 ^ m) inst S).card + e + 2 := by
    intro inst
    obtain ⟨M, hM⟩ : ∃ M : Finset ℕ, M = @Finset.filter ℕ (fun p => ∃ m : ℕ, p + 1 = 2 ^ m) inst S := ⟨_, rfl⟩
    rw [← hM]
    obtain ⟨N, hN⟩ : ∃ N : Finset ℕ, N = (S.filter (fun p => ¬ ∃ m : ℕ, p + 1 = 2 ^ m)).erase r := ⟨_, rfl⟩
    have hNmem : ∀ p ∈ N, p ∈ S ∧ p ≠ r ∧ ¬ ∃ m : ℕ, p + 1 = 2 ^ m := by
      intro p hp
      rw [hN] at hp
      have h1 := Finset.mem_erase.1 hp
      have h2 := Finset.mem_filter.1 h1.2
      exact ⟨h2.1, h1.1, h2.2⟩
    have hScard : S.card ≤ M.card + N.card + 1 := by
      have hsub : S ⊆ M ∪ insert r N := by
        intro p hp
        by_cases h1 : ∃ m : ℕ, p + 1 = 2 ^ m
        · apply Finset.mem_union_left
          rw [hM]; exact Finset.mem_filter.2 ⟨hp, h1⟩
        · apply Finset.mem_union_right
          by_cases h2 : p = r
          · rw [h2]; exact Finset.mem_insert_self r N
          · apply Finset.mem_insert_of_mem
            rw [hN]; exact Finset.mem_erase.2 ⟨h2, Finset.mem_filter.2 ⟨hp, h1⟩⟩
      have h3 := Finset.card_le_card hsub
      have h4 := Finset.card_union_le M (insert r N)
      have h5 := Finset.card_insert_le r N
      omega
    have hex : ∀ p ∈ N, ∃ d : ℕ, d.Prime ∧ d ∣ p + 1 ∧ d ≠ 2 := by
      intro p hp
      obtain ⟨hpS, _, hnm⟩ := hNmem p hp
      by_contra hcon
      push_neg at hcon
      apply hnm
      refine ⟨(p + 1).primeFactorsList.length, ?_⟩
      apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      intro d hd hdp
      exact hcon d hd hdp
    choose! g hg using hex
    obtain ⟨A, hA⟩ : ∃ A : Finset ℕ, A = (r + 1).primeFactors.erase 2 := ⟨_, rfl⟩
    have hAmem : ∀ s ∈ A, s.Prime ∧ s ∣ r + 1 ∧ s ≠ 2 := by
      intro s hs
      rw [hA] at hs
      have h1 := Finset.mem_erase.1 hs
      exact ⟨Nat.prime_of_mem_primeFactors h1.2, Nat.dvd_of_mem_primeFactors h1.2, h1.1⟩
    have hstep1 : (r + 1).primeFactors.card ≤ A.card + 1 := by
      have h1 := Finset.pred_card_le_card_erase (s := (r + 1).primeFactors) (a := 2)
      rw [hA]; omega
    have hX1 : ∏ s ∈ A, s ∣ 1 + r := by
      apply Finset.prod_primes_dvd
      · intro s hs; exact (hAmem s hs).1.prime
      · intro s hs
        have h1 := (hAmem s hs).2.1
        rwa [Nat.add_comm] at h1
    have hX2 : ∏ p ∈ N, g p ∣ ∏ p ∈ S.erase r, (1 + p) := by
      refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ ?_) (Finset.prod_dvd_prod_of_subset _ _ _ ?_)
      · intro p hp
        have h1 := (hg p hp).2.1
        show g p ∣ 1 + p
        rwa [Nat.add_comm] at h1
      · intro p hp
        obtain ⟨hpS, hpr, _⟩ := hNmem p hp
        exact Finset.mem_erase.2 ⟨hpr, hpS⟩
    have hX : (∏ s ∈ A, s) * ∏ p ∈ N, g p ∣ ∏ p ∈ S, (1 + p) := by
      have hsplit : (1 + r) * ∏ p ∈ S.erase r, (1 + p) = ∏ p ∈ S, (1 + p) := Finset.mul_prod_erase S (fun p => 1 + p) hr
      rw [← hsplit]
      exact Nat.mul_dvd_mul hX1 hX2
    have hXY : (∏ s ∈ A, s) * ∏ p ∈ N, g p ∣ 2 ^ k * (q ^ e * ∏ p ∈ S, p) := by
      have h1 := dvd_trans hX hdiv
      rwa [Nat.mul_assoc (2 ^ k) (q ^ e)] at h1
    have hcopA : Nat.Coprime (∏ s ∈ A, s) 2 := by
      apply Nat.Coprime.prod_left
      intro s hs
      exact (Nat.coprime_primes (hAmem s hs).1 Nat.prime_two).2 (hAmem s hs).2.2
    have hcopN : Nat.Coprime (∏ p ∈ N, g p) 2 := by
      apply Nat.Coprime.prod_left
      intro p hp
      exact (Nat.coprime_primes (hg p hp).1 Nat.prime_two).2 (hg p hp).2.2
    have hcop : Nat.Coprime ((∏ s ∈ A, s) * ∏ p ∈ N, g p) (2 ^ k) :=
      Nat.Coprime.pow_right k (Nat.coprime_mul_iff_left.2 ⟨hcopA, hcopN⟩)
    have hXZ : (∏ s ∈ A, s) * ∏ p ∈ N, g p ∣ q ^ e * ∏ p ∈ S, p := hcop.dvd_of_dvd_mul_left hXY
    have hA0 : ∏ s ∈ A, s ≠ 0 := Finset.prod_ne_zero_iff.2 (fun s hs => (hAmem s hs).1.ne_zero)
    have hN0 : ∏ p ∈ N, g p ≠ 0 := Finset.prod_ne_zero_iff.2 (fun p hp => (hg p hp).1.ne_zero)
    have hS0 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.2 (fun p hp => (hS p hp).ne_zero)
    have hq0 : q ^ e ≠ 0 := pow_ne_zero e hq.ne_zero
    have hΩA : ArithmeticFunction.cardFactors (∏ s ∈ A, s) = A.card := hΩprod A (fun s => s) (fun s hs => (hAmem s hs).1)
    have hΩN : ArithmeticFunction.cardFactors (∏ p ∈ N, g p) = N.card := hΩprod N g (fun p hp => (hg p hp).1)
    have hΩS : ArithmeticFunction.cardFactors (∏ p ∈ S, p) = S.card := hΩprod S (fun p => p) hS
    have hΩX : ArithmeticFunction.cardFactors ((∏ s ∈ A, s) * ∏ p ∈ N, g p) = A.card + N.card := by
      rw [ArithmeticFunction.cardFactors_mul hA0 hN0, hΩA, hΩN]
    have hΩZ : ArithmeticFunction.cardFactors (q ^ e * ∏ p ∈ S, p) = e + S.card := by
      rw [ArithmeticFunction.cardFactors_mul hq0 hS0, ArithmeticFunction.cardFactors_apply_prime_pow hq, hΩS]
    have hle := hΩdvd _ _ hXZ (Nat.mul_ne_zero hq0 hS0)
    rw [hΩX, hΩZ] at hle
    omega
  exact main _
